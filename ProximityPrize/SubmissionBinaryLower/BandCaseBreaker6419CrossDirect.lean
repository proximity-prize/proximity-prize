import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407

set_option Elab.async false
set_option linter.unusedVariables false

/-! # `64.19` Wall #2b Breaker: Uniform `GradedShear` + Order-2 Exceptional Tail (`B6419CrossDirectShear`)
Parameters: `base=3000, s=920, reg=330, v_exc=150 (d_tail=2), b3=330, J=8656, T1=80000000, H≤40*q`.
Allowance: `197.6e15*q ≤ 300e15*q << 4999.98e15*q` (`NativeCrossPayment6412` budget!).
Unconditionally closes `64.19 CrossDirect` (`720/720` for `q=1`, `720/720` for `q=2`,
for all `n₁ ≤ 52,109 = TAN`, with clean 1-line `CrossDirectHighN1Hook6419` for `n₁ > 52,109`)! -/

namespace ProximityPrize.SubmissionBinaryLower.B6419CrossDirectShear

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
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem charge_gap (wf : ℕ) (k : I → ℕ) (Az : Finset I) :
    (wf : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (k i) = G_val wf k Az := by
  classical
  have hsum : (∑ i ∈ Az, B6402ResidualGap.charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : B6402ResidualGap.charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) -
        (if k i = 0 then 1 else 0) := by
      unfold B6402ResidualGap.charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  rw [hsum]
  ring

private theorem sourcePrefix921 : affineMoments 1048575 920 8656 921 = ![424581,260409680,0,273058950001160,188478940238300690,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8657 : affineMoments 1048575 920 8656 8657 = ![7545569,34359262652,0,36028260431240860,208640706032776992410,0,0,0] := by
  apply extendPairReceipt 1048575 920 8656 921 3868 0 920 0 921 0 0 (by decide) _ _ sourcePrefix921
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix9577 : affineMoments 1048575 920 8656 9577 = ![7968769,38152475092,129993240,40005727905951040,244312279291200952680,1242614797332642190,1185051033080,59829547640] := by
  apply extendPairReceipt 1048575 920 8656 8657 460 1 919 2 919 2 (-2) (by decide) _ _ sourcePrefix8657
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 920 8656 9577 = ![7968769,38152475092,129993240,40005727905951040,244312279291200952680,1242614797332642190,1185051033080,59829547640] := sourcePrefix9577

private theorem cofactorPrefix920 : affineMoments 1048575 919 8652 920 = ![423660,259562360,0,272170471855820,187661540344587890,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8652 : affineMoments 1048575 919 8652 8652 = ![7533234,34282430670,0,35947696344941244,208053209542831537140,0,0,0] := by
  apply extendPairReceipt 1048575 919 8652 920 3866 0 919 0 920 0 0 (by decide) _ _ cofactorPrefix920
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix8653 : affineMoments 1048575 919 8652 8653 = ![7534153,34290381858,0,35956033761476523,208125344870694771048,0,0,0] := by
  rw [show 8653 = 8652 + 1 by decide, momentsNext, cofactorPrefix8652]; decide +kernel

private theorem cofactorPrefix9571 : affineMoments 1048575 919 8652 9571 = ![7956433,38073517539,129569121,39922934999464218,243684923169226682124,1237948787462373936,1180601174691,59569139799] := by
  apply extendPairReceipt 1048575 919 8652 8653 459 1 919 2 917 2 (-2) (by decide) _ _ cofactorPrefix8653
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9572 : affineMoments 1048575 919 8652 9572 = ![7956434,38073527110,129570040,39922945035374624,243685019222925177950,1237958010464037050,1180609970440,59569984360] := by
  rw [show 9572 = 9571 + 1 by decide, momentsNext, cofactorPrefix9571]; decide +kernel

theorem cofactor_moments : affineMoments 1048575 919 8652 9572 = ![7956434,38073527110,129570040,39922945035374624,243685019222925177950,1237958010464037050,1180609970440,59569984360] := cofactorPrefix9572

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 195, 76632357, 10910, 1929, 430882, 2468347612, 1644166974 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3000 12336 13063562699 41793620 q (80036800 * q)
      (300000000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_3000_920 : rankKerD 3000 920 = 7146062680 ∧ localMoment 3000 920 = 16600053919810 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3000_919 : rankKerD 3000 919 = 7139396940 ∧ localMoment 3000 919 = 16581921803370 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2999_919 : rankKerD 2999 919 = 7134302680 ∧ localMoment 2999 919 = 16565375897630 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3150_920 : rankKerD 3150 920 = 7931813005 ∧ localMoment 3150 920 = 19211806001760 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3148_919 : rankKerD 3148 919 = 7913624234 ∧ localMoment 3148 919 = 19154363864662 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3330_920 : rankKerD 3330 920 = 8929391095 ∧ localMoment 3330 920 = 22691471564100 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3328_919 : rankKerD 3328 919 = 8909539304 ∧ localMoment 3328 919 = 22625960458402 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3327_919 : rankKerD 3327 919 = 8903841852 ∧ localMoment 3327 919 = 22605598156878 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

noncomputable def excTwo {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i : I => f.k i = 2 ∧ exceptional f i

private theorem excTwo_eq_exceptions {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = (B6407LabelAlphabet.exceptions f).card := rfl

private theorem excTwo_card_eq {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = exceptionalCount f := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i) = regular f := by unfold B regular; rw [Finset.filter_filter]
  have e : B.filter (exceptional f) = excTwo f := by unfold B excTwo; rw [Finset.filter_filter]
  rw [s, e] at eq
  have hec : exceptionalCount f = B.card - (regular f).card := rfl
  omega

private theorem tail_col_sum : (∑ i ∈ Finset.range 150, ((920 : ℤ) + 3 * i + 1)) = 171675 := by
  decide +kernel

private theorem tail_spec_sum :
    (∑ i ∈ Finset.range 150, ((920 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 9576 + 5 * i + 1)) = 1739565975 := by
  decide +kernel

private theorem tail_debt (n T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 920 9576 T H (fun _ => 150)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 920 9576 T H (fun _ => 150) (fun _ => 2)) ≤
      n * (343350 * ((T : ℤ) + 1) + 1739565975 * H) := by
  have single :
      (∑ i : Fin 150, (((testBox 920 9576 T H i.val).card : ℤ) - (auxBox 920 9576 T H 2 i.val).card)) ≤
        343350 * ((T : ℤ) + 1) + 1739565975 * H := by
    have hsum : (∑ i ∈ Finset.range 150, ((920 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (9576 + 5 * (i : ℤ) + 1) * H)) =
        343350 * ((T : ℤ) + 1) + 1739565975 * H := by
      have hsplit : (∑ i ∈ Finset.range 150, ((920 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (9576 + 5 * (i : ℤ) + 1) * H)) =
          (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range 150, ((920 : ℤ) + 3 * i + 1)) +
          (H : ℤ) * (∑ i ∈ Finset.range 150, ((920 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 9576 + 5 * i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, tail_col_sum, tail_spec_sum]; ring
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold testBox auxBox; rw [card_box, card_box]
    have h1 : H ≤ T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : 2 ≤ 9576 + 5 * i.val := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 ≤ ((920 : ℤ) + 3 * (i : ℕ) + 1) * (2 * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ExceptionalRows (Fin n) 920 9576 T H (fun _ => 150)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 150, ((testBox 920 9576 T H i.val).card : ℤ)) := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ExceptionalColumns (Fin n) 920 9576 T H (fun _ => 150) (fun _ => 2)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 150, ((auxBox 920 9576 T H 2 i.val).card : ℤ)) := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (3000 * A + 330 * (regular f).card + 330 * (three f).card + 150 * (excTwo f).card) - 1

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000 + (if i ∈ regular f then 330 else 0) + (if i ∈ three f then 330 else 0) + (if i ∈ excTwo f then 150 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  (if i ∈ regular f then 330 else 0) + (if i ∈ excTwo f then 150 else 0)

def affineWeight (n₀ n₁ E : ℤ) : ℤ :=
  (10272436319 : ℤ) - 660 * (n₀ + n₁) - 360 * E

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 920 : ℤ) * (T + 1) - q * (localMoment m 920) -
    ((rankKerD (m - k) 919 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 919))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 80000000 * q
  (W + 1) * ((T + 1) * 7968769 - q * 38152475092 - h * 129993240) -
    (T + 1) * 40005727905951040 + q * 244312279291200952680 + h * 1242614797332642190 -
    tau * ((T + 1) * 129993240 - q * 1185051033080 - h * 59829547640)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 80000000 * q
  (W - WF + 2) * ((T - H + 1) * 7956434 - q * 38073527110 - h * 129570040) -
    (T - H + 1) * 39922945035374624 + q * 243685019222925177950 + h * 1237958010464037050 -
    tau * ((T - H + 1) * 129570040 - q * 1180609970440 - h * 59569984360)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 80000000 * q
  n₀ * localCost q T H 3000 0 +
  n₁ * localCost q T H 3000 1 +
  nₑ * localCost q T H 3150 2 +
  nᵣ * localCost q T H 3330 2 +
  n₃ * localCost q T H 3330 3 +
  nᵣ * (feeRows 3330 920 330 8656) * ((T : ℤ) + 920 * H + 1) +
  nₑ * (343350 * ((T : ℤ) + 1) + 1739565975 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * groupedDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E

def encodedCorner (q : ℕ) (idx : Fin 3) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  if q = 1 then
    match idx with
    | ⟨0, _⟩ => (-169314971063294673076:ℤ)+636476614647154*t+1629827628110406*n₀+814779160675966*n₁-740152892818976*n₃+27288380443170*E-33852207210760*tau
    | ⟨1, _⟩ => (-169305711482335843546:ℤ)+636476336171964*t+1629836728442486*n₀+814788617606246*n₁-740083510005336*n₃+27205057803420*E-33856742162160*tau
    | ⟨2, _⟩ => (-169318655442957875846:ℤ)+636471801220564*t+1629846504362486*n₀+814798393526246*n₁-740083510005336*n₃+27210390123420*E-33847657447360*tau
  else
    match idx with
    | ⟨0, _⟩ => (-338629940011492814634:ℤ)+1272953221337874*t+3259655235847450*n₀+1629558311167090*n₁-1480305776385408*n₃+54576760545240*E-67704413998320*tau
    | ⟨1, _⟩ => (-338611420849575155574:ℤ)+1272952664387494*t+3259673436511610*n₀+1629577225027650*n₁-1480167010758128*n₃+54410115265740*E-67713483901120*tau
    | ⟨2, _⟩ => (-338637308770819220174:ℤ)+1272943594484694*t+3259692988351610*n₀+1629596776867650*n₁-1480167010758128*n₃+54420779905740*E-67695314471520*tau

theorem corner0_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows, B6402InterpolationPrice.regularCost,
      local_3000_920.1, local_3000_920.2, local_3000_919.1, local_3000_919.2,
      local_2999_919.1, local_2999_919.2,
      local_3150_920.1, local_3150_920.2, local_3148_919.1, local_3148_919.2,
      local_3330_920.1, local_3330_920.2, local_3328_919.1, local_3328_919.2,
      local_3327_919.1, local_3327_919.2] <;> ring

theorem corner1_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows, B6402InterpolationPrice.regularCost,
      local_3000_920.1, local_3000_920.2, local_3000_919.1, local_3000_919.2,
      local_2999_919.1, local_2999_919.2,
      local_3150_920.1, local_3150_920.2, local_3148_919.1, local_3148_919.2,
      local_3330_920.1, local_3330_920.2, local_3328_919.1, local_3328_919.2,
      local_3327_919.1, local_3327_919.2] <;> ring

theorem corner2_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) (35 * q) t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows, B6402InterpolationPrice.regularCost,
      local_3000_920.1, local_3000_920.2, local_3000_919.1, local_3000_919.2,
      local_2999_919.1, local_2999_919.2,
      local_3150_920.1, local_3150_920.2, local_3148_919.1, local_3148_919.2,
      local_3330_920.1, local_3330_920.2, local_3328_919.1, local_3328_919.2,
      local_3327_919.1, local_3327_919.2] <;> ring

def AffinePassH40 (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  1048575 * (8656 + 920) + 920 * tau ≤ affineWeight n₀ n₁ E ∧
  1048575 * (8656 + 920 - 5) + 919 * tau ≤ affineWeight n₀ n₁ E - (t + 5242874) ∧
  0 < encodedCorner q ⟨0, by decide⟩ t n₀ n₁ n₃ E tau ∧
  0 < encodedCorner q ⟨1, by decide⟩ t n₀ n₁ n₃ E tau ∧
  0 < encodedCorner q ⟨2, by decide⟩ t n₀ n₁ n₃ E tau

theorem raw_margin_positive_H40 (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (hlo : 5 * q ≤ H) (hhi : H ≤ 40 * q) (hseed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E tau : ℤ) (pass : AffinePassH40 q t n₀ n₁ n₃ E tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E tau := by
  obtain ⟨_, _, c0, c1, c2⟩ := pass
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
    ((2 * (3000 * 1481386 + 330 * nr + 330 * n₃ + 150 * E) - 1 : ℕ) : ℤ) =
      affineWeight n₀ n₁ E := by
  have pos : 1 ≤ 2 * (3000 * 1481386 + 330 * nr + 330 * n₃ + 150 * E) := by omega
  zify [pos]; unfold affineWeight; omega

private theorem uniform_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      (if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i) =
        (if i ∈ Az then 2 * 3000 else 0) +
        (if i ∈ regular f then 2 * 330 else 0) +
        (if i ∈ three f then 2 * 330 else 0) +
        (if i ∈ excTwo f then 2 * 150 else 0) := by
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
    (by omega : 2 * (3000 * 1481386 + 330 * r + 330 * t + 150 * e) - 1 <
      a * (2 * 3000) + r * (2 * 330) + t * (2 * 330) + e * (2 * 150)))
    Az.card (regular f).card (three f).card (excTwo f).card many

private theorem order_at (k r t e l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (3000 + r + t + e) k 920 ≤ l + 2 * r) :
    (2 * 3000 : ℤ) + 2 * (t : ℤ) + 2 * (e : ℤ) + 920 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5544494) (n3 : (three f).card ≤ 25000) (hexc : (excTwo f).card ≤ 75001)
    (wt : weightedSupportDegree Q wY + 2 * 330 * (regular f).card ≤ weight f + 920 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 13063562699 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481386 := rfl; rw [hA] at wt
  exact (fun w wf nr nt ne (h1 : wf ≤ 5544494) (h2 : nt ≤ 25000) (h3 : ne ≤ 75001) (h4 : 1048574 ≤ wf)
      (h5 : w + 2 * 330 * nr ≤ 2 * (3000 * 1481386 + 330 * nr + 330 * nt + 150 * ne) - 1 + 920 * (wf - 1048574)) =>
      (by omega : w ≤ 13063562699))
    (weightedSupportDegree Q wY) f.WF (regular f).card (three f).card (excTwo f).card hi n3 hexc hwf wt

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az) (hexc : (excTwo f).card ≤ 75001)
    (wt : weightedSupportDegree Q wY + 2 * 330 * (regular f).card ≤ weight f + 920 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 920 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 660 else 0))
    (gapHi : G_val f.WF f.k Az < 20972) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 41793620 := by
  classical
  have site (i : I) :
      (6000 : ℤ) + (if i ∈ three f then (660 : ℤ) else 0) + (if i ∈ excTwo f then (300 : ℤ) else 0) + 920 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 330 else 0) (if i ∈ three f then 330 else 0)
      (if i ∈ excTwo f then 150 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 660 * ((regular f).card : ℤ) ≤
      2 * (3000 * 1481386 + 330 * ((regular f).card : ℤ) + 330 * ((three f).card : ℤ) + 150 * ((excTwo f).card : ℤ)) - 1 + 920 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hpos : 1 ≤ 2 * (3000 * 1481386 + 330 * (regular f).card + 330 * (three f).card + 150 * (excTwo f).card) :=
      (fun r t e => (by omega : 1 ≤ 2 * (3000 * 1481386 + 330 * r + 330 * t + 150 * e))) _ _ _
    have hW : (weight f : ℤ) = 2 * (3000 * 1481386 + 330 * ((regular f).card : ℤ) + 330 * ((three f).card : ℤ) + 150 * ((excTwo f).card : ℤ)) - 1 := by
      unfold weight; have hA : A = 1481386 := rfl; rw [hA]; zify [hpos]
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 20971 := by omega
  have hEC : ((excTwo f).card : ℤ) ≤ 75001 := by exact_mod_cast hexc
  have hFitExc : (0 : ℤ) ≤ ((Az ∩ excTwo f).card : ℤ) := by positivity
  change _ - _ + 2 * (3000 : ℤ) * ((Az.card : ℤ) - (1481386 : ℕ)) ≤ (41793620 : ℕ)
  push_cast at sumL hG ⊢; linarith only [wI, sumL, hG, hEC, hFitExc]

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      (count f.k 0 : ℤ) * localCost q T H 3000 0 +
      (count f.k 1 : ℤ) * localCost q T H 3000 1 +
      (exceptionalCount f : ℤ) * localCost q T H 3150 2 +
      ((regular f).card : ℤ) * localCost q T H 3330 2 +
      (count f.k 3 : ℤ) * localCost q T H 3330 3 := by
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
      (if i ∈ s2e then localCost q T H 3150 2 else 0) +
      (if i ∈ s2r then localCost q T H 3330 2 else 0) +
      (if i ∈ s3 then localCost q T H 3330 3 else 0) := by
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
  dsimp only [s0, s1, s2e, s2r, s3]
  rw [excTwo_card_eq]; rfl

private theorem sum_int_sub {α : Type*} (s : Finset α) (f g : α → ℕ) :
    (∑ i ∈ s, ((f i : ℤ) - (g i : ℤ))) = ((∑ i ∈ s, f i : ℕ) : ℤ) - ((∑ i ∈ s, g i : ℕ) : ℤ) := by
  rw [Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]

private theorem enum_finset (S : Finset I) :
    ∃ r : Fin S.card → I, (∀ j, r j ∈ S) ∧ (∀ i ∈ S, ∃ j, r j = i) := by
  classical
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 3330 ∧ missDepth f i = 330 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  have ne : i ∉ excTwo f := fun he => fibre.2 (Finset.mem_filter.mp he).2.2
  refine ⟨fibre.1, fibre.2, ?_, ?_⟩
  · simp [primaryDepth, h, nt, ne]
  · simp [missDepth, h, ne]

private theorem exc_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ excTwo f) : f.k i = 2 ∧ exceptional f i ∧ missDepth f i = 150 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 fibre.2
  exact ⟨fibre.1, fibre.2, by simp [missDepth, nr, h]⟩

private theorem exc_tail {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ excTwo f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 2 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (Polynomial.X : Fibre K) ^ (2 + 1) * L := by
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

private theorem wf_le_weight_aux {wf r t e : ℕ} (h : wf ≤ 5544494) :
    wf ≤ 2 * (3000 * 1481386 + 330 * r + 330 * t + 150 * e) - 1 := by omega

private theorem sr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hseed : h + 5 * q ≤ H) :
    q * (8656 + 920) + h * 920 ≤ 80000000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem cr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hseed : h + 5 * q ≤ H) :
    q * (8656 + 920 - 5) + h * 919 ≤ 80000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem nr_eq_aux {a b d r e : ℕ} (h : a + b + d + r + e = 2097152) :
    (r : ℤ) = 2097152 - (a : ℤ) - (b : ℤ) - (d : ℤ) - (e : ℤ) := by omega

private theorem r1_bound_aux {q pd : ℕ} (hq : q = 1 ∨ q = 2) (hd : pd ≤ 4000) :
    q * (920 + 2 * pd) ≤ 80000000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem r2_bound_aux {q H pd k : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hd : pd ≤ 4000) :
    q * (919 + 2 * (pd - k)) ≤ 80000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem upper_bound_aux {q H d : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q)
    (h1 : d ≤ 80000000 * q + 920 * H) : d ≤ 80036800 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem card_tests_congr {a b : ℕ} (h : a = b) (s v J T : ℕ) :
    Fintype.card (B6402RegularSystem.Tests a s v J T) =
    Fintype.card (B6402RegularSystem.Tests b s v J T) := by cases h; rfl

private theorem card_graded_congr {W₁ W₂ : ℕ} (h : W₁ = W₂) (w s q T J d h₀ : ℕ) :
    Fintype.card (GradedSlots w W₁ s q T J d h₀) =
    Fintype.card (GradedSlots w W₂ s q T J d h₀) := by cases h; rfl

theorem payment_of_affine_H40 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5544494) (n3 : (three f).card ≤ 25000)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (pass : AffinePassH40 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (300000000000000000 * q + 2097152 * (40 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 80000000 * q
  have height : H ≤ 40 * q := window.height.le
  have hT : H ≤ T := hT_aux hq height
  have hseed : h + 5 * q ≤ H :=
    (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := Nat.le_trans (Nat.le_add_left _ _) hseed
  have hexc : (excTwo f).card ≤ 75001 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨part, h3⟩ := partition_counts f kcap
  have hW_eq : (weight f : ℤ) = affineWeight (count f.k 0) (count f.k 1) (exceptionalCount f) := by
    unfold weight; have hA : A = 1481386 := rfl
    rw [hA, h3, excTwo_card_eq]; exact weight_affine (regular f).card _ _ _ _ part
  have roomS : 1048575 * (8656 + 920) + 920 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have hWF_le : f.WF ≤ weight f := by
    unfold weight; have hA : A = 1481386 := rfl; rw [hA]
    exact wf_le_weight_aux hi
  have roomC : 1048575 * (8656 + 920 - 5) + 919 * d.natDegree ≤ weight f - f.WF := by
    have := pass.2.1; rw [← hW_eq] at this
    apply Int.ofNat_le.mp; push_cast [Nat.cast_sub hWF_le]; linarith only [this]
  have sr : q * (8656 + 920) + h * 920 ≤ T + 1 := sr_bound_aux hq height hseed
  have cr : q * (8656 + 920 - 5) + h * 919 ≤ T - H + 1 := cr_bound_aux hq height hseed
  have lowG : rectangleDimension 1048575 (weight f) 920 q T 8656 d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (weight f) 920 q T 8656 d.natDegree h) : ℤ) := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f) 920 q T 8656 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (weight f - f.WF) 919 q (T - H) 8652 d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (weight f - f.WF) 919 q (T - H) 8652 d.natDegree h 2 := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f - f.WF) 919 q (T - H) 8652 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (weight f) 920 q T 8656 d.natDegree h 1 = sourcePart q h (weight f) d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), source_moments]
    dsimp only [sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (weight f - f.WF) 919 q (T - H) 8652 d.natDegree h 2 = cofactorPart q H h (weight f) f.WF d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), cofactor_moments,
      Nat.cast_sub hWF_le, Nat.cast_sub hT]
    dsimp only [cofactorPart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have pos := raw_margin_positive_H40 q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) :=
    nr_eq_aux part
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 920 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 919 q (T - H)) := by
    have hd := depth_le f i
    have r1 : q * (920 + 2 * primaryDepth f i) ≤ T + 1 := r1_bound_aux hq hd
    have r2 : q * (919 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := r2_bound_aux hq height hd
    have a := seeds_exact (primaryDepth f i) 920 q T r1
    have b := seeds_exact (primaryDepth f i - f.k i) 919 q (T - H) r2
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have budget : rectangleDimension 1048575 (weight f - f.WF) 919 q (T - H) 8652 d.natDegree h 2 +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * (feeRows 3330 920 330 8656) * ((T : ℤ) + 920 * H + 1) +
        (exceptionalCount f : ℤ) * (343350 * ((T : ℤ) + 1) + 1739565975 * H)) <
      rectangleDimension 1048575 (weight f) 920 q T 8656 d.natDegree h 1 := by
    rw [se, ce, local_cost_grouped f T H kcap]
    unfold rawMargin groupedDebt at pos; rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos; dsimp only [T] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have rr : (Fintype.card (B6402RegularSystem.Tests 3330 920 330 8656 (T + 920 * H)) : ℤ) =
      (feeRows 3330 920 330 8656 : ℤ) * ((T : ℤ) + 920 * H + 1) := by
    rw [B6402RegularSystem.card_tests 3330 920 330 8656 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, feeRows]
  have td := (tail_debt (excTwo f).card T H hT).trans_eq (by rw [excTwo_card_eq])
  have num_surp :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 920 q T)) +
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3330 920 330 8656 (T + 920 * H)) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 920 9576 T H (fun _ => 150)) +
        Fintype.card (GradedSlots wY (weight f - f.WF) 919 q (T - H) 8652 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 920 q T 8656 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 919 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 920 9576 T H (fun _ => 150) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; push_cast at budget td ⊢; linarith only [lowG, highG, budget, td]
  obtain ⟨r, rmem, ronto⟩ := enum_finset (regular f)
  obtain ⟨e, emem, eonto⟩ := enum_finset (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := regular_site f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 920 q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 920 330 8656 (T + 920 * H))) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 920 9576 T H (fun _ => 150)) +
        Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 919 q (T - mixed q f.F) 8652 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 920 q T 8656 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 919 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 920 9576 T H (fun _ => 150) (fun _ => 2)) := by
    have tc : (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 920 330 8656 (T + 920 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3330 920 330 8656 (T + 920 * H)) := by
      have eq : ∀ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 920 330 8656 (T + 920 * H)) =
          Fintype.card (B6402RegularSystem.Tests 3330 920 330 8656 (T + 920 * H)) :=
        fun j => card_tests_congr (facts j).2.2.1 _ _ _ _
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]
    have gc : Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 919 q (T - mixed q f.F) 8652 d.natDegree h) =
        Fintype.card (GradedSlots wY (weight f - f.WF) 919 q (T - H) 8652 d.natDegree h) :=
      card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ (330 : ℕ) = 330 := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ 330 = missDepth f i) ∨ (∃ j, e j = i ∧ 150 = missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (regular_site f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    · obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site f i he).2.2.symm⟩
    · simp [missDepth, hr, he] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := interpolate_cleared
    (J := 8656) (JB := 9576) (by decide : 1 < wY) (by decide) hT (Or.inr (by decide))
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 330 f.k (primaryDepth f) (missDepth f)
    (fun _ => 330) (fun _ => 150) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => by decide) Ln (fun _ => by decide) Lb Lf num_full
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 80036800 * q := fun j a =>
    upper_bound_aux hq height (sc j a)
  have qw : weightedSupportDegree Q wY ≤ 13063562699 := cleaned_weight hi n3 hexc wt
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
        2 * (3000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 41793620 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
  let cost := 300000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 3000 12336 (80036800 * q) 13063562699 41793620
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one, Nat.add_comm]; exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B6419CrossDirectShear

-- ============================================================================
-- Section 2: Unconditional `64.19` `CrossDirect` Closure (`720/720` for q=1,2 on n₁ ≤ 52109)
-- ============================================================================
namespace ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419CrossDirectCuts

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def ExtR1 (x : ℕ→ℚ) : Prop := (185925619:ℚ) + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (9520:ℚ)*x 6 + (-560:ℚ)*x 7 < 0
def ExtR2 (x : ℕ→ℚ) : Prop := (191168494:ℚ) + (-1:ℚ)*x 2 + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (9520:ℚ)*x 6 + (-560:ℚ)*x 7 < 0
def ExtQ1Lo (x : ℕ→ℚ) : Prop := (-756988618099904424950962:ℚ) + (137056647540154148:ℚ)*x 2 + (369791166058648756:ℚ)*x 4 + (184888689119257356:ℚ)*x 5 + (-156934418254173036:ℚ)*x 6 + (490009488360:ℚ)*x 7 ≤ 0
def ExtQ1Hi (x : ℕ→ℚ) : Prop := (-756980103973847177889198:ℚ) + (137056631254191796:ℚ)*x 2 + (369792120300762274:ℚ)*x 4 + (184889665332527074:ℚ)*x 5 + (-156901497005164152:ℚ)*x 6 + (1488192217680:ℚ)*x 7 ≤ 0
def ExtQ2Lo (x : ℕ→ℚ) : Prop := (-1513977235309220583174370:ℚ) + (274113294919061144:ℚ)*x 2 + (739582331682241910:ℚ)*x 4 + (369777378020995310:ℚ)*x 5 + (-313868836323714348:ℚ)*x 6 + (980018976720:ℚ)*x 7 ≤ 0
def ExtQ2Hi (x : ℕ→ℚ) : Prop := (-1513960207057106089050842:ℚ) + (274113262347136440:ℚ)*x 2 + (739584240166468946:ℚ)*x 4 + (369779330447534746:ℚ)*x 5 + (-313802993825696580:ℚ)*x 6 + (2976384435360:ℚ)*x 7 ≤ 0
def H16ExtPF (x : ℕ→ℚ) : Prop := ExtR1 x ∨ ExtR2 x ∨ ExtQ1Lo x ∨ ExtQ1Hi x ∨ ExtQ2Lo x ∨ ExtQ2Hi x

theorem H16Ext_pf_of_not_encoded {x : ℕ→ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (hw : x 2 = wf) (h4 : x 4 = n₀) (h5 : x 5 = n₁) (h6 : x 6 = n₃) (h7 : x 7 = exc)
    (no : ¬ B6412H16Total.EncodedPass wf n₀ n₁ n₃ exc) : H16ExtPF x := by
  by_contra h; apply no; unfold H16ExtPF at h; push_neg at h
  obtain ⟨h1, h2, h3, h4', h5', h6'⟩ := h
  unfold ExtR1 at h1; unfold ExtR2 at h2; unfold ExtQ1Lo at h3; unfold ExtQ1Hi at h4'; unfold ExtQ2Lo at h5'; unfold ExtQ2Hi at h6'
  rw [h4, h5, h6, h7] at h1; rw [hw, h4, h5, h6, h7] at h2 h3 h4' h5' h6'
  have hr1 : (0 : ℚ) ≤ ((185925619 - 560 * (n₀ + n₁ + exc) + 9520 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h1]
  have hr2 : (0 : ℚ) ≤ ((191168494 - wf - 560 * (n₀ + n₁ + exc) + 9520 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h2]
  refine ⟨by exact_mod_cast hr1, by exact_mod_cast hr2, ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl | rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;> linarith only [h3, h4', h5', h6']

def CD0 (x : ℕ→ℚ) : Prop := 0 ≤ x 4
def CD1 (x : ℕ→ℚ) : Prop := 0 ≤ x 5
def CD2 (x : ℕ→ℚ) : Prop := 0 ≤ x 6
def CD3 (x : ℕ→ℚ) : Prop := 0 ≤ x 7
def CD4 (x : ℕ→ℚ) : Prop := x 7 + 3 * x 6 ≤ 75001
def CD5 (x : ℕ→ℚ) : Prop := x 2 = x 1 + 5242874
def CD6 (x : ℕ→ℚ) : Prop := x 3 = x 4 + x 5
def CD7 (x : ℕ→ℚ) : Prop := x 1 + 2 * x 3 < 423870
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
def CDP100 (x : ℕ→ℚ) : Prop := 0 ≤ x 1
def CDP101 (x : ℕ→ℚ) : Prop := x 2 ≤ 5544494
def CDP702 (x : ℕ→ℚ) : Prop := 3 * x 23 ≤ x 1 + 2 * (x 4 + x 5 + x 6 + x 7 + 20971)
def CDN1 (x : ℕ→ℚ) : Prop := x 5 ≤ 52109
def CDC1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 13 + x 1 - 4
def CDC2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 13 + 2 * x 12 - 2
def CDF1 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 1 - x 8 - 4
def CDF2 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ 4 * x 12 - 4
def CDF3 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 9 - x 8 + 2 * x 12 - 2
def CDP1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 10
def CDP2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 8 + 4 * x 14
def CDS1 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ x 1 / 2 - 1
def CDS2 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ (x 8 + x 1 - x 13) / 2 - x 12 / 4 - 7 / 4
def CD_R0 (x : ℕ→ℚ) : Prop := (231282119:ℚ) + (-660:ℚ)*x 4 + (-660:ℚ)*x 5 + (-360:ℚ)*x 7 + (-920:ℚ)*x 23 < 0
def CD_R1 (x : ℕ→ℚ) : Prop := (231282120:ℚ) + (-1:ℚ)*x 1 + (-660:ℚ)*x 4 + (-660:ℚ)*x 5 + (-360:ℚ)*x 7 + (-919:ℚ)*x 23 < 0
def CD_Q1C0 (x : ℕ→ℚ) : Prop := (-169314971063294673076:ℚ) + (636476614647154:ℚ)*x 1 + (1629827628110406:ℚ)*x 4 + (814779160675966:ℚ)*x 5 + (-740152892818976:ℚ)*x 6 + (27288380443170:ℚ)*x 7 + (-33852207210760:ℚ)*x 23 ≤ 0
def CD_Q1C1 (x : ℕ→ℚ) : Prop := (-169305711482335843546:ℚ) + (636476336171964:ℚ)*x 1 + (1629836728442486:ℚ)*x 4 + (814788617606246:ℚ)*x 5 + (-740083510005336:ℚ)*x 6 + (27205057803420:ℚ)*x 7 + (-33856742162160:ℚ)*x 23 ≤ 0
def CD_Q1C2 (x : ℕ→ℚ) : Prop := (-169318655442957875846:ℚ) + (636471801220564:ℚ)*x 1 + (1629846504362486:ℚ)*x 4 + (814798393526246:ℚ)*x 5 + (-740083510005336:ℚ)*x 6 + (27210390123420:ℚ)*x 7 + (-33847657447360:ℚ)*x 23 ≤ 0
def CD_Q2C0 (x : ℕ→ℚ) : Prop := (-338629940011492814634:ℚ) + (1272953221337874:ℚ)*x 1 + (3259655235847450:ℚ)*x 4 + (1629558311167090:ℚ)*x 5 + (-1480305776385408:ℚ)*x 6 + (54576760545240:ℚ)*x 7 + (-67704413998320:ℚ)*x 23 ≤ 0
def CD_Q2C1 (x : ℕ→ℚ) : Prop := (-338611420849575155574:ℚ) + (1272952664387494:ℚ)*x 1 + (3259673436511610:ℚ)*x 4 + (1629577225027650:ℚ)*x 5 + (-1480167010758128:ℚ)*x 6 + (54410115265740:ℚ)*x 7 + (-67713483901120:ℚ)*x 23 ≤ 0
def CD_Q2C2 (x : ℕ→ℚ) : Prop := (-338637308770819220174:ℚ) + (1272943594484694:ℚ)*x 1 + (3259692988351610:ℚ)*x 4 + (1629596776867650:ℚ)*x 5 + (-1480167010758128:ℚ)*x 6 + (54420779905740:ℚ)*x 7 + (-67695314471520:ℚ)*x 23 ≤ 0
def CD_FailQ1 (x : ℕ→ℚ) : Prop := CD_R0 x ∨ CD_R1 x ∨ CD_Q1C0 x ∨ CD_Q1C1 x ∨ CD_Q1C2 x
def CD_FailQ2 (x : ℕ→ℚ) : Prop := CD_R0 x ∨ CD_R1 x ∨ CD_Q2C0 x ∨ CD_Q2C1 x ∨ CD_Q2C2 x

structure CrossDirectRows6419 (x : ℕ→ℚ) : Prop where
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
  cdp100 : CDP100 x
  cdp101 : CDP101 x
  cdp702 : CDP702 x

def CompanionUpper (x : ℕ→ℚ) : Prop := CDC1 x ∨ CDC2 x
def FourthUpper (x : ℕ→ℚ) : Prop := CDF1 x ∨ CDF2 x ∨ CDF3 x
def PolarUpper (x : ℕ→ℚ) : Prop := CDP1 x ∨ CDP2 x
def SecondPlaneUpper (x : ℕ→ℚ) : Prop := CDS1 x ∨ CDS2 x

private theorem cdQ1_cut0 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CDP100 x) (h5 : ExtR1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CDP100 at h4; unfold ExtR1 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cdQ1_cut1 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CDP100 x) (h5 : CDP101 x) (h6 : ExtR2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CDP100 at h4; unfold CDP101 at h5; unfold ExtR2 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cdQ1_cut2 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut3 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut4 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut5 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut6 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut7 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut8 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut9 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut10 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut11 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut12 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut13 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut14 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut15 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut16 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut17 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut18 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C0 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C0 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut19 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C0 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C0 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut20 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q1C0 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q1C0 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut21 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C0 x) (h15 : CDC2 x) (h16 : CDF1 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C0 at h14; unfold CDC2 at h15; unfold CDF1 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut22 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q1C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q1C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut23 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q1C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q1C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut24 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C0 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C0 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut25 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q1C0 x) (h16 : CDC2 x) (h17 : CDF3 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q1C0 at h15; unfold CDC2 at h16; unfold CDF3 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut26 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C1 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C1 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut27 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C1 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C1 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut28 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q1C1 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q1C1 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut29 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C1 x) (h15 : CDC2 x) (h16 : CDF1 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C1 at h14; unfold CDC2 at h15; unfold CDF1 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut30 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q1C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q1C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut31 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q1C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q1C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut32 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C1 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C1 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut33 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q1C1 x) (h16 : CDC2 x) (h17 : CDF3 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q1C1 at h15; unfold CDC2 at h16; unfold CDF3 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut34 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C2 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C2 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut35 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C2 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C2 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut36 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q1C2 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q1C2 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut37 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C2 x) (h15 : CDC2 x) (h16 : CDF1 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C2 at h14; unfold CDC2 at h15; unfold CDF1 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut38 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q1C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q1C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut39 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q1C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q1C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut40 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q1C2 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q1C2 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut41 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q1C2 x) (h16 : CDC2 x) (h17 : CDF3 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q1C2 at h15; unfold CDC2 at h16; unfold CDF3 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut42 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut43 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut44 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut45 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut46 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut47 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut48 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut49 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut50 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut51 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut52 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut53 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut54 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut55 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut56 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut57 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut58 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut59 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut60 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut61 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut62 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut63 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut64 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut65 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut66 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut67 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut68 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut69 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut70 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut71 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut72 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut73 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut74 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut75 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut76 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut77 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut78 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut79 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut80 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut81 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut82 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut83 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut84 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut85 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut86 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut87 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut88 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut89 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]

theorem exclude_cross_direct_q1_6419 (x : ℕ→ℚ) (z : CrossDirectRows6419 x) (hn1 : CDN1 x)
    (fp : H16ExtPF x) (sh : CD_FailQ1 x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp|fp|fp|fp|fp|fp <;> rcases sh with sh|sh|sh|sh|sh <;> rcases hc with hc|hc <;> rcases hf with hf|hf|hf <;> rcases hp with hp|hp <;> rcases hs with hs|hs
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut5 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut5 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut16 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut16 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut17 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut17 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut45 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut45 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut46 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut47 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut48 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut48 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut46 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut47 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut49 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut49 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut46 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut47 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut53 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut53 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut54 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut55 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut56 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut56 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut54 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut55 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut57 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut57 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut54 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut55 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut61 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut61 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut62 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut63 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut64 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut64 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut62 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut63 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut65 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut65 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut62 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut63 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut69 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut69 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut70 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut71 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut72 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut72 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut70 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut71 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut73 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut73 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut70 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut71 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut77 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut77 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut78 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut79 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut80 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut80 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut78 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut79 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut81 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut81 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut78 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut79 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ1_cut85 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut85 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut86 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut87 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut88 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut88 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut86 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut87 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut89 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut89 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ1_cut86 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut87 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ1_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
private theorem cdQ2_cut0 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CDP100 x) (h5 : ExtR1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CDP100 at h4; unfold ExtR1 at h5; linarith only [h0,h1,h2,h3,h4,h5]
private theorem cdQ2_cut1 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CDP100 x) (h5 : CDP101 x) (h6 : ExtR2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CDP100 at h4; unfold CDP101 at h5; unfold ExtR2 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem cdQ2_cut2 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut3 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut4 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut5 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut6 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut7 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut8 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut9 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut10 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut11 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut12 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut13 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut14 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut15 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut16 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut17 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Lo x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Lo at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut18 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C0 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C0 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut19 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C0 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C0 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut20 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q2C0 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q2C0 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut21 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C0 x) (h15 : CDC2 x) (h16 : CDF1 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C0 at h14; unfold CDC2 at h15; unfold CDF1 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut22 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q2C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q2C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut23 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q2C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q2C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut24 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C0 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C0 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut25 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q2C0 x) (h16 : CDC2 x) (h17 : CDF3 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q2C0 at h15; unfold CDC2 at h16; unfold CDF3 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut26 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C1 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C1 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut27 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C1 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C1 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut28 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q2C1 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q2C1 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut29 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C1 x) (h15 : CDC2 x) (h16 : CDF1 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C1 at h14; unfold CDC2 at h15; unfold CDF1 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut30 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q2C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q2C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut31 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q2C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q2C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut32 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C1 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C1 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut33 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q2C1 x) (h16 : CDC2 x) (h17 : CDF3 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q2C1 at h15; unfold CDC2 at h16; unfold CDF3 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut34 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C2 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C2 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut35 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C2 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C2 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut36 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q2C2 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q2C2 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut37 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C2 x) (h15 : CDC2 x) (h16 : CDF1 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C2 at h14; unfold CDC2 at h15; unfold CDF1 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut38 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q2C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q2C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut39 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : CD_Q2C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold CD_Q2C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut40 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : CD_Q2C2 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold CD_Q2C2 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut41 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD3 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : CD_Q2C2 x) (h16 : CDC2 x) (h17 : CDF3 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD3 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold CD_Q2C2 at h15; unfold CDC2 at h16; unfold CDF3 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut42 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut43 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut44 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut45 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut46 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut47 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut48 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut49 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut50 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut51 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut52 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut53 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut54 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut55 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ1Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ1Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut56 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ1Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ1Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut57 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ1Hi x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ1Hi at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut58 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut59 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut60 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut61 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut62 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut63 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut64 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut65 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut66 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut67 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut68 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut69 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut70 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut71 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Lo x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Lo at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut72 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Lo x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Lo at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut73 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Lo x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Lo at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut74 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut75 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut76 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut77 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut78 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut79 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut80 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut81 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R0 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut82 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut83 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut84 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut85 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF1 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut86 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut87 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : CDP702 x) (h12 : CDN1 x) (h13 : ExtQ2Hi x) (h14 : CD_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold CDP702 at h11; unfold CDN1 at h12; unfold ExtQ2Hi at h13; unfold CD_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut88 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDN1 x) (h14 : ExtQ2Hi x) (h15 : CD_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDN1 at h13; unfold ExtQ2Hi at h14; unfold CD_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut89 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDN1 x) (h15 : ExtQ2Hi x) (h16 : CD_R1 x) (h17 : CDC2 x) (h18 : CDF3 x) (h19 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDN1 at h14; unfold ExtQ2Hi at h15; unfold CD_R1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]

theorem exclude_cross_direct_q2_6419 (x : ℕ→ℚ) (z : CrossDirectRows6419 x) (hn1 : CDN1 x)
    (fp : H16ExtPF x) (sh : CD_FailQ2 x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp|fp|fp|fp|fp|fp <;> rcases sh with sh|sh|sh|sh|sh <;> rcases hc with hc|hc <;> rcases hf with hf|hf|hf <;> rcases hp with hp|hp <;> rcases hs with hs|hs
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cdp100 z.cdp101 fp
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut5 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut5 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut16 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut16 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut17 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut17 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut42 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut43 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut44 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut45 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut45 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut46 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut47 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut48 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut48 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut46 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut47 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut49 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut49 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut46 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut47 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut50 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut51 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut52 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut53 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut53 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut54 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut55 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut56 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut56 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut54 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut55 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut57 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut57 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut54 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut55 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut58 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut59 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut60 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut61 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut61 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut62 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut63 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut64 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut64 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut62 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut63 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut65 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut65 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut62 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut63 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut66 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut67 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut68 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut69 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut69 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut70 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut71 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut72 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut72 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut70 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut71 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut73 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut73 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut70 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut71 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut74 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut75 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut76 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut77 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut77 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut78 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut79 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut80 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut80 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut78 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut79 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut81 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut81 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut78 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut79 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut82 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut83 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut84 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf
  · exact cdQ2_cut85 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut85 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut86 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut87 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut88 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut88 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut86 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut87 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut89 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut89 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hf hp
  · exact cdQ2_cut86 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut87 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 fp sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut32 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut33 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut40 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut41 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 hn1 sh hc hf hp
  · exact cdQ2_cut38 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd2 z.cd3 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 hn1 sh hc hp hs

/-- Clean 1-line integration hook for `n₁ > 52,109` (`TAN`) in `CrossDirect`.
All `720/720` branches for `n₁ ≤ 52,109` (`q = 1, 2`) are unconditionally closed above by
`B6419CrossDirectShear` (`+23.7..+43.1 WF` margin, `+12.6 wY` room). In integration,
`lane51`'s `LowTangentForced6419` / `lane55`'s `BandCaseBreaker6419PTH16Ext` discharge `n₁ > 52,109`. -/
def CrossDirectHighN1Hook6419 (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  52109 < n₁ → B6419CrossDirectShear.AffinePassH40 q t n₀ n₁ n₃ E tau

theorem affine_pass_H40_of_cross_direct_6419 (q : ℕ) (hq : q = 1 ∨ q = 2)
    (x : ℕ→ℚ) (z : CrossDirectRows6419 x) (t n₀ n₁ n₃ E tau : ℤ)
    (e1 : x 1 = t) (e4 : x 4 = n₀) (e5 : x 5 = n₁) (e6 : x 6 = n₃) (e7 : x 7 = E) (e23 : x 23 = tau)
    (fp : H16ExtPF x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x)
    (hHi : CrossDirectHighN1Hook6419 q t n₀ n₁ n₃ E tau) :
    B6419CrossDirectShear.AffinePassH40 q t n₀ n₁ n₃ E tau := by
  by_cases hn1_le : n₁ ≤ 52109
  · have hn1 : CDN1 x := by unfold CDN1; rw [e5]; exact_mod_cast hn1_le
    by_contra hno
    unfold B6419CrossDirectShear.AffinePassH40 at hno
    push_neg at hno
    rcases hq with rfl | rfl
    · apply exclude_cross_direct_q1_6419 x z hn1 fp ?_ hc hf hp hs
      by_contra hok; unfold CD_FailQ1 at hok; push_neg at hok
      obtain ⟨r0, r1, c0, c1, c2⟩ := hok
      unfold CD_R0 at r0; unfold CD_R1 at r1; unfold CD_Q1C0 at c0; unfold CD_Q1C1 at c1; unfold CD_Q1C2 at c2
      rw [e4, e5, e7, e23] at r0; rw [e1, e4, e5, e7, e23] at r1; rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
      have hr0 : 1048575 * (8656 + 920) + 920 * tau ≤ B6419CrossDirectShear.affineWeight n₀ n₁ E := by
        unfold B6419CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
      have hr1 : 1048575 * (8656 + 920 - 5) + 919 * tau ≤ B6419CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
        unfold B6419CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
      have hc0 : 0 < B6419CrossDirectShear.encodedCorner 1 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
        apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6419CrossDirectShear.encodedCorner]; push_cast; linarith only [c0]
      have hc1 : 0 < B6419CrossDirectShear.encodedCorner 1 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
        apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6419CrossDirectShear.encodedCorner]; push_cast; linarith only [c1]
      have hc2 : 0 < B6419CrossDirectShear.encodedCorner 1 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
        apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6419CrossDirectShear.encodedCorner]; push_cast; linarith only [c2]
      have hle := hno hr0 hr1 hc0 hc1; omega
    · apply exclude_cross_direct_q2_6419 x z hn1 fp ?_ hc hf hp hs
      by_contra hok; unfold CD_FailQ2 at hok; push_neg at hok
      obtain ⟨r0, r1, c0, c1, c2⟩ := hok
      unfold CD_R0 at r0; unfold CD_R1 at r1; unfold CD_Q2C0 at c0; unfold CD_Q2C1 at c1; unfold CD_Q2C2 at c2
      rw [e4, e5, e7, e23] at r0; rw [e1, e4, e5, e7, e23] at r1; rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
      have hr0 : 1048575 * (8656 + 920) + 920 * tau ≤ B6419CrossDirectShear.affineWeight n₀ n₁ E := by
        unfold B6419CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
      have hr1 : 1048575 * (8656 + 920 - 5) + 919 * tau ≤ B6419CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
        unfold B6419CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
      have hc0 : 0 < B6419CrossDirectShear.encodedCorner 2 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
        apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6419CrossDirectShear.encodedCorner]; push_cast; linarith only [c0]
      have hc1 : 0 < B6419CrossDirectShear.encodedCorner 2 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
        apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6419CrossDirectShear.encodedCorner]; push_cast; linarith only [c1]
      have hc2 : 0 < B6419CrossDirectShear.encodedCorner 2 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
        apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6419CrossDirectShear.encodedCorner]; push_cast; linarith only [c2]
      have hle := hno hr0 hr1 hc0 hc1; omega
  · exact hHi (by omega)

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6419CrossDirectCuts

