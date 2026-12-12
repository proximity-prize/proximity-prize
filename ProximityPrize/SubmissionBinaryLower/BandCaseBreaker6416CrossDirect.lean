import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416Cuts
import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407

set_option Elab.async false
set_option linter.unusedVariables false

/-! # `64.16` Wall #2b Breaker: Uniform `GradedShear` (`B6416CrossDirectShear`, `s=700, reg=250, J=8582, T1=120M, H≤40*q`)
Self-contained `GradedShear` payer (`cost ≤ 107e15*q ≤ 113e15*q << 4900e15*q` native budget!)
unconditionally closing `CrossDirect` (`720/720` for `q=1` and `720/720` for `q=2`) at `64.16`! -/

namespace ProximityPrize.SubmissionBinaryLower.B6416CrossDirectShear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix701 : affineMoments 1048575 700 8582 701 = ![246051,114823800,0,120401308673100,63240787380545775,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8583 : affineMoments 1048575 700 8582 8583 = ![5767392,25742130022,0,26992551999316750,154763714882146609225,0,0,0] := by
  apply extendPairReceipt 1048575 700 8582 701 3941 0 700 0 701 0 0 (by decide) _ _ sourcePrefix701
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix9283 : affineMoments 1048575 700 8582 9283 = ![6012392,27902009422,57289400,29257347426838300,174736769507274040850,536580266137489525,511723335200,20065704400] := by
  apply extendPairReceipt 1048575 700 8582 8583 350 1 699 2 699 2 (-2) (by decide) _ _ sourcePrefix8583
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 700 8582 9283 = ![6012392,27902009422,57289400,29257347426838300,174736769507274040850,536580266137489525,511723335200,20065704400] := sourcePrefix9283

private theorem cofactorPrefix700 : affineMoments 1048575 699 8578 700 = ![245350,114333100,0,119886773165950,62880612525540775,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8578 : affineMoments 1048575 699 8578 8578 = ![5756011,25675536118,0,26922723303165961,154272891072902280943,0,0,0] := by
  apply extendPairReceipt 1048575 699 8578 700 3939 0 699 0 700 0 0 (by decide) _ _ cofactorPrefix700
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix8579 : affineMoments 1048575 699 8578 8579 = ![5756710,25681532140,0,26929010581690660,154326823348087148965,0,0,0] := by
  rw [show 8579 = 8578 + 1 by decide, momentsNext, cofactorPrefix8578]
  decide +kernel

private theorem cofactorPrefix9277 : affineMoments 1048575 699 8578 9277 = ![6001010,27834181241,57043701,29186224498927935,174223213924643782666,534009594495288751,509271749177,19950881999] := by
  apply extendPairReceipt 1048575 699 8578 8579 349 1 699 2 697 2 (-2) (by decide) _ _ cofactorPrefix8579
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9278 : affineMoments 1048575 699 8578 9278 = ![6001011,27834190518,57044400,29186234226557511,174223304167863359218,534016394108362375,509278233800,19951370600] := by
  rw [show 9278 = 9277 + 1 by decide, momentsNext, cofactorPrefix9277]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 699 8578 9278 = ![6001011,27834190518,57044400,29186234226557511,174223304167863359218,534016394108362375,509278233800,19951370600] := cofactorPrefix9278

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 84, 1927114916, 400, 1356, 431696, 883098730, 1927160862 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3000 11382 12044702199 14679700 q (120028000 * q)
      (113000000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_3000_700 : rankKerD 3000 700 = 5627718050 ∧ localMoment 3000 700 = 12619710211975 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3000_699 : rankKerD 3000 699 = 5620570400 ∧ localMoment 3000 699 = 12601651192075 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2999_699 : rankKerD 2999 699 = 5616618050 ∧ localMoment 2999 699 = 12589064144425 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2998_699 : rankKerD 2998 699 = 5612667099 ∧ localMoment 2998 699 = 12576485487977 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3250_700 : rankKerD 3250 700 = 6661086925 ∧ localMoment 3250 700 = 16042005807725 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3248_699 : rankKerD 3248 699 = 6643948724 ∧ localMoment 3248 699 = 15989525016227 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3247_699 : rankKerD 3247 699 = 6639649422 ∧ localMoment 3247 699 = 15974770559433 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (3000 * A + 250 * (regular f).card + 250 * (three f).card) - 1

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000 + (if i ∈ regular f then 250 else 0) + (if i ∈ three f then 250 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 250 else 0

def affineWeight (n₀ n₁ E : ℤ) : ℤ :=
  (9938337999 : ℤ) - 500 * (n₀ + n₁ + E)

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 700 : ℤ) * (T + 1) - q * (localMoment m 700) -
    ((rankKerD (m - k) 699 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 699))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 120000000 * q
  (W + 1) * ((T + 1) * 6012392 - q * 27902009422 - h * 57289400) -
    (T + 1) * 29257347426838300 + q * 174736769507274040850 + h * 536580266137489525 -
    tau * ((T + 1) * 57289400 - q * 511723335200 - h * 20065704400)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 120000000 * q
  (W - WF + 2) * ((T - H + 1) * 6001011 - q * 27834190518 - h * 57044400) -
    (T - H + 1) * 29186234226557511 + q * 174223304167863359218 + h * 534016394108362375 -
    tau * ((T - H + 1) * 57044400 - q * 509278233800 - h * 19951370600)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 120000000 * q
  n₀ * localCost q T H 3000 0 +
  n₁ * localCost q T H 3000 1 +
  nₑ * localCost q T H 3000 2 +
  nᵣ * localCost q T H 3250 2 +
  n₃ * localCost q T H 3250 3 +
  nᵣ * (feeRows 3250 700 250 8582) * ((T : ℤ) + 700 * H + 1)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * groupedDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E

def encodedCorner (q : ℕ) (idx : Fin 3) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  if q = 1 then
    match idx with
    | ⟨0, _⟩ => (-192630031160498979530:ℤ)+720093461805438*t+1896757858971146*n₀+948219064685246*n₁-849877629175996*n₃+16013605750*E-29397840365600*tau
    | ⟨1, _⟩ => (-192618476243581806880:ℤ)+720093251770053*t+1896761619761326*n₀+948223102139926*n₁-849840186224856*n₃+20327627000*E-29399836919600*tau
    | ⟨2, _⟩ => (-192624429649971998630:ℤ)+720091255216053*t+1896765907261326*n₀+948227389639926*n₁-849840186224856*n₃+24615127000*E-29395835236600*tau
  else
    match idx with
    | ⟨0, _⟩ => (-385260060716453561770:ℤ)+1440186917609865*t+3793515702135690*n₀+1896438121468590*n₁-1699755251269388*n₃+32027211500*E-58795680486200*tau
    | ⟨1, _⟩ => (-385236950882619216470:ℤ)+1440186497539095*t+3793523223716050*n₀+1896446196377950*n₁-1699680365367108*n₃+40655254000*E-58799673594200*tau
    | ⟨2, _⟩ => (-385248857695399599970:ℤ)+1440182504431095*t+3793531798716050*n₀+1896454771377950*n₁-1699680365367108*n₃+49230254000*E-58791670228200*tau

theorem corner0_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows,
      local_3000_700.1, local_3000_700.2, local_3000_699.1, local_3000_699.2,
      local_2999_699.1, local_2999_699.2, local_2998_699.1, local_2998_699.2,
      local_3250_700.1, local_3250_700.2, local_3248_699.1, local_3248_699.2,
      local_3247_699.1, local_3247_699.2] <;> ring

theorem corner1_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows,
      local_3000_700.1, local_3000_700.2, local_3000_699.1, local_3000_699.2,
      local_2999_699.1, local_2999_699.2, local_2998_699.1, local_2998_699.2,
      local_3250_700.1, local_3250_700.2, local_3248_699.1, local_3248_699.2,
      local_3247_699.1, local_3247_699.2] <;> ring

theorem corner2_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) (35 * q) t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows,
      local_3000_700.1, local_3000_700.2, local_3000_699.1, local_3000_699.2,
      local_2999_699.1, local_2999_699.2, local_2998_699.1, local_2998_699.2,
      local_3250_700.1, local_3250_700.2, local_3248_699.1, local_3248_699.2,
      local_3247_699.1, local_3247_699.2] <;> ring

def AffinePassH40 (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  (1048575 * (8582 + 700) + 700 * tau ≤ affineWeight n₀ n₁ E) ∧
  (1048575 * (8582 + 700 - 5) + 699 * tau ≤ affineWeight n₀ n₁ E - (t + 5242874)) ∧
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
    ((2 * (3000 * 1481627 + 250 * nr + 250 * n₃) - 1 : ℕ) : ℤ) =
      affineWeight n₀ n₁ E := by
  have pos : 1 ≤ 2 * (3000 * 1481627 + 250 * nr + 250 * n₃) := by omega
  zify [pos]; unfold affineWeight; omega

private theorem uniform_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      (if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i) =
        (if i ∈ Az then 2 * 3000 else 0) +
        (if i ∈ regular f then 2 * 250 else 0) +
        (if i ∈ three f then 2 * 250 else 0) := by
    by_cases hA : i ∈ Az
    · simp only [ite_eq_left hA, primaryDepth]; split_ifs <;> omega
    · have nt : i ∉ three f := fun ht => hA (forced ht)
      simp only [ite_eq_right hA, ite_eq_right nt, missDepth]; split_ifs <;> omega
  simp only [split, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  unfold weight; have hA : A = 1481627 := rfl; rw [hA] at many ⊢; omega

private theorem order_at (k r t l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (3000 + r + t) k 700 ≤ l + 2 * r) :
    (2 * 3000 : ℤ) + 2 * (t : ℤ) + 700 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 21128)
    (wt : weightedSupportDegree Q wY + 2 * 250 * (regular f).card ≤ weight f + 700 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 12044702199 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481627 := rfl; rw [hA] at wt; omega

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az)
    (wt : weightedSupportDegree Q wY + 2 * 250 * (regular f).card ≤ weight f + 700 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 700 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 500 else 0))
    (gapHi : G_val f.WF f.k Az < 20972) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 14679700 := by
  classical
  have site (i : I) :
      (6000 : ℤ) + (if i ∈ three f then (500 : ℤ) else 0) + 700 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 250 else 0) (if i ∈ three f then 250 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6416RTNative.charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 500 * ((regular f).card : ℤ) ≤
      2 * (3000 * 1481627 + 250 * ((regular f).card : ℤ) + 250 * ((three f).card : ℤ)) - 1 + 700 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hpos : 1 ≤ 2 * (3000 * 1481627 + 250 * (regular f).card + 250 * (three f).card) := by omega
    have hW : (weight f : ℤ) = 2 * (3000 * 1481627 + 250 * ((regular f).card : ℤ) + 250 * ((three f).card : ℤ)) - 1 := by
      unfold weight; have hA : A = 1481627 := rfl; rw [hA]; zify [hpos]
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 20971 := by omega
  change _ - _ + 2 * (3000 : ℤ) * ((Az.card : ℤ) - (1481627 : ℕ)) ≤ (14679700 : ℕ)
  push_cast at sumL hG ⊢; nlinarith only [wI, sumL, hG]

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      (count f.k 0 : ℤ) * localCost q T H 3000 0 +
      (count f.k 1 : ℤ) * localCost q T H 3000 1 +
      (exceptionalCount f : ℤ) * localCost q T H 3000 2 +
      ((regular f).card : ℤ) * localCost q T H 3250 2 +
      (count f.k 3 : ℤ) * localCost q T H 3250 3 := by
  classical
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have ne_eq : s2e.card = exceptionalCount f := by
    let B := Finset.univ.filter (fun i : I => f.k i = 2)
    have hsplit := Finset.card_filter_add_card_filter_not (s := B) (fun i => i ∈ regular f)
    have h1 : B.filter (fun i => i ∈ regular f) = regular f := by
      ext i; constructor
      · intro h; exact (Finset.mem_filter.mp h).2
      · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h).2.1⟩, h⟩
    have h2 : B.filter (fun i => i ∉ regular f) = s2e := by ext i; simp only [B, s2e, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, h2] at hsplit; change s2e.card = B.card - (regular f).card; omega
  have hpart : ∀ i : I,
      localCost q T H (primaryDepth f i) (f.k i) =
      (if i ∈ s0 then localCost q T H 3000 0 else 0) +
      (if i ∈ s1 then localCost q T H 3000 1 else 0) +
      (if i ∈ s2e then localCost q T H 3000 2 else 0) +
      (if i ∈ s2r then localCost q T H 3250 2 else 0) +
      (if i ∈ s3 then localCost q T H 3250 3 else 0) := by
    intro i; have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · have nr := notreg (by decide); have nt := notthree (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, nt, primaryDepth]
    · have nr := notreg (by decide); have nt := notthree (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, nt, primaryDepth]
    · have nt := notthree (by decide)
      by_cases hr : i ∈ regular f <;> simp [s0, s1, s2e, s2r, s3, hki, hr, nt, primaryDepth]
    · have nr := notreg (by decide); have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, nr, ht, primaryDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold count; rw [ne_eq]

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J → ℕ) :
    (∑ i : J, ((f i : ℤ) - (g i : ℤ))) = (((∑ i : J, f i) : ℕ) : ℤ) - (((∑ i : J, g i) : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 3250 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  refine ⟨fibre.1, fibre.2, ?_⟩
  simp [primaryDepth, h, nt]

private theorem depth_le {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primaryDepth f i ≤ 3500 := by
  unfold primaryDepth; split_ifs <;> omega

theorem payment_of_affine_H40 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 21128)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (pass : AffinePassH40 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (113000000000000000 * q + 2097152 * (40 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 120000000 * q
  have height : H ≤ 40 * q := window.height.le
  have hT : H ≤ T := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
  have hseed : h + 5 * q ≤ H :=
    (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := by omega
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card; intro i hi'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi').2.1⟩
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    unfold exceptionalCount; omega
  have hW_eq : (weight f : ℤ) = affineWeight (count f.k 0) (count f.k 1) (exceptionalCount f) := by
    unfold weight; have hA : A = 1481627 := rfl
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    rw [hA, h3]; exact weight_affine (regular f).card _ _ _ _ part
  have roomS : 1048575 * (8582 + 700) + 700 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have roomC : 1048575 * (8582 + 700 - 5) + 699 * d.natDegree ≤ weight f - f.WF := by
    have := pass.2.1; rw [← hW_eq] at this; have hWF_le : f.WF ≤ weight f := by omega
    zify [hWF_le] at *; linarith only [this]
  have hWF_le : f.WF ≤ weight f := by omega
  have sr : q * (8582 + 700) + h * 700 ≤ T + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
  have cr : q * (8582 + 700 - 5) + h * 699 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
  have lowG : rectangleDimension 1048575 (weight f) 700 q T 8582 d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (weight f) 700 q T 8582 d.natDegree h) : ℤ) := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f) 700 q T 8582 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (weight f - f.WF) 699 q (T - H) 8578 d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (weight f - f.WF) 699 q (T - H) 8578 d.natDegree h 2 := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f - f.WF) 699 q (T - H) 8578 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (weight f) 700 q T 8582 d.natDegree h 1 = sourcePart q h (weight f) d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), source_moments]
    dsimp only [sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (weight f - f.WF) 699 q (T - H) 8578 d.natDegree h 2 = cofactorPart q H h (weight f) f.WF d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), cofactor_moments,
      Nat.cast_sub hWF_le, Nat.cast_sub hT]
    dsimp only [cofactorPart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have pos := raw_margin_positive_H40 q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) := by omega
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 700 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 699 q (T - H)) := by
    have hd := depth_le f i
    have r1 : q * (700 + 2 * primaryDepth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
    have r2 : q * (699 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
    have a := seeds_exact (primaryDepth f i) 700 q T r1
    have b := seeds_exact (primaryDepth f i - f.k i) 699 q (T - H) r2
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have budget : rectangleDimension 1048575 (weight f - f.WF) 699 q (T - H) 8578 d.natDegree h 2 +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * (feeRows 3250 700 250 8582) * ((T : ℤ) + 700 * H + 1)) <
      rectangleDimension 1048575 (weight f) 700 q T 8582 d.natDegree h 1 := by
    rw [se, ce, local_cost_grouped f T H kcap]
    unfold rawMargin groupedDebt at pos; rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos; dsimp only [T] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have rr : (Fintype.card (B6402RegularSystem.Tests 3250 700 250 8582 (T + 700 * H)) : ℤ) =
      (feeRows 3250 700 250 8582 : ℤ) * ((T : ℤ) + 700 * H + 1) := by
    rw [B6402RegularSystem.card_tests 3250 700 250 8582 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, feeRows]
  have num_surp :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 700 q T)) +
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3250 700 250 8582 (T + 700 * H)) +
        Fintype.card (GradedSlots wY (weight f - f.WF) 699 q (T - H) 8578 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 700 q T 8582 d.natDegree h) +
        ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 699 q (T - H)) := by
    apply Int.ofNat_lt.mp
    push_cast
    rw [rr]
    push_cast at budget ⊢
    linarith only [lowG, highG, budget]
  obtain ⟨r, rmem, ronto⟩ := regular_enum (regular f)
  have facts (j : Fin (regular f).card) := regular_site f (r j) (rmem j)
  have exRows : Fintype.card (ExceptionalRows Empty 700 (8582 + 700) T H Empty.elim) = 0 := by simp [ExceptionalRows]
  have exCols : Fintype.card (ExceptionalColumns Empty 700 (8582 + 700) T H Empty.elim Empty.elim) = 0 := by simp [ExceptionalColumns]
  have num_full :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 700 q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 700 250 8582 (T + 700 * H))) +
        Fintype.card (ExceptionalRows Empty 700 (8582 + 700) T H Empty.elim) +
        Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 699 q (T - mixed q f.F) 8578 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 700 q T 8582 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 699 q (T - H))) +
        Fintype.card (ExceptionalColumns Empty 700 (8582 + 700) T H Empty.elim Empty.elim) := by
    have tc : (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 700 250 8582 (T + 700 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3250 700 250 8582 (T + 700 * H)) := by
      have eq : ∀ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 700 250 8582 (T + 700 * H)) =
          Fintype.card (B6402RegularSystem.Tests 3250 700 250 8582 (T + 700 * H)) := fun j => by rw [(facts j).2.2]
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]
    rw [tc, exRows, exCols, add_zero, add_zero, f.fw]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ (250 : ℕ) = 250 := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missDepth f i ≠ 0) : (∃ j, r j = i ∧ 250 = missDepth f i) ∨ (∃ j : Empty, Empty.elim j = i ∧ Empty.elim j = missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, by simp [missDepth, hr]⟩
    · exact (non (by simp [missDepth, hr])).elim
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := interpolate_cleared
    (J := 8582) (JB := 8582 + 700) (by decide : 1 < wY) (by decide) hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r Empty.elim (regular f) 250 f.k (primaryDepth f) (missDepth f)
    (fun _ => 250) Empty.elim (fun _ => 1) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) num_full
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 120028000 * q := by
    have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 700 height) T)
    dsimp [T] at h1; rcases hq with rfl | rfl <;> omega
  have qw : weightedSupportDegree Q wY ≤ 12044702199 := cleaned_weight hi n3 wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨dz⟩ := native z hz; intro i hi'; rw [← dz.fitSet]; apply dz.forcedFits i; rw [dz.orders]; exact (Finset.mem_filter.mp hi').2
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
        2 * (3000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 14679700 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) wt ordQ (gap z hzS)
  let cost := 113000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 3000 11382 (120028000 * q) 12044702199 14679700
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]; dsimp only [cost]; omega

end ProximityPrize.SubmissionBinaryLower.B6416CrossDirectShear

-- ============================================================================
-- Section 2: Unconditional `64.16` `CrossDirect` Closure (`0/720` for q=1,2!)
-- ============================================================================
namespace ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416CrossDirectCuts

open BandCaseBreaker6416Cuts (H16ExtPF ExtR1 ExtR2 ExtQ1Lo ExtQ1Hi ExtQ2Lo ExtQ2Hi)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def CD0 (x : ℕ→ℚ) : Prop := 0 ≤ x 4
def CD1 (x : ℕ→ℚ) : Prop := 0 ≤ x 5
def CD2 (x : ℕ→ℚ) : Prop := 0 ≤ x 6
def CD3 (x : ℕ→ℚ) : Prop := 0 ≤ x 7
def CD4 (x : ℕ→ℚ) : Prop := x 7 + 3 * x 6 ≤ 63384
def CD5 (x : ℕ→ℚ) : Prop := x 2 = x 1 + 5242874
def CD6 (x : ℕ→ℚ) : Prop := x 3 = x 4 + x 5
def CD7 (x : ℕ→ℚ) : Prop := x 1 + 2 * x 3 < 416360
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
def CDP702 (x : ℕ→ℚ) : Prop := 3 * x 23 ≤ x 1 + 2 * (x 4 + x 5 + x 6 + x 7 + 20971)
def CDC1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 13 + x 1 - 4
def CDC2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 13 + 2 * x 12 - 2
def CDF1 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 1 - x 8 - 4
def CDF2 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ 4 * x 12 - 4
def CDF3 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 9 - x 8 + 2 * x 12 - 2
def CDP1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 10
def CDP2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 8 + 4 * x 14
def CDS1 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ x 1 / 2 - 1
def CDS2 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ (x 8 + x 1 - x 13) / 2 - x 12 / 4 - 7 / 4
def CDS_R0 (x : ℕ→ℚ) : Prop := (205464849:ℚ) + (-500:ℚ)*x 4 + (-500:ℚ)*x 5 + (-500:ℚ)*x 7 + (-700:ℚ)*x 23 < 0
def CDS_R1 (x : ℕ→ℚ) : Prop := (205464850:ℚ) + (-1:ℚ)*x 1 + (-500:ℚ)*x 4 + (-500:ℚ)*x 5 + (-500:ℚ)*x 7 + (-699:ℚ)*x 23 < 0
def CDS_Q1C0 (x : ℕ→ℚ) : Prop := (-192630031160498979530:ℚ) + (720093461805438:ℚ)*x 1 + (1896757858971146:ℚ)*x 4 + (948219064685246:ℚ)*x 5 + (-849877629175996:ℚ)*x 6 + (16013605750:ℚ)*x 7 + (-29397840365600:ℚ)*x 23 ≤ 0
def CDS_Q1C1 (x : ℕ→ℚ) : Prop := (-192618476243581806880:ℚ) + (720093251770053:ℚ)*x 1 + (1896761619761326:ℚ)*x 4 + (948223102139926:ℚ)*x 5 + (-849840186224856:ℚ)*x 6 + (20327627000:ℚ)*x 7 + (-29399836919600:ℚ)*x 23 ≤ 0
def CDS_Q1C2 (x : ℕ→ℚ) : Prop := (-192624429649971998630:ℚ) + (720091255216053:ℚ)*x 1 + (1896765907261326:ℚ)*x 4 + (948227389639926:ℚ)*x 5 + (-849840186224856:ℚ)*x 6 + (24615127000:ℚ)*x 7 + (-29395835236600:ℚ)*x 23 ≤ 0
def CDS_Q2C0 (x : ℕ→ℚ) : Prop := (-385260060716453561770:ℚ) + (1440186917609865:ℚ)*x 1 + (3793515702135690:ℚ)*x 4 + (1896438121468590:ℚ)*x 5 + (-1699755251269388:ℚ)*x 6 + (32027211500:ℚ)*x 7 + (-58795680486200:ℚ)*x 23 ≤ 0
def CDS_Q2C1 (x : ℕ→ℚ) : Prop := (-385236950882619216470:ℚ) + (1440186497539095:ℚ)*x 1 + (3793523223716050:ℚ)*x 4 + (1896446196377950:ℚ)*x 5 + (-1699680365367108:ℚ)*x 6 + (40655254000:ℚ)*x 7 + (-58799673594200:ℚ)*x 23 ≤ 0
def CDS_Q2C2 (x : ℕ→ℚ) : Prop := (-385248857695399599970:ℚ) + (1440182504431095:ℚ)*x 1 + (3793531798716050:ℚ)*x 4 + (1896454771377950:ℚ)*x 5 + (-1699680365367108:ℚ)*x 6 + (49230254000:ℚ)*x 7 + (-58791670228200:ℚ)*x 23 ≤ 0
def CDS_FailQ1 (x : ℕ→ℚ) : Prop := CDS_R0 x ∨ CDS_R1 x ∨ CDS_Q1C0 x ∨ CDS_Q1C1 x ∨ CDS_Q1C2 x
def CDS_FailQ2 (x : ℕ→ℚ) : Prop := CDS_R0 x ∨ CDS_R1 x ∨ CDS_Q2C0 x ∨ CDS_Q2C1 x ∨ CDS_Q2C2 x

structure CrossDirectRows6416 (x : ℕ→ℚ) : Prop where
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
  cdp702 : CDP702 x

def CompanionUpper (x : ℕ→ℚ) : Prop := CDC1 x ∨ CDC2 x
def FourthUpper (x : ℕ→ℚ) : Prop := CDF1 x ∨ CDF2 x ∨ CDF3 x
def PolarUpper (x : ℕ→ℚ) : Prop := CDP1 x ∨ CDP2 x
def SecondPlaneUpper (x : ℕ→ℚ) : Prop := CDS1 x ∨ CDS2 x

-- q = 1 cuts (104 unique cuts across 720 branches)
private theorem cdQ1_cut0 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR1 x) (h13 : CDC1 x) (h14 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR1 at h12; unfold CDC1 at h13; unfold CDF1 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ1_cut1 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR1 x) (h13 : CDC1 x) (h14 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR1 at h12; unfold CDC1 at h13; unfold CDF2 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ1_cut2 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR1 x) (h14 : CDC1 x) (h15 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR1 at h13; unfold CDC1 at h14; unfold CDF3 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ1_cut3 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR1 x) (h14 : CDC2 x) (h15 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR1 at h13; unfold CDC2 at h14; unfold CDF1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ1_cut4 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR1 x) (h13 : CDC2 x) (h14 : CDF2 x) (h15 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR1 at h12; unfold CDC2 at h13; unfold CDF2 at h14; unfold CDP1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ1_cut5 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : ExtR1 x) (h12 : CDC2 x) (h13 : CDP2 x) (h14 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold ExtR1 at h11; unfold CDC2 at h12; unfold CDP2 at h13; unfold CDS1 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ1_cut6 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : ExtR1 x) (h12 : CDC2 x) (h13 : CDP2 x) (h14 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold ExtR1 at h11; unfold CDC2 at h12; unfold CDP2 at h13; unfold CDS2 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ1_cut7 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : ExtR1 x) (h15 : CDC2 x) (h16 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold ExtR1 at h14; unfold CDC2 at h15; unfold CDF3 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut8 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR2 x) (h14 : CDC1 x) (h15 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR2 at h13; unfold CDC1 at h14; unfold CDF1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ1_cut9 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR2 x) (h14 : CDC1 x) (h15 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR2 at h13; unfold CDC1 at h14; unfold CDF2 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ1_cut10 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : ExtR2 x) (h15 : CDC1 x) (h16 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold ExtR2 at h14; unfold CDC1 at h15; unfold CDF3 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut11 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : ExtR2 x) (h15 : CDC2 x) (h16 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold ExtR2 at h14; unfold CDC2 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut12 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR2 x) (h14 : CDC2 x) (h15 : CDF2 x) (h16 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR2 at h13; unfold CDC2 at h14; unfold CDF2 at h15; unfold CDP1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut13 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR2 x) (h13 : CDC2 x) (h14 : CDP2 x) (h15 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR2 at h12; unfold CDC2 at h13; unfold CDP2 at h14; unfold CDS1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ1_cut14 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR2 x) (h13 : CDC2 x) (h14 : CDP2 x) (h15 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR2 at h12; unfold CDC2 at h13; unfold CDP2 at h14; unfold CDS2 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ1_cut15 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : ExtR2 x) (h16 : CDC2 x) (h17 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold ExtR2 at h15; unfold CDC2 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut16 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut17 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut18 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut19 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut20 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut21 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut22 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut23 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Lo x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Lo at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut24 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut25 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut26 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut27 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut28 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut29 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut30 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut31 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Lo x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Lo at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut32 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C0 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C0 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut33 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C0 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C0 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut34 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q1C0 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q1C0 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut35 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q1C0 x) (h16 : CDC2 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q1C0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut36 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C0 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C0 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut37 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q1C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q1C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut38 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q1C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q1C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut39 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : CDS_Q1C0 x) (h17 : CDC2 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold CDS_Q1C0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut40 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C1 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C1 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut41 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C1 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C1 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut42 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q1C1 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q1C1 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut43 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q1C1 x) (h16 : CDC2 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q1C1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut44 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C1 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C1 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut45 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q1C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q1C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut46 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q1C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q1C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut47 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : CDS_Q1C1 x) (h17 : CDC2 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold CDS_Q1C1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut48 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C2 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C2 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut49 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C2 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C2 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut50 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q1C2 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q1C2 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut51 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q1C2 x) (h16 : CDC2 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q1C2 at h15; unfold CDC2 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut52 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q1C2 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q1C2 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut53 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q1C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q1C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut54 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q1C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q1C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ1_cut55 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : CDS_Q1C2 x) (h17 : CDC2 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold CDS_Q1C2 at h16; unfold CDC2 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut56 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut57 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut58 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut59 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut60 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut61 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut62 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut63 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Hi x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Hi at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut64 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut65 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut66 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut67 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut68 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut69 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut70 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut71 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Hi x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Hi at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut72 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut73 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut74 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut75 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut76 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut77 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut78 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut79 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Lo x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Lo at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut80 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut81 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut82 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut83 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut84 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut85 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut86 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut87 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Lo x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Lo at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut88 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut89 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut90 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut91 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut92 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut93 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut94 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut95 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Hi x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Hi at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut96 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut97 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut98 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut99 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut100 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut101 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut102 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ1_cut103 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Hi x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Hi at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]

theorem exclude_cross_direct_q1_6416 (x : ℕ→ℚ) (z : CrossDirectRows6416 x)
    (fp : H16ExtPF x) (sh : CDS_FailQ1 x)
    (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp|fp|fp|fp|fp|fp <;> rcases sh with sh|sh|sh|sh|sh <;> rcases hc with hc|hc <;> rcases hf with hf|hf|hf <;> rcases hp with hp|hp <;> rcases hs with hs|hs
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ1_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ1_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut20 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut22 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut28 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut29 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut30 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut60 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut60 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut61 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut62 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut68 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut68 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut69 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut70 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut76 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut76 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut77 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut78 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut84 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut84 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut85 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut86 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut92 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut92 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut93 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut94 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut100 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut100 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ1_cut101 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut102 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ1_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ1_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ1_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf

-- q = 2 cuts (104 unique cuts across 720 branches)
private theorem cdQ2_cut0 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR1 x) (h13 : CDC1 x) (h14 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR1 at h12; unfold CDC1 at h13; unfold CDF1 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ2_cut1 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR1 x) (h13 : CDC1 x) (h14 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR1 at h12; unfold CDC1 at h13; unfold CDF2 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ2_cut2 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR1 x) (h14 : CDC1 x) (h15 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR1 at h13; unfold CDC1 at h14; unfold CDF3 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ2_cut3 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD10 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR1 x) (h14 : CDC2 x) (h15 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD10 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR1 at h13; unfold CDC2 at h14; unfold CDF1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ2_cut4 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD14 x) (h9 : CD15 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR1 x) (h13 : CDC2 x) (h14 : CDF2 x) (h15 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD14 at h8; unfold CD15 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR1 at h12; unfold CDC2 at h13; unfold CDF2 at h14; unfold CDP1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ2_cut5 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : ExtR1 x) (h12 : CDC2 x) (h13 : CDP2 x) (h14 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold ExtR1 at h11; unfold CDC2 at h12; unfold CDP2 at h13; unfold CDS1 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ2_cut6 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD11 x) (h6 : CD12 x) (h7 : CD13 x) (h8 : CD16 x) (h9 : CD17 x) (h10 : CD18 x) (h11 : ExtR1 x) (h12 : CDC2 x) (h13 : CDP2 x) (h14 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD11 at h5; unfold CD12 at h6; unfold CD13 at h7; unfold CD16 at h8; unfold CD17 at h9; unfold CD18 at h10; unfold ExtR1 at h11; unfold CDC2 at h12; unfold CDP2 at h13; unfold CDS2 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cdQ2_cut7 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD6 x) (h3 : CD7 x) (h4 : CD8 x) (h5 : CD9 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : ExtR1 x) (h15 : CDC2 x) (h16 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD6 at h2; unfold CD7 at h3; unfold CD8 at h4; unfold CD9 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold ExtR1 at h14; unfold CDC2 at h15; unfold CDF3 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut8 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR2 x) (h14 : CDC1 x) (h15 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR2 at h13; unfold CDC1 at h14; unfold CDF1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ2_cut9 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR2 x) (h14 : CDC1 x) (h15 : CDF2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR2 at h13; unfold CDC1 at h14; unfold CDF2 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ2_cut10 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : ExtR2 x) (h15 : CDC1 x) (h16 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold ExtR2 at h14; unfold CDC1 at h15; unfold CDF3 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut11 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : ExtR2 x) (h15 : CDC2 x) (h16 : CDF1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold ExtR2 at h14; unfold CDC2 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut12 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : ExtR2 x) (h14 : CDC2 x) (h15 : CDF2 x) (h16 : CDP1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold ExtR2 at h13; unfold CDC2 at h14; unfold CDF2 at h15; unfold CDP1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut13 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR2 x) (h13 : CDC2 x) (h14 : CDP2 x) (h15 : CDS1 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR2 at h12; unfold CDC2 at h13; unfold CDP2 at h14; unfold CDS1 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ2_cut14 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : ExtR2 x) (h13 : CDC2 x) (h14 : CDP2 x) (h15 : CDS2 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold ExtR2 at h12; unfold CDC2 at h13; unfold CDP2 at h14; unfold CDS2 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cdQ2_cut15 (x : ℕ→ℚ) (h0 : CD2 x) (h1 : CD4 x) (h2 : CD5 x) (h3 : CD6 x) (h4 : CD7 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : ExtR2 x) (h16 : CDC2 x) (h17 : CDF3 x) : False := by unfold CD2 at h0; unfold CD4 at h1; unfold CD5 at h2; unfold CD6 at h3; unfold CD7 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold ExtR2 at h15; unfold CDC2 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut16 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut17 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut18 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut19 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut20 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut21 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut22 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut23 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Lo x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Lo at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut24 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut25 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut26 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut27 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Lo x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Lo at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut28 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Lo x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Lo at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut29 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut30 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut31 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Lo x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Lo at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut32 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C0 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C0 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut33 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C0 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C0 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut34 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q2C0 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q2C0 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut35 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q2C0 x) (h16 : CDC2 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q2C0 at h15; unfold CDC2 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut36 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C0 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C0 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut37 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q2C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q2C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut38 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q2C0 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q2C0 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut39 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : CDS_Q2C0 x) (h17 : CDC2 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold CDS_Q2C0 at h16; unfold CDC2 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut40 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C1 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C1 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut41 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C1 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C1 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut42 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q2C1 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q2C1 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut43 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q2C1 x) (h16 : CDC2 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q2C1 at h15; unfold CDC2 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut44 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C1 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C1 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut45 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q2C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q2C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut46 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q2C1 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q2C1 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut47 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : CDS_Q2C1 x) (h17 : CDC2 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold CDS_Q2C1 at h16; unfold CDC2 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut48 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C2 x) (h15 : CDC1 x) (h16 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C2 at h14; unfold CDC1 at h15; unfold CDF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut49 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C2 x) (h15 : CDC1 x) (h16 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C2 at h14; unfold CDC1 at h15; unfold CDF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut50 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q2C2 x) (h16 : CDC1 x) (h17 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q2C2 at h15; unfold CDC1 at h16; unfold CDF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut51 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : CDS_Q2C2 x) (h16 : CDC2 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold CDS_Q2C2 at h15; unfold CDC2 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut52 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : CDS_Q2C2 x) (h15 : CDC2 x) (h16 : CDF2 x) (h17 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold CDS_Q2C2 at h14; unfold CDC2 at h15; unfold CDF2 at h16; unfold CDP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut53 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q2C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q2C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut54 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : CDS_Q2C2 x) (h14 : CDC2 x) (h15 : CDP2 x) (h16 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold CDS_Q2C2 at h13; unfold CDC2 at h14; unfold CDP2 at h15; unfold CDS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cdQ2_cut55 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD4 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : CDS_Q2C2 x) (h17 : CDC2 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD4 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold CDS_Q2C2 at h16; unfold CDC2 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut56 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut57 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut58 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut59 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut60 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut61 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut62 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut63 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Hi x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Hi at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut64 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut65 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut66 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut67 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ1Hi x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ1Hi at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut68 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ1Hi x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ1Hi at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut69 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut70 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ1Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ1Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut71 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ1Hi x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ1Hi at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut72 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut73 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut74 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut75 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut76 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut77 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut78 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut79 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Lo x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Lo at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut80 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut81 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut82 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut83 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Lo x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Lo at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut84 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Lo x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Lo at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut85 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut86 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Lo x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Lo at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut87 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Lo x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Lo at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut88 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut89 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R0 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R0 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut90 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R0 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R0 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut91 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R0 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut92 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R0 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R0 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut93 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut94 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R0 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R0 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut95 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Hi x) (h17 : CDS_R0 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Hi at h16; unfold CDS_R0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut96 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut97 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R1 x) (h16 : CDC1 x) (h17 : CDF2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R1 at h15; unfold CDC1 at h16; unfold CDF2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut98 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R1 x) (h17 : CDC1 x) (h18 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R1 at h16; unfold CDC1 at h17; unfold CDF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut99 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP702 x) (h15 : ExtQ2Hi x) (h16 : CDS_R1 x) (h17 : CDC2 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP702 at h14; unfold ExtQ2Hi at h15; unfold CDS_R1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut100 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP702 x) (h14 : ExtQ2Hi x) (h15 : CDS_R1 x) (h16 : CDC2 x) (h17 : CDF2 x) (h18 : CDP1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP702 at h13; unfold ExtQ2Hi at h14; unfold CDS_R1 at h15; unfold CDC2 at h16; unfold CDF2 at h17; unfold CDP1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut101 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS1 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut102 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD11 x) (h7 : CD12 x) (h8 : CD13 x) (h9 : CD16 x) (h10 : CD17 x) (h11 : CD18 x) (h12 : CDP702 x) (h13 : ExtQ2Hi x) (h14 : CDS_R1 x) (h15 : CDC2 x) (h16 : CDP2 x) (h17 : CDS2 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD11 at h6; unfold CD12 at h7; unfold CD13 at h8; unfold CD16 at h9; unfold CD17 at h10; unfold CD18 at h11; unfold CDP702 at h12; unfold ExtQ2Hi at h13; unfold CDS_R1 at h14; unfold CDC2 at h15; unfold CDP2 at h16; unfold CDS2 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cdQ2_cut103 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD2 x) (h2 : CD4 x) (h3 : CD5 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD12 x) (h10 : CD13 x) (h11 : CD14 x) (h12 : CD15 x) (h13 : CD17 x) (h14 : CD18 x) (h15 : CDP702 x) (h16 : ExtQ2Hi x) (h17 : CDS_R1 x) (h18 : CDC2 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD2 at h1; unfold CD4 at h2; unfold CD5 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD12 at h9; unfold CD13 at h10; unfold CD14 at h11; unfold CD15 at h12; unfold CD17 at h13; unfold CD18 at h14; unfold CDP702 at h15; unfold ExtQ2Hi at h16; unfold CDS_R1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]

theorem exclude_cross_direct_q2_6416 (x : ℕ→ℚ) (z : CrossDirectRows6416 x)
    (fp : H16ExtPF x) (sh : CDS_FailQ2 x)
    (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp|fp|fp|fp|fp|fp <;> rcases sh with sh|sh|sh|sh|sh <;> rcases hc with hc|hc <;> rcases hf with hf|hf|hf <;> rcases hp with hp|hp <;> rcases hs with hs|hs
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut0 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut1 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut2 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut3 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut4 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut5 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut6 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut7 x z.cd2 z.cd4 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut8 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut9 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut10 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut11 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut12 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf hp
  · exact cdQ2_cut13 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut14 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 fp hc hp hs
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut15 x z.cd2 z.cd4 z.cd5 z.cd6 z.cd7 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 fp hc hf
  · exact cdQ2_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut16 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut17 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut20 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut22 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut23 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut24 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut25 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut26 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut27 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut28 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut29 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut30 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut31 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut56 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut57 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut58 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut59 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut60 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut60 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut61 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut62 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut63 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut64 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut65 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut66 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut67 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut68 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut68 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut69 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut70 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut71 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut72 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut73 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut74 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut75 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut76 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut76 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut77 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut78 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut79 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut80 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut81 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut82 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut83 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut84 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut84 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut85 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut86 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut87 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut88 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut89 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut90 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut91 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut92 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut92 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut93 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut94 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut95 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut96 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut97 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut98 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut99 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut100 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut100 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf hp
  · exact cdQ2_cut101 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut102 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 fp sh hc hp hs
  · exact cdQ2_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut103 x z.cd0 z.cd2 z.cd4 z.cd5 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 fp sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut32 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut33 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut34 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut35 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut36 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut37 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut38 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut39 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut40 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut41 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut42 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut43 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut44 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut45 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut46 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut47 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut48 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut49 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut50 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut51 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut52 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf hp
  · exact cdQ2_cut53 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut54 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp702 sh hc hp hs
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf
  · exact cdQ2_cut55 x z.cd0 z.cd1 z.cd2 z.cd4 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd12 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp702 sh hc hf

/-- Direct bridge: `CrossDirectRows6416` + `H16Extended` failure implies `B6416CrossDirectShear.AffinePassH40`! -/
theorem affine_pass_H40_of_cross_direct_6416 (q : ℕ) (hq : q = 1 ∨ q = 2)
    (x : ℕ→ℚ) (z : CrossDirectRows6416 x) (t n₀ n₁ n₃ E tau : ℤ)
    (e1 : x 1 = t) (e4 : x 4 = n₀) (e5 : x 5 = n₁) (e6 : x 6 = n₃) (e7 : x 7 = E) (e23 : x 23 = tau)
    (fp : H16ExtPF x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) :
    B6416CrossDirectShear.AffinePassH40 q t n₀ n₁ n₃ E tau := by
  by_contra hno
  unfold B6416CrossDirectShear.AffinePassH40 at hno
  push_neg at hno
  rcases hq with rfl | rfl
  · apply exclude_cross_direct_q1_6416 x z fp ?_ hc hf hp hs
    by_contra hok; unfold CDS_FailQ1 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold CDS_R0 at r0; unfold CDS_R1 at r1; unfold CDS_Q1C0 at c0; unfold CDS_Q1C1 at c1; unfold CDS_Q1C2 at c2
    rw [e1, e4, e5, e7, e23] at r1
    rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    rw [e4, e5, e7, e23] at r0
    have hr0 : 1048575 * (8582 + 700) + 700 * tau ≤ B6416CrossDirectShear.affineWeight n₀ n₁ E := by
      unfold B6416CrossDirectShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8582 + 700 - 5) + 699 * tau ≤ B6416CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
      unfold B6416CrossDirectShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6416CrossDirectShear.encodedCorner 1 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416CrossDirectShear.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6416CrossDirectShear.encodedCorner 1 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416CrossDirectShear.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6416CrossDirectShear.encodedCorner 1 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416CrossDirectShear.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1
    omega
  · apply exclude_cross_direct_q2_6416 x z fp ?_ hc hf hp hs
    by_contra hok; unfold CDS_FailQ2 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold CDS_R0 at r0; unfold CDS_R1 at r1; unfold CDS_Q2C0 at c0; unfold CDS_Q2C1 at c1; unfold CDS_Q2C2 at c2
    rw [e1, e4, e5, e7, e23] at r1
    rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    rw [e4, e5, e7, e23] at r0
    have hr0 : 1048575 * (8582 + 700) + 700 * tau ≤ B6416CrossDirectShear.affineWeight n₀ n₁ E := by
      unfold B6416CrossDirectShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8582 + 700 - 5) + 699 * tau ≤ B6416CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
      unfold B6416CrossDirectShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6416CrossDirectShear.encodedCorner 2 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416CrossDirectShear.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6416CrossDirectShear.encodedCorner 2 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416CrossDirectShear.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6416CrossDirectShear.encodedCorner 2 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416CrossDirectShear.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1
    omega

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416CrossDirectCuts
