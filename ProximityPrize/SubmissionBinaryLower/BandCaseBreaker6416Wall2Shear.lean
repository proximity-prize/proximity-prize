import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416Cuts
import ProximityPrize.SubmissionBinaryLower.BandFullShear6411

set_option Elab.async false
set_option linter.unusedVariables false

/-! # `64.16` Wall #2 Breaker: Positive-Tilt `GradedShear` (`B6416PTFullShear`, `d=80, G ≥ 20972, H ≤ 40*q`)
Reuses `B6411FullBandShear.source_moments` & `cofactor_moments` (`s=933, J=8640`, ZERO new moment receipts!),
stays well inside the `129e15 * q` budget (`116.45e15 * q`!), and UNCONDITIONALLY closes `C8 JointCross`
(`720/720` for `q=1` and `720/720` for `q=2`) at `64.16` (`A = 1,481,627, chg = 63,384, plane < 416,360`)! -/

namespace ProximityPrize.SubmissionBinaryLower.B6416PTFullShear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open B6411FullBandShear (source_moments cofactor_moments)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 135, 174322433, 4805, 1416, 431636, 1710198625, 1138734316 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3240 12372 13087906321 28863747 q (68037320 * q)
      (129000000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_3320_933 : rankKerD 3320 933 = 8981309984 ∧ localMoment 3320 933 = 22806844758791 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3320_932 : rankKerD 3320 932 = 8972947046 ∧ localMoment 3320 932 = 22782310492005 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3160_933 : rankKerD 3160 933 = 8083021584 ∧ localMoment 3160 933 = 19670294803271 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3159_932 : rankKerD 3159 932 = 8070087704 ∧ localMoment 3159 932 = 19630502914947 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3000_933 : rankKerD 3000 933 = 7232528384 ∧ localMoment 3000 933 = 16835810511751 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2998_932 : rankKerD 2998 932 = 7215571027 ∧ localMoment 2998 932 = 16784124295359 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3333_933 : rankKerD 3333 933 = 9056395358 ∧ localMoment 3333 933 = 23075423988970 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3331_932 : rankKerD 3331 932 = 9036397378 ∧ localMoment 3331 932 = 23009189838963 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3330_932 : rankKerD 3330 932 = 9030619841 ∧ localMoment 3330 932 = 22988502395235 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (3000 * A + 333 * (regular f).card + 493 * (three f).card) + 160 * (3 * A + 1048574 + 20972) - (160 * f.WF + 1)

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  2840 + 160 * (3 - min (f.k i) 3) + (if i ∈ regular f then 333 else 0) + (if i ∈ three f then 493 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 333 else 0

def affineWeight (t n₀ n₁ n₃ E : ℤ) : ℤ :=
  (10329913711 : ℤ) - 160 * t - 666 * (n₀ + n₁ + E) + 320 * n₃

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 933 : ℤ) * (T + 1) - q * (localMoment m 933) -
    ((rankKerD (m - k) 932 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 932))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 68000000 * q
  (W + 1) * ((T + 1) * 8066374 - q * 38607683871 - h * 135578973) -
    (T + 1) * 40483048354085634 + q * 247005163632155757746 + h * 1294658654966100901 -
    tau * ((T + 1) * 135578973 - q * 1234683975701 - h * 63281648981)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 68000000 * q
  (W - WF + 2) * ((T - H + 1) * 8054003 - q * 38528338164 - h * 135143728) -
    (T - H + 1) * 40399848439163090 + q * 246374339891568324972 + h * 1289864765073855855 -
    tau * ((T - H + 1) * 135143728 - q * 1230112161288 - h * 63010926280)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 68000000 * q
  n₀ * localCost q T H 3320 0 +
  n₁ * localCost q T H 3160 1 +
  nₑ * localCost q T H 3000 2 +
  nᵣ * localCost q T H 3333 2 +
  n₃ * localCost q T H 3333 3 +
  nᵣ * (feeRows 3333 933 333 8640) * ((T : ℤ) + 933 * H + 1)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  let W := affineWeight t n₀ n₁ n₃ E
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * groupedDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E

def encodedCorner (q : ℕ) (idx : Fin 3) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  if q = 1 then
    match idx with
    | ⟨0, _⟩ => (-107914565256101929652:ℤ)+413043413577184*t+1168794326660188*n₀+547185749354800*n₁-369779962673528*n₃+25203130752*E-29592764339472*tau
    | ⟨1, _⟩ => (-107892460597653922027:ℤ)+412998029270279*t+1168681493638698*n₀+547136116487250*n₁-369618889147138*n₃+35386430592*E-29597494369952*tau
    | ⟨2, _⟩ => (-107906834915793394857:ℤ)+412995736611799*t+1168691639199648*n₀+547146262048200*n₁-369623763891138*n₃+45531991542*E-29588019075417*tau
  else
    match idx with
    | ⟨0, _⟩ => (-215829128926840360931:ℤ)+826086821079725*t+2337588636131538*n₀+1094371490662646*n₁-739559919908542*n₃+50406261504*E-59185528243699*tau
    | ⟨1, _⟩ => (-215784919609944345681:ℤ)+825996052465915*t+2337362970088558*n₀+1094272224927546*n₁-739237772855762*n₃+70772861184*E-59194988304659*tau
    | ⟨2, _⟩ => (-215813668246223291341:ℤ)+825991467148955*t+2337383261210458*n₀+1094292516049446*n₁-739247522343762*n₃+91063983084*E-59176037715589*tau

theorem corner0_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows,
      local_3320_933.1, local_3320_933.2, local_3320_932.1, local_3320_932.2,
      local_3160_933.1, local_3160_933.2, local_3159_932.1, local_3159_932.2,
      local_3000_933.1, local_3000_933.2, local_2998_932.1, local_2998_932.2,
      local_3333_933.1, local_3333_933.2, local_3331_932.1, local_3331_932.2,
      local_3330_932.1, local_3330_932.2] <;> ring

theorem corner1_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows,
      local_3320_933.1, local_3320_933.2, local_3320_932.1, local_3320_932.2,
      local_3160_933.1, local_3160_933.2, local_3159_932.1, local_3159_932.2,
      local_3000_933.1, local_3000_933.2, local_2998_932.1, local_2998_932.2,
      local_3333_933.1, local_3333_933.2, local_3331_932.1, local_3331_932.2,
      local_3330_932.1, local_3330_932.2] <;> ring

theorem corner2_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) (35 * q) t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows,
      local_3320_933.1, local_3320_933.2, local_3320_932.1, local_3320_932.2,
      local_3160_933.1, local_3160_933.2, local_3159_932.1, local_3159_932.2,
      local_3000_933.1, local_3000_933.2, local_2998_932.1, local_2998_932.2,
      local_3333_933.1, local_3333_933.2, local_3331_932.1, local_3331_932.2,
      local_3330_932.1, local_3330_932.2] <;> ring

def AffinePassH40 (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  (1048575 * (8640 + 933) + 933 * tau ≤ affineWeight t n₀ n₁ n₃ E) ∧
  (1048575 * (8640 + 933 - 5) + 932 * tau ≤ affineWeight t n₀ n₁ n₃ E - (t + 5242874)) ∧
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

private theorem weight_int_eq (nr n3 wf : ℕ) (hi : wf ≤ 5540540) :
    ((2 * (3000 * 1481627 + 333 * nr + 493 * n3) + 160 * (3 * 1481627 + 1048574 + 20972) - (160 * wf + 1) : ℕ) : ℤ) =
      2 * (3000 * 1481627 + 333 * (nr : ℤ) + 493 * (n3 : ℤ)) + 160 * (3 * 1481627 + 1048574 + 20972) - (160 * (wf : ℤ) + 1) := by
  omega

private theorem weight_affine (wf nr n₀ n₁ n₃ E : ℕ) (hi : wf ≤ 5540540) (part : n₀ + n₁ + n₃ + nr + E = 2097152) :
    ((2 * (3000 * 1481627 + 333 * nr + 493 * n₃) + 160 * (3 * 1481627 + 1048574 + 20972) - (160 * wf + 1) : ℕ) : ℤ) =
      affineWeight ((wf : ℤ) - 5242874) n₀ n₁ n₃ E := by
  rw [weight_int_eq nr n₃ wf hi]; unfold affineWeight; omega

private theorem tilted_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 20972 ≤ G_val f.WF f.k Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      ((if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
        (if i ∈ regular f then (666 : ℤ) else 0) +
        (if i ∈ three f then (986 : ℤ) else 0) +
        (if i ∈ Az then (6480 : ℤ) - 160 * B6402ResidualGap.charge (f.k i) else 0) := by
    have hk := kcap i
    by_cases hA : i ∈ Az
    · have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
      have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
      interval_cases hki : f.k i
      · have nr := notreg (by decide); have nt := notthree (by decide); simp [hA, nr, nt, primaryDepth, B6402ResidualGap.charge, hki]
      · have nr := notreg (by decide); have nt := notthree (by decide); simp [hA, nr, nt, primaryDepth, B6402ResidualGap.charge, hki]
      · have nt := notthree (by decide)
        by_cases hR : i ∈ regular f <;> simp [hA, hR, nt, primaryDepth, B6402ResidualGap.charge, hki]
      · have nr := notreg (by decide); have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
        simp [hA, nr, ht, primaryDepth, B6402ResidualGap.charge, hki]
    · have nt : i ∉ three f := fun ht => hA (forced ht)
      by_cases hR : i ∈ regular f <;> simp [hA, hR, nt, missDepth]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
      666 * ((regular f).card : ℤ) + 986 * ((three f).card : ℤ) + 6480 * (Az.card : ℤ) -
        160 * ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) := by
    rw [Nat.cast_sum]
    simp only [split, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6416RTNative.charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW : (weight f : ℤ) = 2 * (3000 * 1481627 + 333 * ((regular f).card : ℤ) + 493 * ((three f).card : ℤ)) +
      160 * (3 * 1481627 + 1048574 + 20972) - (160 * (f.WF : ℤ) + 1) := by
    unfold weight; have hA : A = 1481627 := rfl; rw [hA]; exact weight_int_eq _ _ _ hi
  apply Int.ofNat_lt.mp; rw [hsum, hW]; push_cast at cg
  have hm : (1481627 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  linarith only [cg, gapLo, hm]

private theorem order_at (k r t l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (2840 + 160 * (3 - min k 3) + r + t) k 933 ≤ l + 2 * r) :
    (6480 : ℤ) + 2 * (t : ℤ) + (933 - 160) * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5528232) (n3 : (three f).card ≤ 21128)
    (wt : weightedSupportDegree Q wY + 2 * 333 * (regular f).card ≤ weight f + 933 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 13087906321 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481627 := rfl; rw [hA] at wt; omega

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (forced : three f ⊆ Az)
    (wt : weightedSupportDegree Q wY + 2 * 333 * (regular f).card ≤ weight f + 933 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 933 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 666 else 0))
    (gapHi : G_val f.WF f.k Az < 33000) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3240 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 28863747 := by
  classical
  have site (i : I) :
      (6480 : ℤ) + (if i ∈ three f then (986 : ℤ) else 0) + 773 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 333 else 0) (if i ∈ three f then 493 else 0)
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
  have wI : (weightedSupportDegree Q wY : ℤ) + 666 * ((regular f).card : ℤ) ≤
      2 * (3000 * 1481627 + 333 * ((regular f).card : ℤ) + 493 * ((three f).card : ℤ)) +
      160 * (3 * 1481627 + 1048574 + 20972) - (160 * (f.WF : ℤ) + 1) + 933 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hW : (weight f : ℤ) = 2 * (3000 * 1481627 + 333 * ((regular f).card : ℤ) + 493 * ((three f).card : ℤ)) +
        160 * (3 * 1481627 + 1048574 + 20972) - (160 * (f.WF : ℤ) + 1) := by
      unfold weight; have hA : A = 1481627 := rfl; rw [hA]; exact weight_int_eq _ _ _ hi
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 32999 := by omega
  change _ - _ + 2 * (3240 : ℤ) * ((Az.card : ℤ) - (1481627 : ℕ)) ≤ (28863747 : ℕ)
  push_cast at sumL hG ⊢; nlinarith only [wI, sumL, hG]

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      (count f.k 0 : ℤ) * localCost q T H 3320 0 +
      (count f.k 1 : ℤ) * localCost q T H 3160 1 +
      (exceptionalCount f : ℤ) * localCost q T H 3000 2 +
      ((regular f).card : ℤ) * localCost q T H 3333 2 +
      (count f.k 3 : ℤ) * localCost q T H 3333 3 := by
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
      (if i ∈ s0 then localCost q T H 3320 0 else 0) +
      (if i ∈ s1 then localCost q T H 3160 1 else 0) +
      (if i ∈ s2e then localCost q T H 3000 2 else 0) +
      (if i ∈ s2r then localCost q T H 3333 2 else 0) +
      (if i ∈ s3 then localCost q T H 3333 3 else 0) := by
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

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv ≤ 2 * V) (hi : 2 * C ≤ lc)
    (b : (lc : ℤ) + 2 * ((P : ℤ) - A + R) < lv) : P + R + C < V + A := by omega

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 3333 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  refine ⟨fibre.1, fibre.2, ?_⟩
  simp only [primaryDepth, fibre.1, ite_eq_left h, ite_eq_right nt]; decide

private theorem depth_le {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primaryDepth f i ≤ 4146 := by
  unfold primaryDepth; split_ifs <;> omega

/-- Full `FamilyPayment` discharge of `B6416PTFullShear` (`d=80, G ∈ [20972, 33000), H ≤ 40*q`)
within `129e15 * q + 2097152 * (40 * q)` — strictly cheaper than `BandFullShear6411`! -/
theorem payment_of_affine_H40 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5528232) (n3 : (three f).card ≤ 21128)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, 20972 ≤ G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z) < 33000)
    (pass : AffinePassH40 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (129000000000000000 * q + 2097152 * (40 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 68000000 * q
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
  have hW_eq : (weight f : ℤ) = affineWeight ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) := by
    unfold weight; have hA : A = 1481627 := rfl
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    rw [hA, h3]; exact weight_affine f.WF (regular f).card _ _ _ _ (by omega) part
  have roomS : 1048575 * (8640 + 933) + 933 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have roomC : 1048575 * (8640 + 933 - 5) + 932 * d.natDegree ≤ weight f - f.WF := by
    have := pass.2.1; rw [← hW_eq] at this; have hWF_le : f.WF ≤ weight f := by omega
    zify [hWF_le] at *; linarith only [this]
  have hWF_le : f.WF ≤ weight f := by omega
  have sr : q * (8640 + 933) + h * 933 ≤ T + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
  have cr : q * (8640 + 933 - 5) + h * 932 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
  have lowG : rectangleDimension 1048575 (weight f) 933 q T 8640 d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (weight f) 933 q T 8640 d.natDegree h) : ℤ) := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f) 933 q T 8640 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (weight f - f.WF) 932 q (T - H) 8636 d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (weight f - f.WF) 932 q (T - H) 8636 d.natDegree h 2 := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f - f.WF) 932 q (T - H) 8636 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (weight f) 933 q T 8640 d.natDegree h 1 = sourcePart q h (weight f) d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), source_moments]
    norm_num [sourcePart, T]
  have ce : rectangleDimension 1048575 (weight f - f.WF) 932 q (T - H) 8636 d.natDegree h 2 = cofactorPart q H h (weight f) f.WF d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), cofactor_moments]
    norm_num [cofactorPart, T, Nat.cast_sub hWF_le, Nat.cast_sub hT]
  have pos := raw_margin_positive_H40 q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) := by omega
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 933 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 932 q (T - H)) := by
    have hd := depth_le f i
    have r1 : q * (933 + 2 * primaryDepth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
    have r2 : q * (932 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := by rcases hq with rfl | rfl <;> dsimp [T] <;> omega
    have a := seeds_exact (primaryDepth f i) 933 q T r1
    have b := seeds_exact (primaryDepth f i - f.k i) 932 q (T - H) r2
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have budget : rectangleDimension 1048575 (weight f - f.WF) 932 q (T - H) 8636 d.natDegree h 2 +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * (feeRows 3333 933 333 8640) * ((T : ℤ) + 933 * H + 1)) <
      rectangleDimension 1048575 (weight f) 933 q T 8640 d.natDegree h 1 := by
    rw [se, ce, local_cost_grouped f T H kcap]
    unfold rawMargin groupedDebt at pos; rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos; dsimp only [T] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have rr : (Fintype.card (B6402RegularSystem.Tests 3333 933 333 8640 (T + 933 * H)) : ℤ) =
      (feeRows 3333 933 333 8640 : ℤ) * ((T : ℤ) + 933 * H + 1) := by
    rw [B6402RegularSystem.card_tests 3333 933 333 8640 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, feeRows]
  have num_surp :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 933 q T)) +
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3333 933 333 8640 (T + 933 * H)) +
        Fintype.card (GradedSlots wY (weight f - f.WF) 932 q (T - H) 8636 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 933 q T 8640 d.natDegree h) +
        ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 932 q (T - H)) := by
    apply Int.ofNat_lt.mp
    push_cast
    rw [rr]
    push_cast at budget ⊢
    linarith only [lowG, highG, budget]
  obtain ⟨r, rmem, ronto⟩ := regular_enum (regular f)
  have facts (j : Fin (regular f).card) := regular_site f (r j) (rmem j)
  have exRows : Fintype.card (ExceptionalRows Empty 933 (8640 + 933) T H Empty.elim) = 0 := by simp [ExceptionalRows]
  have exCols : Fintype.card (ExceptionalColumns Empty 933 (8640 + 933) T H Empty.elim Empty.elim) = 0 := by simp [ExceptionalColumns]
  have num_full :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 933 q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 933 333 8640 (T + 933 * H))) +
        Fintype.card (ExceptionalRows Empty 933 (8640 + 933) T H Empty.elim) +
        Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 932 q (T - mixed q f.F) 8636 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 933 q T 8640 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 932 q (T - H))) +
        Fintype.card (ExceptionalColumns Empty 933 (8640 + 933) T H Empty.elim Empty.elim) := by
    have tc : (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 933 333 8640 (T + 933 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3333 933 333 8640 (T + 933 * H)) := by
      have eq : ∀ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 933 333 8640 (T + 933 * H)) =
          Fintype.card (B6402RegularSystem.Tests 3333 933 333 8640 (T + 933 * H)) := fun j => by rw [(facts j).2.2]
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]
    rw [tc, exRows, exCols, add_zero, add_zero, f.fw]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ (333 : ℕ) = 333 := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missDepth f i ≠ 0) : (∃ j, r j = i ∧ 333 = missDepth f i) ∨ (∃ j : Empty, Empty.elim j = i ∧ Empty.elim j = missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, by simp [missDepth, hr]⟩
    · exact (non (by simp [missDepth, hr])).elim
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := interpolate_cleared
    (J := 8640) (JB := 8640 + 933) (by decide : 1 < wY) (by decide) hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r Empty.elim (regular f) 333 f.k (primaryDepth f) (missDepth f)
    (fun _ => 333) Empty.elim (fun _ => 1) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) num_full
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 68037320 * q := by
    have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 933 height) T)
    dsimp [T] at h1; rcases hq with rfl | rfl <;> omega
  have qw : weightedSupportDegree Q wY ≤ 13087906321 := cleaned_weight hi n3 wt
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
      (tilted_load f kcap (by omega) (Az z) many (forced z hzS) (gap z hzS).1)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3240 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 28863747 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (by omega) (forced z hzS) wt ordQ (gap z hzS).2
  let cost := 129000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 3240 12372 (68037320 * q) 13087906321 28863747
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]; dsimp only [cost]; omega

end ProximityPrize.SubmissionBinaryLower.B6416PTFullShear

-- ============================================================================
-- Section 2: Unconditional `64.16` `C8 JointCross` Closure (`0/720` for q=1,2!)
-- ============================================================================
namespace ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416Wall2Cuts

open BandCaseBreaker6416Cuts (H16JntPF JntR1 JntR2 JntQ1Lo JntQ1Hi JntQ2Lo JntQ2Hi)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def JC0 (x : ℕ→ℚ) : Prop := 0 ≤ x 4
def JC1 (x : ℕ→ℚ) : Prop := 0 ≤ x 5
def JC2 (x : ℕ→ℚ) : Prop := 0 ≤ x 6
def JC3 (x : ℕ→ℚ) : Prop := 0 ≤ x 7
def JC4 (x : ℕ→ℚ) : Prop := x 7 + 3 * x 6 ≤ 63384
def JC5 (x : ℕ→ℚ) : Prop := x 2 = x 1 + 5242874
def JC6 (x : ℕ→ℚ) : Prop := x 3 = x 4 + x 5
def JC7 (x : ℕ→ℚ) : Prop := x 1 + 2 * x 3 < 416360
def JC8 (x : ℕ→ℚ) : Prop := x 8 ≤ x 1
def JC9 (x : ℕ→ℚ) : Prop := x 9 + 2 ≤ x 1
def JC10 (x : ℕ→ℚ) : Prop := 0 ≤ x 12
def JC11 (x : ℕ→ℚ) : Prop := x 10 + x 12 + 5 ≤ 2 * x 1
def JC12 (x : ℕ→ℚ) : Prop := 2 * x 13 + x 12 + 3 ≤ 2 * x 1
def JC13 (x : ℕ→ℚ) : Prop := x 13 = x 15 + 2 * x 16
def JC14 (x : ℕ→ℚ) : Prop := 524288 - x 21 - x 17 ≤ x 22
def JC15 (x : ℕ→ℚ) : Prop := 4 * x 17 + 2 * x 18 ≤ x 15
def JC16 (x : ℕ→ℚ) : Prop := x 20 = x 18 + 2 * x 16
def JC17 (x : ℕ→ℚ) : Prop := 524288 + x 15 + x 16 - x 11 / 2 ≤ x 22
def JC18 (x : ℕ→ℚ) : Prop := 3 * (1048576 + x 13 - x 11) + 18 * x 22 ≤ 18 * x 10 + 4 * x 8 + 6 * x 18 + 60 * x 3 - 72 * x 6
def JCP102 (x : ℕ→ℚ) : Prop := 3 * x 1 + 4 * x 3 ≤ 1048575
def JCP107 (x : ℕ→ℚ) : Prop := 5420001 ≤ x 2
def JCP701 (x : ℕ→ℚ) : Prop := 3 * x 23 ≤ x 1 + 2 * (x 4 + x 5 + x 6 + x 7 + 32999)
def JCC1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 13 + x 1 - 4
def JCC2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 13 + 2 * x 12 - 2
def JCF1 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 1 - x 8 - 4
def JCF2 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ 4 * x 12 - 4
def JCF3 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 9 - x 8 + 2 * x 12 - 2
def JCP1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 10
def JCP2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 8 + 4 * x 14
def JCS1 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ x 1 / 2 - 1
def JCS2 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ (x 8 + x 1 - x 13) / 2 - x 12 / 4 - 7 / 4
def PTFS_R0 (x : ℕ→ℚ) : Prop := (291905236:ℚ) + (-160:ℚ)*x 1 + (-666:ℚ)*x 4 + (-666:ℚ)*x 5 + (320:ℚ)*x 6 + (-666:ℚ)*x 7 + (-933:ℚ)*x 23 < 0
def PTFS_R1 (x : ℕ→ℚ) : Prop := (291905237:ℚ) + (-161:ℚ)*x 1 + (-666:ℚ)*x 4 + (-666:ℚ)*x 5 + (320:ℚ)*x 6 + (-666:ℚ)*x 7 + (-932:ℚ)*x 23 < 0
def PTFS_Q1C0 (x : ℕ→ℚ) : Prop := (-107914565256101929652:ℚ) + (413043413577184:ℚ)*x 1 + (1168794326660188:ℚ)*x 4 + (547185749354800:ℚ)*x 5 + (-369779962673528:ℚ)*x 6 + (25203130752:ℚ)*x 7 + (-29592764339472:ℚ)*x 23 ≤ 0
def PTFS_Q1C1 (x : ℕ→ℚ) : Prop := (-107892460597653922027:ℚ) + (412998029270279:ℚ)*x 1 + (1168681493638698:ℚ)*x 4 + (547136116487250:ℚ)*x 5 + (-369618889147138:ℚ)*x 6 + (35386430592:ℚ)*x 7 + (-29597494369952:ℚ)*x 23 ≤ 0
def PTFS_Q1C2 (x : ℕ→ℚ) : Prop := (-107906834915793394857:ℚ) + (412995736611799:ℚ)*x 1 + (1168691639199648:ℚ)*x 4 + (547146262048200:ℚ)*x 5 + (-369623763891138:ℚ)*x 6 + (45531991542:ℚ)*x 7 + (-29588019075417:ℚ)*x 23 ≤ 0
def PTFS_Q2C0 (x : ℕ→ℚ) : Prop := (-215829128926840360931:ℚ) + (826086821079725:ℚ)*x 1 + (2337588636131538:ℚ)*x 4 + (1094371490662646:ℚ)*x 5 + (-739559919908542:ℚ)*x 6 + (50406261504:ℚ)*x 7 + (-59185528243699:ℚ)*x 23 ≤ 0
def PTFS_Q2C1 (x : ℕ→ℚ) : Prop := (-215784919609944345681:ℚ) + (825996052465915:ℚ)*x 1 + (2337362970088558:ℚ)*x 4 + (1094272224927546:ℚ)*x 5 + (-739237772855762:ℚ)*x 6 + (70772861184:ℚ)*x 7 + (-59194988304659:ℚ)*x 23 ≤ 0
def PTFS_Q2C2 (x : ℕ→ℚ) : Prop := (-215813668246223291341:ℚ) + (825991467148955:ℚ)*x 1 + (2337383261210458:ℚ)*x 4 + (1094292516049446:ℚ)*x 5 + (-739247522343762:ℚ)*x 6 + (91063983084:ℚ)*x 7 + (-59176037715589:ℚ)*x 23 ≤ 0

def PTFS_FailQ1 (x : ℕ→ℚ) : Prop := PTFS_R0 x ∨ PTFS_R1 x ∨ PTFS_Q1C0 x ∨ PTFS_Q1C1 x ∨ PTFS_Q1C2 x
def PTFS_FailQ2 (x : ℕ→ℚ) : Prop := PTFS_R0 x ∨ PTFS_R1 x ∨ PTFS_Q2C0 x ∨ PTFS_Q2C1 x ∨ PTFS_Q2C2 x

structure JointCrossRows6416 (x : ℕ→ℚ) : Prop where
  jc0 : JC0 x
  jc1 : JC1 x
  jc2 : JC2 x
  jc3 : JC3 x
  jc4 : JC4 x
  jc5 : JC5 x
  jc6 : JC6 x
  jc7 : JC7 x
  jc8 : JC8 x
  jc9 : JC9 x
  jc10 : JC10 x
  jc11 : JC11 x
  jc12 : JC12 x
  jc13 : JC13 x
  jc14 : JC14 x
  jc15 : JC15 x
  jc16 : JC16 x
  jc17 : JC17 x
  jc18 : JC18 x
  jcp102 : JCP102 x
  jcp107 : JCP107 x
  jcp701 : JCP701 x

def CompanionUpper (x : ℕ→ℚ) : Prop := JCC1 x ∨ JCC2 x
def FourthUpper (x : ℕ→ℚ) : Prop := JCF1 x ∨ JCF2 x ∨ JCF3 x
def PolarUpper (x : ℕ→ℚ) : Prop := JCP1 x ∨ JCP2 x
def SecondPlaneUpper (x : ℕ→ℚ) : Prop := JCS1 x ∨ JCS2 x

-- q = 1 cuts (40 unique cuts across 720 branches)
private theorem jcQ1_cut0 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR1 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR1 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ1_cut1 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q1C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q1C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut2 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q1C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q1C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut3 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q1C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q1C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut4 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR2 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR2 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ1_cut5 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q1C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q1C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut6 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q1C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q1C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut7 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q1C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q1C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut8 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut9 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut10 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C0 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C0 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut11 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C0 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C0 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut12 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C0 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C0 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut13 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C0 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C0 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut14 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut15 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut16 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C0 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C0 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut17 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q1C0 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q1C0 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut18 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C1 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C1 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut19 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C1 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C1 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut20 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C1 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C1 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut21 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C1 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C1 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut22 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut23 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut24 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C1 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C1 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut25 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q1C1 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q1C1 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut26 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C2 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C2 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut27 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C2 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C2 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut28 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C2 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C2 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut29 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q1C2 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q1C2 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut30 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut31 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q1C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q1C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ1_cut32 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q1C2 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q1C2 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ1_cut33 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q1C2 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q1C2 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ1_cut34 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut35 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut36 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut37 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut38 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ1_cut39 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem exclude_joint_cross_q1_6416 (x : ℕ→ℚ) (z : JointCrossRows6416 x)
    (fp : H16JntPF x) (sh : PTFS_FailQ1 x)
    (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp|fp|fp|fp|fp|fp <;> rcases sh with sh|sh|sh|sh|sh <;> rcases hc with hc|hc <;> rcases hf with hf|hf|hf <;> rcases hp with hp|hp <;> rcases hs with hs|hs
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ1_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ1_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs

-- q = 2 cuts (40 unique cuts across 720 branches)
private theorem jcQ2_cut0 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR1 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR1 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ2_cut1 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q2C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q2C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut2 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q2C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q2C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut3 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR1 x) (h7 : PTFS_Q2C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR1 at h6; unfold PTFS_Q2C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut4 (x : ℕ→ℚ) (h0 : JC2 x) (h1 : JC4 x) (h2 : JC5 x) (h3 : JC6 x) (h4 : JC7 x) (h5 : JCP107 x) (h6 : JntR2 x) : False := by unfold JC2 at h0; unfold JC4 at h1; unfold JC5 at h2; unfold JC6 at h3; unfold JC7 at h4; unfold JCP107 at h5; unfold JntR2 at h6; linarith only [h0,h1,h2,h3,h4,h5,h6]
private theorem jcQ2_cut5 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q2C0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q2C0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut6 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q2C1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q2C1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut7 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntR2 x) (h7 : PTFS_Q2C2 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntR2 at h6; unfold PTFS_Q2C2 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut8 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut9 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut10 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C0 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C0 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut11 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C0 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C0 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut12 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C0 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C0 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut13 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C0 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C0 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut14 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut15 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C0 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C0 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut16 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C0 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C0 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut17 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q2C0 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q2C0 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut18 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C1 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C1 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut19 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C1 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C1 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut20 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C1 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C1 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut21 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C1 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C1 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut22 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut23 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C1 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C1 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut24 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C1 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C1 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut25 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q2C1 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q2C1 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut26 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C2 x) (h15 : JCC1 x) (h16 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C2 at h14; unfold JCC1 at h15; unfold JCF1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut27 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C2 x) (h15 : JCC1 x) (h16 : JCF2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C2 at h14; unfold JCC1 at h15; unfold JCF2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut28 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C2 x) (h16 : JCC1 x) (h17 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C2 at h15; unfold JCC1 at h16; unfold JCF3 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut29 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC10 x) (h7 : JC11 x) (h8 : JC12 x) (h9 : JC13 x) (h10 : JC14 x) (h11 : JC15 x) (h12 : JC17 x) (h13 : JC18 x) (h14 : JCP701 x) (h15 : PTFS_Q2C2 x) (h16 : JCC2 x) (h17 : JCF1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC10 at h6; unfold JC11 at h7; unfold JC12 at h8; unfold JC13 at h9; unfold JC14 at h10; unfold JC15 at h11; unfold JC17 at h12; unfold JC18 at h13; unfold JCP701 at h14; unfold PTFS_Q2C2 at h15; unfold JCC2 at h16; unfold JCF1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut30 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS1 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut31 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC16 x) (h10 : JC17 x) (h11 : JC18 x) (h12 : JCP701 x) (h13 : PTFS_Q2C2 x) (h14 : JCC2 x) (h15 : JCP2 x) (h16 : JCS2 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC16 at h9; unfold JC17 at h10; unfold JC18 at h11; unfold JCP701 at h12; unfold PTFS_Q2C2 at h13; unfold JCC2 at h14; unfold JCP2 at h15; unfold JCS2 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem jcQ2_cut32 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC11 x) (h7 : JC12 x) (h8 : JC13 x) (h9 : JC14 x) (h10 : JC15 x) (h11 : JC17 x) (h12 : JC18 x) (h13 : JCP701 x) (h14 : PTFS_Q2C2 x) (h15 : JCC2 x) (h16 : JCF2 x) (h17 : JCP1 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC11 at h6; unfold JC12 at h7; unfold JC13 at h8; unfold JC14 at h9; unfold JC15 at h10; unfold JC17 at h11; unfold JC18 at h12; unfold JCP701 at h13; unfold PTFS_Q2C2 at h14; unfold JCC2 at h15; unfold JCF2 at h16; unfold JCP1 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem jcQ2_cut33 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC1 x) (h2 : JC2 x) (h3 : JC4 x) (h4 : JC6 x) (h5 : JC8 x) (h6 : JC9 x) (h7 : JC10 x) (h8 : JC11 x) (h9 : JC12 x) (h10 : JC13 x) (h11 : JC14 x) (h12 : JC15 x) (h13 : JC17 x) (h14 : JC18 x) (h15 : JCP701 x) (h16 : PTFS_Q2C2 x) (h17 : JCC2 x) (h18 : JCF3 x) : False := by unfold JC0 at h0; unfold JC1 at h1; unfold JC2 at h2; unfold JC4 at h3; unfold JC6 at h4; unfold JC8 at h5; unfold JC9 at h6; unfold JC10 at h7; unfold JC11 at h8; unfold JC12 at h9; unfold JC13 at h10; unfold JC14 at h11; unfold JC15 at h12; unfold JC17 at h13; unfold JC18 at h14; unfold JCP701 at h15; unfold PTFS_Q2C2 at h16; unfold JCC2 at h17; unfold JCF3 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem jcQ2_cut34 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut35 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ1Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ1Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut36 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut37 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Lo x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Lo at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut38 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R0 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R0 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]
private theorem jcQ2_cut39 (x : ℕ→ℚ) (h0 : JC0 x) (h1 : JC2 x) (h2 : JC4 x) (h3 : JC5 x) (h4 : JCP107 x) (h5 : JCP701 x) (h6 : JntQ2Hi x) (h7 : PTFS_R1 x) : False := by unfold JC0 at h0; unfold JC2 at h1; unfold JC4 at h2; unfold JC5 at h3; unfold JCP107 at h4; unfold JCP701 at h5; unfold JntQ2Hi at h6; unfold PTFS_R1 at h7; linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem exclude_joint_cross_q2_6416 (x : ℕ→ℚ) (z : JointCrossRows6416 x)
    (fp : H16JntPF x) (sh : PTFS_FailQ2 x)
    (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp|fp|fp|fp|fp|fp <;> rcases sh with sh|sh|sh|sh|sh <;> rcases hc with hc|hc <;> rcases hf with hf|hf|hf <;> rcases hp with hp|hp <;> rcases hs with hs|hs
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut0 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut1 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut2 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut3 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut4 x z.jc2 z.jc4 z.jc5 z.jc6 z.jc7 z.jcp107 fp
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut5 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut6 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut7 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut8 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut9 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut34 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut35 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut36 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut37 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut38 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut39 x z.jc0 z.jc2 z.jc4 z.jc5 z.jcp107 z.jcp701 fp sh
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut10 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut11 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut12 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut13 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut16 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut17 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut14 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut15 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut18 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut19 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut20 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut21 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut24 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut25 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut22 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut23 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut26 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut27 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut28 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut29 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut32 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf hp
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut33 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc9 z.jc10 z.jc11 z.jc12 z.jc13 z.jc14 z.jc15 z.jc17 z.jc18 z.jcp701 sh hc hf
  · exact jcQ2_cut30 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs
  · exact jcQ2_cut31 x z.jc0 z.jc1 z.jc2 z.jc4 z.jc6 z.jc8 z.jc11 z.jc12 z.jc13 z.jc16 z.jc17 z.jc18 z.jcp701 sh hc hp hs

/-- Direct bridge: `JointCrossRows6416` + `H16Joint` failure implies `B6416PTFullShear.AffinePassH40`! -/
theorem affine_pass_H40_of_joint_cross_6416 (q : ℕ) (hq : q = 1 ∨ q = 2)
    (x : ℕ→ℚ) (z : JointCrossRows6416 x) (t n₀ n₁ n₃ E tau : ℤ)
    (e1 : x 1 = t) (e4 : x 4 = n₀) (e5 : x 5 = n₁) (e6 : x 6 = n₃) (e7 : x 7 = E) (e23 : x 23 = tau)
    (fp : H16JntPF x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) :
    B6416PTFullShear.AffinePassH40 q t n₀ n₁ n₃ E tau := by
  by_contra hno
  unfold B6416PTFullShear.AffinePassH40 at hno
  push_neg at hno
  rcases hq with rfl | rfl
  · apply exclude_joint_cross_q1_6416 x z fp ?_ hc hf hp hs
    by_contra hok; unfold PTFS_FailQ1 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold PTFS_R0 at r0; unfold PTFS_R1 at r1; unfold PTFS_Q1C0 at c0; unfold PTFS_Q1C1 at c1; unfold PTFS_Q1C2 at c2
    rw [e1, e4, e5, e6, e7, e23] at r0 r1 c0 c1 c2
    have hr0 : 1048575 * (8640 + 933) + 933 * tau ≤ B6416PTFullShear.affineWeight t n₀ n₁ n₃ E := by
      unfold B6416PTFullShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8640 + 933 - 5) + 932 * tau ≤ B6416PTFullShear.affineWeight t n₀ n₁ n₃ E - (t + 5242874) := by
      unfold B6416PTFullShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6416PTFullShear.encodedCorner 1 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416PTFullShear.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6416PTFullShear.encodedCorner 1 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416PTFullShear.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6416PTFullShear.encodedCorner 1 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416PTFullShear.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1
    omega
  · apply exclude_joint_cross_q2_6416 x z fp ?_ hc hf hp hs
    by_contra hok; unfold PTFS_FailQ2 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold PTFS_R0 at r0; unfold PTFS_R1 at r1; unfold PTFS_Q2C0 at c0; unfold PTFS_Q2C1 at c1; unfold PTFS_Q2C2 at c2
    rw [e1, e4, e5, e6, e7, e23] at r0 r1 c0 c1 c2
    have hr0 : 1048575 * (8640 + 933) + 933 * tau ≤ B6416PTFullShear.affineWeight t n₀ n₁ n₃ E := by
      unfold B6416PTFullShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8640 + 933 - 5) + 932 * tau ≤ B6416PTFullShear.affineWeight t n₀ n₁ n₃ E - (t + 5242874) := by
      unfold B6416PTFullShear.affineWeight
      exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6416PTFullShear.encodedCorner 2 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416PTFullShear.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6416PTFullShear.encodedCorner 2 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416PTFullShear.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6416PTFullShear.encodedCorner 2 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; norm_num [B6416PTFullShear.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1
    omega

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416Wall2Cuts
