import ProximityPrize.SubmissionBinaryLower.H16ExtendedDecision6412
import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerDeterminantTriangle6419

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6419RTNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear B6407Table4Common
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6412H16Moments (source_moments cofactor_moments)
open B6412H16Total (exceptionalCount nativeExceptional exceptional_eq_native mixed_lower)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-! # Reverse-Tilt TotalSlots Payer for Native (`G < 20972`, `H ≤ 40*q`, `A = 1481386`)
Reuses `H16ExtendedMoments6412` (`s = 4100`, `J = 46200`) with `(m, d, s, br, b3, T₁) = (16000, 1500, 4100, 280, 2800, 950000000)`. -/

def priceWitness (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true, 494, 9396620420, 450, 280, 432531, 5029892329, 9396872457 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 11500 62600 66069996999 85981100 q (950164000 * q)
      (4950000000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_10000_4100 : rankKerD 10000 4100 = 337507337650 ∧ localMoment 10000 4100 = 2745518969879925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10000_4099 : rankKerD 10000 4099 = 337439924700 ∧ localMoment 10000 4099 = 2744840783790225 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_13000_4100 : rankKerD 13000 4100 = 595232989150 ∧ localMoment 13000 4100 = 6017743182828925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_12999_4099 : rankKerD 12999 4099 = 595010689150 ∧ localMoment 12999 4099 = 6014881451625275 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16000_4100 : rankKerD 16000 4100 = 926767640650 ∧ localMoment 16000 4100 = 11209001395777925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_15998_4099 : rankKerD 15998 4099 = 926323267799 ∧ localMoment 15998 4099 = 11202061805005927 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16280_4100 : rankKerD 16280 4100 = 961476773990 ∧ localMoment 16280 4100 = 11807198772837165 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16278_4099 : rankKerD 16278 4099 = 961019919019 ∧ localMoment 16278 4099 = 11799965094982367 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_21800_4100 : rankKerD 21800 4100 = 1777024153550 ∧ localMoment 21800 4100 = 28333372351479325 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_21797_4099 : rankKerD 21797 4099 = 1776118887647 ∧ localMoment 21797 4099 = 28314766067440183 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (16000 * A + 280 * (regular f).card + 2800 * (three f).card) + 3000 * f.WF - (3000 * (3 * A + 1048574 + 20971) + 1)

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  10000 + 3000 * min (f.k i) 3 + (if i ∈ regular f then 280 else 0) + (if i ∈ three f then 2800 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 280 else 0

def Surplus {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 950000000 * q
  (∑ i, Fintype.card (Seeds (primaryDepth f i) 4100 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 16280 4100 280 46200 (T + 4100 * H)) +
    Fintype.card (TotalSlots wY (weight f - f.WF) 4099 q (T - H) 46195) <
    Fintype.card (TotalSlots wY (weight f) 4100 q T 46200) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H))

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 4100 : ℤ) * (T + 1) - q * (localMoment m 4100) -
    ((rankKerD (m - k) 4099 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 4099))

def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost q T H 10000 0 +
  (n₁ : ℤ) * localCost q T H 13000 1 +
  (nₑ : ℤ) * localCost q T H 16000 2 +
  (nᵣ : ℤ) * localCost q T H 16280 2 +
  (n₃ : ℤ) * localCost q T H 21800 3

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 950000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 181042201 - q * 4364747712950) -
    (((T : ℤ) + 1) * 4576764967760806550 - q * 141312057593092642801325)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 180979602 - q * 4362741927244) -
    (((T : ℤ) - H + 1) * 4574661751228737202 - q * 141231741596096831933869)) -
  2 * (groupedLocalCost q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 16280 4100 280 46200) * (T + 4100 * H + 1))

def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper then
      (-1933360590953788841925522:ℤ)+350349102482787278*WF+716259312323645686*n₀+421957678442943486*n₁-542684550791748296*n₃+911811642560*nₑ
    else
      (-1933259298222571856325762:ℤ)+350330105958863348*WF+716217760837042556*n₀+421934156909851856*n₁-542660866752937136*n₃+582159056360*nₑ
  else
    if upper then
      (-3866721179872534292918390:ℤ)+700698204596797954*WF+1432518623893371570*n₀+843915356441741270*n₁-1085369101012264888*n₃+1823623285120*nₑ
    else
      (-3866518594410100321718870:ℤ)+700660211548950094*WF+1432435520920165310*n₀+843868313375558010*n₁-1085321732934642568*n₃+1164318112720*nₑ

theorem exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 2 * (16000 * 1481386 + 280 * (nᵣ : ℤ) + 2800 * (n₃ : ℤ)) + 3000 * WF - (3000 * (3 * 1481386 + 1048574 + 20971) + 1)) :
    exactMargin q W WF ((if upper then 40 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin, encodedMargin, groupedLocalCost, localCost, feeRows,
      local_10000_4100.1, local_10000_4100.2, local_10000_4099.1, local_10000_4099.2,
      local_13000_4100.1, local_13000_4100.2, local_12999_4099.1, local_12999_4099.2,
      local_16000_4100.1, local_16000_4100.2, local_15998_4099.1, local_15998_4099.2,
      local_16280_4100.1, local_16280_4100.2, local_16278_4099.1, local_16278_4099.2,
      local_21800_4100.1, local_21800_4100.2, local_21797_4099.1, local_21797_4099.2, part] <;>
    ring

private theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (lo : 5 * q ≤ H) (hi : H ≤ 40 * q)
    (p : 0 < exactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ)
    (p' : 0 < exactMargin q W WF (40 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (35 * (q : ℤ)) * exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((40 * (q : ℤ)) - H) * exactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ +
      ((H : ℤ) - 5 * q) * exactMargin q W WF (40 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold exactMargin groupedLocalCost localCost
    push_cast; ring
  by_contra! n
  have left : 35 * (q : ℤ) * exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0 ≤ (H : ℤ) - 5 * q := by omega
  have hip : 0 ≤ 40 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) - 5 * q ∨ 0 < 40 * (q : ℤ) - H by omega) with a | a
  · have a0 := mul_pos a p'
    have a1 := mul_nonneg hip p.le
    omega
  · have a0 := mul_pos a p
    have a1 := mul_nonneg lop p'.le
    omega

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J → ℕ) :
    (∑ i : J, ((f i : ℤ) - (g i : ℤ))) = (((∑ i : J, f i) : ℕ) : ℤ) - (((∑ i : J, g i) : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv ≤ 2 * V) (hi : 2 * C ≤ lc)
    (b : (lc : ℤ) + 2 * ((P : ℤ) - A + R) < lv) : P + R + C < V + A := by omega

theorem source_linear_eq (W q T : ℕ) (h : 1048575 * 46200 ≤ W) (r : q * 46200 ≤ T + 1) :
    (linearDimension 1048575 W 4100 q T 46200 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 181042201 - q * 4364747712950) -
        (((T : ℤ) + 1) * 4576764967760806550 - q * 141312057593092642801325) := by
  have ss := dimension_eq_moments 1048575 W 4100 q T 46200 1 (by decide) (by decide) h r
  dsimp only at ss; rw [source_moments] at ss; dsimp only at ss; zify at ss; linear_combination ss

theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 46195 ≤ W - WF) (r : q * 46195 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 4099 q (T - H) 46195 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 180979602 - q * 4362741927244) -
        (((T : ℤ) - H + 1) * 4574661751228737202 - q * 141231741596096831933869) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 4099 q (T - H) 46195 2 (by decide) (by decide) h r
  dsimp only at cs; rw [cofactor_moments] at cs; dsimp only at cs; zify [hW, hT] at cs; linear_combination cs

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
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
      ext i
      constructor
      · intro h; exact (Finset.mem_filter.mp h).2
      · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h).2.1⟩, h⟩
    have h2 : B.filter (fun i => i ∉ regular f) = s2e := by
      ext i; simp only [B, s2e, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, h2] at hsplit
    have hcard : (regular f).card + s2e.card = B.card := hsplit
    change s2e.card = B.card - (regular f).card
    omega
  have hpart : ∀ i : I,
      localCost q T H (primaryDepth f i) (f.k i) =
      (if i ∈ s0 then localCost q T H 10000 0 else 0) +
      (if i ∈ s1 then localCost q T H 13000 1 else 0) +
      (if i ∈ s2e then localCost q T H 16000 2 else 0) +
      (if i ∈ s2r then localCost q T H 16280 2 else 0) +
      (if i ∈ s3 then localCost q T H 21800 3 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · have nr := notreg (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, nt, primaryDepth]
    · have nr := notreg (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, nt, primaryDepth]
    · have nt := notthree (by decide)
      by_cases hr : i ∈ regular f
      · simp [s0, s1, s2e, s2r, s3, hki, hr, nt, primaryDepth]
      · simp [s0, s1, s2e, s2r, s3, hki, hr, nt, primaryDepth]
    · have nr := notreg (by decide)
      have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, nr, ht, primaryDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold groupedLocalCost count
  rw [ne_eq]

private theorem depth_le {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primaryDepth f i ≤ 35000 := by
  unfold primaryDepth
  have h1 : min (f.k i) 3 ≤ 3 := Nat.min_le_right _ _
  split_ifs <;> omega

private theorem h_le_T_aux (q H : ℕ) (hH : H ≤ 40 * q) : H ≤ 950000000 * q := by omega
private theorem room1_aux (q d : ℕ) (hq : q = 1 ∨ q = 2) (hd : d ≤ 35000) : q * (4100 + 2 * d) ≤ 950000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem room2_aux (q H d : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hd : d ≤ 35000) : q * (4099 + 2 * d) ≤ 950000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rt_aux (q : ℕ) (hq : q = 1 ∨ q = 2) : q * 46200 ≤ 950000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rc_aux (q H : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) : q * 46195 ≤ 950000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q) (kcap : ∀ i, f.k i ≤ 3)
    (sourceRoom : wY * 46200 ≤ weight f) (cofactorRoom : wY * 46195 ≤ weight f - f.WF)
    (pos : 0 < exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f)) : Surplus f := by
  let T := 950000000 * q
  let H := mixed q f.F
  let W := weight f
  have hT : H ≤ T := h_le_T_aux q H height
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by norm_num [wY] : 0 < wY * 46195).trans_le cofactorRoom))
  have room1 (i : I) : q * (4100 + 2 * primaryDepth f i) ≤ T + 1 := room1_aux q _ hq (depth_le f i)
  have room2 (i : I) : q * (4099 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := room2_aux q H _ hq height ((Nat.sub_le _ _).trans (depth_le f i))
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 4100 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H)) := by
    have a := seeds_exact (primaryDepth f i) 4100 q T (room1 i)
    have b := seeds_exact (primaryDepth f i - f.k i) 4099 q (T - H) (room2 i)
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have rt : q * 46200 ≤ T + 1 := rt_aux q hq
  have rc : q * 46195 ≤ T - H + 1 := rc_aux q H hq height
  have low := (linearDimension_bounds wY W 4100 q T 46200 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 4099 q (T - H) 46195 (by decide) cofactorRoom).2
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  have budget : (linearDimension wY (W - f.WF) 4099 q (T - H) 46195 2 : ℤ) +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        (regular f).card * (feeRows 16280 4100 280 46200) * (T + 4100 * H + 1)) <
      (linearDimension wY W 4100 q T 46200 1 : ℤ) := by
    rw [local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 4099 q (T - H) 46195 2 : ℤ) + _ <
      (linearDimension 1048575 W 4100 q T 46200 1 : ℤ)
    rw [se, ce]
    unfold exactMargin at pos; dsimp only [T, H, W] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget
  rw [sum_int_sub] at budget
  unfold Surplus; dsimp only
  change (∑ i, Fintype.card (Seeds (primaryDepth f i) 4100 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 16280 4100 280 46200 (T + 4100 * H)) +
    Fintype.card (TotalSlots wY (W - f.WF) 4099 q (T - H) 46195) <
    Fintype.card (TotalSlots wY W 4100 q T 46200) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H))
  rw [B6402RegularSystem.card_tests 16280 4100 280 46200 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _ + 2 * (_ - _ + (((regular f).card * (feeRows 16280 4100 280 46200 * (T + 4100 * H + 1)) : ℕ) : ℤ)) < _
  push_cast
  rw [← mul_assoc ((regular f).card : ℤ)]
  push_cast at budget
  exact budget

def Pass {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY * 46200 ≤ weight f ∧ wY * 46195 ≤ weight f - f.WF ∧
    ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)

def Failed {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0 ≤ (-16406516881:ℤ)+3000*WF-560*(n₀+n₁+nₑ)+5040*n₃ ∧
  0 ≤ (-16401274006:ℤ)+2999*WF-560*(n₀+n₁+nₑ)+5040*n₃ ∧
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin qp upper WF n₀ n₁ n₃ nₑ)

private theorem weight_int_eq (nr n3 wf : ℕ) :
    ((2 * (16000 * 1481386 + 280 * nr + 2800 * n3) + 3000 * wf - (3000 * (3 * 1481386 + 1048574 + 20971) + 1) : ℕ) : ℤ) =
      2 * (16000 * 1481386 + 280 * (nr : ℤ) + 2800 * (n3 : ℤ)) + 3000 * (wf : ℤ) - (3000 * (3 * 1481386 + 1048574 + 20971) + 1) := by
  omega

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ) (part : n₀ + n₁ + n₃ + nr + ne = 2097152) :
    let W := 2 * (16000 * 1481386 + 280 * nr + 2800 * n₃) + 3000 * WF - (3000 * (3 * 1481386 + 1048574 + 20971) + 1)
    (wY * 46200 ≤ W ∧ wY * 46195 ≤ W - WF) ↔
      (0 ≤ (-16406516881:ℤ)+3000*(WF:ℤ)-560*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+5040*(n₃:ℤ) ∧
       0 ≤ (-16401274006:ℤ)+2999*(WF:ℤ)-560*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+5040*(n₃:ℤ)) := by
  dsimp only
  change (1048575 * 46200 ≤ _ ∧ 1048575 * 46195 ≤ _) ↔ _
  omega

theorem surplus_of_passes {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (kcap : ∀ i, f.k i ≤ 3) (ok : Pass f) : Surplus f := by
  classical
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    unfold exceptionalCount; omega
  have hW : (weight f : ℤ) = 2 * (16000 * 1481386 + 280 * ((regular f).card : ℤ) + 2800 * ((count f.k 3) : ℤ)) +
      3000 * (f.WF : ℤ) - (3000 * (3 * 1481386 + 1048574 + 20971) + 1) := by
    unfold weight
    have hA : A = 1481386 := rfl
    have h3 : (three f).card = count f.k 3 := rfl
    rw [hA, h3]
    exact weight_int_eq (regular f).card (count f.k 3) f.WF
  have p5 : 0 < exactMargin q (weight f) f.WF (5 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have eq5 := exact_endpoint q hq false (weight f) f.WF _ _ _ _ _ part hW
    simp only [Bool.false_eq_true, ↓reduceIte] at eq5
    rw [eq5]; exact ok.2.2 q hq false
  have p40 : 0 < exactMargin q (weight f) f.WF (40 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have eq40 := exact_endpoint q hq true (weight f) f.WF _ _ _ _ _ part hW
    simp only [↓reduceIte] at eq40
    rw [eq40]; exact ok.2.2 q hq true
  have qpos : 0 < q := by rcases hq with rfl | rfl <;> decide
  exact surplus_of_exact_margin hq f height kcap ok.1 ok.2.1
    (endpoint_positive q (weight f) f.WF (mixed q f.F) _ _ _ _ _ qpos (mixed_lower f) height p5 p40)

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 16280 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  refine ⟨fibre.1, fibre.2, ?_⟩
  simp only [primaryDepth, fibre.1, ite_eq_left h, ite_eq_right nt]
  decide

theorem charge_gap (wf : ℕ) (k : I → ℕ) (Az : Finset I) :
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
  unfold G_val; rw [hsum]; ring

private theorem tilted_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az)
    (gapHi : G_val f.WF f.k Az ≤ 20971) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      ((if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
        (if i ∈ regular f then (560 : ℤ) else 0) +
        (if i ∈ three f then (5600 : ℤ) else 0) +
        (if i ∈ Az then (23000 : ℤ) + 3000 * B6402ResidualGap.charge (f.k i) else 0) := by
    have hk := kcap i
    by_cases hA : i ∈ Az
    · have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
      have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
      interval_cases hki : f.k i
      · have nr := notreg (by decide); have nt := notthree (by decide)
        simp [hA, nr, nt, primaryDepth, B6402ResidualGap.charge, hki]
      · have nr := notreg (by decide); have nt := notthree (by decide)
        simp [hA, nr, nt, primaryDepth, B6402ResidualGap.charge, hki]
      · have nt := notthree (by decide)
        by_cases hR : i ∈ regular f <;> simp [hA, hR, nt, primaryDepth, B6402ResidualGap.charge, hki]
      · have nr := notreg (by decide)
        have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
        simp [hA, nr, ht, primaryDepth, B6402ResidualGap.charge, hki]
    · have nt : i ∉ three f := fun ht => hA (forced ht)
      by_cases hR : i ∈ regular f <;> simp [hA, hR, nt, missDepth]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
      560 * ((regular f).card : ℤ) + 5600 * ((three f).card : ℤ) + 23000 * (Az.card : ℤ) +
        3000 * ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) := by
    rw [Nat.cast_sum]
    simp only [split, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW : (weight f : ℤ) = 2 * (16000 * 1481386 + 280 * ((regular f).card : ℤ) + 2800 * ((three f).card : ℤ)) +
      3000 * (f.WF : ℤ) - (3000 * (3 * 1481386 + 1048574 + 20971) + 1) :=
    weight_int_eq (regular f).card (three f).card f.WF
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  push_cast at cg
  have hm : (1481386 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  linarith only [cg, gapHi, hm]

theorem generic_regular_capture_cleared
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
    rw [exRows, exCols, add_zero, add_zero]; exact surplus
  obtain ⟨u, v, n, td, pr, re, _⟩ := interpolate hw hs hH (le_refl JB) x y hy k m reg
    (Empty.elim : Empty → I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
    Empty.elim Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) hae
  have deg := B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
  exact cleared_from_solution hw hs x y reg (Empty.elim : Empty → I')
    R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi => Or.inl (marks i hi))
    fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
    u v n deg pr re Empty.elim (fun x => x.elim) (fun x => x.elim)

private theorem order_at (k r t l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (10000 + 3000 * min k 3 + r + t) k 4100 ≤ l + 2 * r) :
    (2 * 11500 : ℤ) + 2 * t + 7100 * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 4100 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 4100 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * 280 else 0))
    (gap : G_val f.WF f.k Az ≤ 20971) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (11500 : ℤ) * ((Az.card : ℤ) - A) ≤ (85981100 : ℕ) := by
  classical
  have site (i : I) :
      (2 * 11500 : ℤ) + (if i ∈ three f then (5600 : ℤ) else 0) + 7100 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 280 else 0) (if i ∈ three f then 2800 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 560 * ((regular f).card : ℤ) ≤
      2 * (16000 * 1481386 + 280 * ((regular f).card : ℤ) + 2800 * ((three f).card : ℤ)) +
      3000 * (f.WF : ℤ) - (3000 * (3 * 1481386 + 1048574 + 20971) + 1) + 4100 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt
    have hwf := f.lower
    have hw : (wY - 1 : ℕ) = 1048574 := by decide
    rw [hw] at h hwf
    have hW := weight_int_eq (regular f).card (three f).card f.WF
    change (weight f : ℤ) = _ at hW
    push_cast [Nat.cast_sub hwf] at h
    linarith only [h, hW]
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 20971 := cg ▸ gap
  change _ - _ + 2 * (11500 : ℤ) * ((Az.card : ℤ) - (1481386 : ℕ)) ≤ (85981100 : ℕ)
  push_cast at sumL hG ⊢
  nlinarith only [wI, sumL, hG]

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5544494) (n3 : (three f).card ≤ 25000)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 4100 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 66069996999 := by
  have hwf := f.lower
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf
  unfold weight at wt
  have hA : A = 1481386 := rfl
  rw [hA] at wt
  omega

theorem payment_with_denominator_reserve {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5544494) (n3 : (three f).card ≤ 25000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (surplus : Surplus f) : FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) := by
  classical
  let H := mixed q f.F
  let T := 950000000 * q
  have hT : H ≤ T := h_le_T_aux q H height
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg, mem, onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 4100 q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 4100 280 46200 (T + 4100 * H))) +
        Fintype.card (TotalSlots wY (weight f - wdeg wY f.F) 4099 q (T - H) 46195) <
      Fintype.card (TotalSlots wY (weight f) 4100 q T 46200) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H))) := by
    have tc : (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 4100 280 46200 (T + 4100 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 16280 4100 280 46200 (T + 4100 * H)) := by
      have eq : ∀ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 4100 280 46200 (T + 4100 * H)) =
          Fintype.card (B6402RegularSystem.Tests 16280 4100 280 46200 (T + 4100 * H)) := fun r => by rw [(facts r).2.2]
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      rw [show Fintype.card R = (regular f).card from Fintype.card_fin _]
    rw [tc, f.fw]
    exact surplus
  have cover (i : I) (hi' : i ∈ regular f) : ∃ r : R, reg r = i ∧ 280 = 280 := by
    obtain ⟨r, hr⟩ := onto i hi'; exact ⟨r, hr, rfl⟩
  have marks (i : I) (hi' : missDepth f i ≠ 0) : ∃ r : R, reg r = i ∧ 280 = missDepth f i := by
    by_cases hr : i ∈ regular f
    · obtain ⟨r, hr'⟩ := onto i hr; exact ⟨r, hr', by simp only [missDepth, ite_eq_left hr]⟩
    · exact (hi' (by simp only [missDepth, ite_eq_right hr])).elim
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, cap⟩ := generic_regular_capture_cleared
    (w := wY) (W := weight f) (WF := f.WF) (s := 4100) (q := q) (T := T) (H := H) (J := 46200)
    (by decide) (by decide) hT BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    f.k (primaryDepth f) (missDepth f) reg (fun _ => 280) (regular f) 280 cover marks
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [show Fintype.card R = (regular f).card from Fintype.card_fin _] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 950164000 * q := by
    have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4100 height) T)
    dsimp [T] at h1; rcases hq with rfl | rfl <;> omega
  have qw : weightedSupportDegree Q wY ≤ 66069996999 := cleaned_weight hi n3 wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨d⟩ := native z hz
    intro i hi'; rw [← d.fitSet]; apply d.forcedFits i; rw [d.orders]; exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz
    have hzS := (Finset.mem_sdiff.mp hz).1
    obtain ⟨d⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    have many : A ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    have hg : G_val f.WF f.k (Az z) ≤ 20971 := by have := gap z hzS; omega
    exact cap z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
      (tilted_load f kcap (Az z) many (forced z hzS) hg)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (11500 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 85981100 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z) ≤ 20971 := by have := gap z hzS; omega
    exact cleaned_deficit kcap (forced z hzS) wt ordQ hg
  let cost := 4950000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 11500 62600 (950164000 * q) 66069996999 85981100
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have hroom : 2097152 * (40 * q) + cost ≤ 5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q := by
      unfold escapeReserve cost; omega
    exact (Nat.add_le_add_right exc _).trans hroom

theorem either_payment_or_failed_with_reserve {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (z : K) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) ∨ Failed f := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have hi : f.WF ≤ 5544494 := d.weight ▸ low.degreeHi
  have n3 : (three f).card ≤ 25000 := by
    change count f.k 3 ≤ 25000
    rw [← (same_counts d cap).2.2.2]
    exact low.n3Cap
  by_cases hfail : Failed f
  · exact Or.inr hfail
  · left
    have hpass : Pass f := Classical.not_not.mp hfail
    exact payment_with_denominator_reserve hq f window.height.le cap hi n3 S P Az native gap
      (surplus_of_passes hq f window.height.le cap hpass)

theorem failed_at_native {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  classical
  have kcap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨a, b, c, e⟩ := same_counts d kcap
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    have p := d.D.n_sum_eq_N
    rw [a, b, c, e] at p
    change count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 at p
    unfold exceptionalCount; omega
  rw [d.weight, a, b, e, ← exceptional_eq_native d]
  intro h
  apply failed
  have hroom := (encoded_room f.WF (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) part).mpr ⟨h.1, h.2.1⟩
  have hA : A = 1481386 := rfl
  have h3 : (three f).card = count f.k 3 := rfl
  refine ⟨?_, ?_, h.2.2⟩
  · unfold weight; rw [hA, h3]; exact hroom.1
  · unfold weight; rw [hA, h3]; exact hroom.2

end ProximityPrize.SubmissionBinaryLower.B6419RTNative
