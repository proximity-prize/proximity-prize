import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418NativePayer

set_option Elab.async false

/-! # Positive-Tilt `H16Extended` Payer (`B6418PTH16Ext`, `G ≥ 0` unconditionally, `m = 16200`, `d = 200`, `T₁ = 1000M`, `H ≤ 40*q`)
Reuses `H16ExtendedMoments6412` (`s = 4100`, `J = 46200`, ZERO new moment receipts!), costs `4543.19e15 * q ≤ 4950e15 * q`,
and combined with `H16Total` + `H16Flat` closes `64.18` Wall B (`AlphaSmallPower` Native) unconditionally! -/

namespace ProximityPrize.SubmissionBinaryLower.B6418PTH16Ext

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear B6407Table4Common
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6412H16Total (exceptionalCount nativeExceptional exceptional_eq_native mixed_lower)
open B6418RTNative (source_linear_eq cofactor_linear_eq charge_gap
  generic_regular_capture_cleared missDepth localCost)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def priceWitness (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true, 447, 9485875210, 450, 304, 432587, 4541249428, 9486129641 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 16800 62600 66697731299 77592699 q (1000164000 * q)
      (4950000000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_17000_4100 : rankKerD 17000 4100 = 1053681191150 ∧ localMoment 17000 4100 = 13442415466760925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_17000_4099 : rankKerD 17000 4099 = 1053453471200 ∧ localMoment 17000 4099 = 13439128585309225 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16600_4100 : rankKerD 16600 4100 = 1001931650950 ∧ localMoment 16600 4100 = 12516508270367725 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16599_4099 : rankKerD 16599 4099 = 1001588030950 ∧ localMoment 16599 4099 = 12511188004482875 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16200_4100 : rankKerD 16200 4100 = 951494270750 ∧ localMoment 16200 4100 = 11634164785974525 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16198_4099 : rankKerD 16198 4099 = 951040998099 ∧ localMoment 16198 4099 = 11627015912488527 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16480_4100 : rankKerD 16480 4100 = 986662660090 ∧ localMoment 16480 4100 = 12247278797913765 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_16478_4099 : rankKerD 16478 4099 = 986196793319 ∧ localMoment 16478 4099 = 12239830363008967 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_22000_4100 : rankKerD 22000 4100 = 1811263943650 ∧ localMoment 22000 4100 = 29120035821675925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_21997_4099 : rankKerD 21997 4099 = 1810345818147 ∧ localMoment 21997 4099 = 29101022236521783 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (16200 * A + 280 * (regular f).card + 6200 * (three f).card) + 400 * (3 * A + 1048574 + 0) - (400 * f.WF + 1)

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  15800 + 400 * (3 - min (f.k i) 3) + (if i ∈ regular f then 280 else 0) + (if i ∈ three f then 6200 else 0)

def Surplus {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 1000000000 * q
  (∑ i, Fintype.card (Seeds (primaryDepth f i) 4100 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 16480 4100 280 46200 (T + 4100 * H)) +
    Fintype.card (TotalSlots wY (weight f - f.WF) 4099 q (T - H) 46195) <
    Fintype.card (TotalSlots wY (weight f) 4100 q T 46200) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H))

def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost q T H 17000 0 +
  (n₁ : ℤ) * localCost q T H 16600 1 +
  (nₑ : ℤ) * localCost q T H 16200 2 +
  (nᵣ : ℤ) * localCost q T H 16480 2 +
  (n₃ : ℤ) * localCost q T H 22000 3

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 1000000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 181042201 - q * 4364747712950) -
    (((T : ℤ) + 1) * 4576764967760806550 - q * 141312057593092642801325)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 180979602 - q * 4362741927244) -
    (((T : ℤ) - H + 1) * 4574661751228737202 - q * 141231741596096831933869)) -
  2 * (groupedLocalCost q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 16480 4100 280 46200) * (T + 4100 * H + 1))

def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper then
      (-862089019156709279746122:ℤ)+155933538815479078*WF+451090386327679286*n₀+219298502099965486*n₁-153457324117417496*n₃+900858490560*nₑ
    else
      (-862106561421366924888362:ℤ)+155936078864193148*WF+451097225552130156*n₀+219301710743598856*n₁-153476047575948336*n₃+571209824360*nₑ
  else
    if upper then
      (-1724178037451300975296190:ℤ)+311867077475018154*WF+902180772204253170*n₀+438597003980625670*n₁-306914648081356888*n₃+1801716981120*nₑ
    else
      (-1724213121980616265580670:ℤ)+311872157572446294*WF+902194450653154910*n₀+438603421267892410*n₁-306952094998418568*n₃+1142419648720*nₑ

theorem exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 2 * (16200 * 1481466 + 280 * (nᵣ : ℤ) + 6200 * (n₃ : ℤ)) + 400 * (3 * 1481466 + 1048574 + 0) - (400 * WF + 1)) :
    exactMargin q W WF ((if upper then 40 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin, encodedMargin, groupedLocalCost, localCost, feeRows,
      local_17000_4100.1, local_17000_4100.2, local_17000_4099.1, local_17000_4099.2,
      local_16600_4100.1, local_16600_4100.2, local_16599_4099.1, local_16599_4099.2,
      local_16200_4100.1, local_16200_4100.2, local_16198_4099.1, local_16198_4099.2,
      local_16480_4100.1, local_16480_4100.2, local_16478_4099.1, local_16478_4099.2,
      local_22000_4100.1, local_22000_4100.2, local_21997_4099.1, local_21997_4099.2, part] <;>
    ring

private theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (lo : 5 * q ≤ H) (hi : H ≤ 40 * q)
    (p : 0 < exactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ)
    (p' : 0 < exactMargin q W WF (40 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (35 * (q : ℤ)) * exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((40 * (q : ℤ)) - H) * exactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ +
      ((H : ℤ) - 5 * q) * exactMargin q W WF (40 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold exactMargin groupedLocalCost localCost; push_cast; ring
  by_contra! n
  have left : 35 * (q : ℤ) * exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0 ≤ (H : ℤ) - 5 * q := by omega
  have hip : 0 ≤ 40 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) - 5 * q ∨ 0 < 40 * (q : ℤ) - H by omega) with a | a
  · have a0 := mul_pos a p'; have a1 := mul_nonneg hip p.le; omega
  · have a0 := mul_pos a p; have a1 := mul_nonneg lop p'.le; omega

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J → ℕ) :
    (∑ i : J, ((f i : ℤ) - (g i : ℤ))) = (((∑ i : J, f i) : ℕ) : ℤ) - (((∑ i : J, g i) : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv ≤ 2 * V) (hi : 2 * C ≤ lc)
    (b : (lc : ℤ) + 2 * ((P : ℤ) - A + R) < lv) : P + R + C < V + A := by omega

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
      ext i; constructor
      · intro h; exact (Finset.mem_filter.mp h).2
      · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h).2.1⟩, h⟩
    have h2 : B.filter (fun i => i ∉ regular f) = s2e := by
      ext i; simp only [B, s2e, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, h2] at hsplit
    have hcard : (regular f).card + s2e.card = B.card := hsplit
    change s2e.card = B.card - (regular f).card; omega
  have hpart : ∀ i : I,
      localCost q T H (primaryDepth f i) (f.k i) =
      (if i ∈ s0 then localCost q T H 17000 0 else 0) +
      (if i ∈ s1 then localCost q T H 16600 1 else 0) +
      (if i ∈ s2e then localCost q T H 16200 2 else 0) +
      (if i ∈ s2r then localCost q T H 16480 2 else 0) +
      (if i ∈ s3 then localCost q T H 22000 3 else 0) := by
    intro i
    have hk := kcap i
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
  unfold groupedLocalCost count; rw [ne_eq]

private theorem depth_le {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primaryDepth f i ≤ 35000 := by
  unfold primaryDepth; split_ifs <;> omega

private theorem h_le_T_aux_p (q H : ℕ) (hH : H ≤ 40 * q) : H ≤ 1000000000 * q := by omega
private theorem room1_aux_p (q d : ℕ) (hq : q = 1 ∨ q = 2) (hd : d ≤ 35000) : q * (4100 + 2 * d) ≤ 1000000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem room2_aux_p (q H d : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hd : d ≤ 35000) : q * (4099 + 2 * d) ≤ 1000000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rt_aux_p (q : ℕ) (hq : q = 1 ∨ q = 2) : q * 46200 ≤ 1000000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rc_aux_p (q H : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) : q * 46195 ≤ 1000000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q) (kcap : ∀ i, f.k i ≤ 3)
    (sourceRoom : wY * 46200 ≤ weight f) (cofactorRoom : wY * 46195 ≤ weight f - f.WF)
    (pos : 0 < exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f)) : Surplus f := by
  let T := 1000000000 * q
  let H := mixed q f.F
  let W := weight f
  have hT : H ≤ T := h_le_T_aux_p q H height
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by norm_num [wY] : 0 < wY * 46195).trans_le cofactorRoom))
  have room1 (i : I) : q * (4100 + 2 * primaryDepth f i) ≤ T + 1 := room1_aux_p q _ hq (depth_le f i)
  have room2 (i : I) : q * (4099 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := room2_aux_p q H _ hq height ((Nat.sub_le _ _).trans (depth_le f i))
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 4100 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H)) := by
    have a := seeds_exact (primaryDepth f i) 4100 q T (room1 i)
    have b := seeds_exact (primaryDepth f i - f.k i) 4099 q (T - H) (room2 i)
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have rt : q * 46200 ≤ T + 1 := rt_aux_p q hq
  have rc : q * 46195 ≤ T - H + 1 := rc_aux_p q H hq height
  have low := (linearDimension_bounds wY W 4100 q T 46200 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 4099 q (T - H) 46195 (by decide) cofactorRoom).2
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  have budget : (linearDimension wY (W - f.WF) 4099 q (T - H) 46195 2 : ℤ) +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        (regular f).card * (feeRows 16480 4100 280 46200) * (T + 4100 * H + 1)) <
      (linearDimension wY W 4100 q T 46200 1 : ℤ) := by
    rw [local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 4099 q (T - H) 46195 2 : ℤ) + _ <
      (linearDimension 1048575 W 4100 q T 46200 1 : ℤ)
    rw [se, ce]; unfold exactMargin at pos; dsimp only [T, H, W] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  unfold Surplus; dsimp only
  change (∑ i, Fintype.card (Seeds (primaryDepth f i) 4100 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 16480 4100 280 46200 (T + 4100 * H)) +
    Fintype.card (TotalSlots wY (W - f.WF) 4099 q (T - H) 46195) <
    Fintype.card (TotalSlots wY W 4100 q T 46200) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H))
  rw [B6402RegularSystem.card_tests 16480 4100 280 46200 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _ + 2 * (_ - _ + (((regular f).card * (feeRows 16480 4100 280 46200 * (T + 4100 * H + 1)) : ℕ) : ℤ)) < _
  push_cast; rw [← mul_assoc ((regular f).card : ℤ)]; push_cast at budget; exact budget

def Pass {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY * 46200 ≤ weight f ∧ wY * 46195 ≤ weight f - f.WF ∧
    ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)

def Failed {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0 ≤ (2926927319:ℤ)-400*WF-560*(n₀+n₁+nₑ)+11840*n₃ ∧
  0 ≤ (2932170194:ℤ)-401*WF-560*(n₀+n₁+nₑ)+11840*n₃ ∧
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin qp upper WF n₀ n₁ n₃ nₑ)

private theorem weight_int_eq (nr n3 wf : ℕ) (hi : wf ≤ 5542191) :
    ((2 * (16200 * 1481466 + 280 * nr + 6200 * n3) + 400 * (3 * 1481466 + 1048574 + 0) - (400 * wf + 1) : ℕ) : ℤ) =
      2 * (16200 * 1481466 + 280 * (nr : ℤ) + 6200 * (n3 : ℤ)) + 400 * (3 * 1481466 + 1048574 + 0) - (400 * (wf : ℤ) + 1) := by
  omega

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ) (hi : WF ≤ 5542191) (part : n₀ + n₁ + n₃ + nr + ne = 2097152) :
    let W := 2 * (16200 * 1481466 + 280 * nr + 6200 * n₃) + 400 * (3 * 1481466 + 1048574 + 0) - (400 * WF + 1)
    (wY * 46200 ≤ W ∧ wY * 46195 ≤ W - WF) ↔
      (0 ≤ (2926927319:ℤ)-400*(WF:ℤ)-560*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+11840*(n₃:ℤ) ∧
       0 ≤ (2932170194:ℤ)-401*(WF:ℤ)-560*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+11840*(n₃:ℤ)) := by
  dsimp only; change (1048575 * 46200 ≤ _ ∧ 1048575 * 46195 ≤ _) ↔ _; omega

theorem surplus_of_passes {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5542191) (ok : Pass f) : Surplus f := by
  classical
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card
    intro i hi'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi').2.1⟩
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    unfold exceptionalCount; omega
  have hW : (weight f : ℤ) = 2 * (16200 * 1481466 + 280 * ((regular f).card : ℤ) + 6200 * ((count f.k 3) : ℤ)) +
      400 * (3 * 1481466 + 1048574 + 0) - (400 * (f.WF : ℤ) + 1) := by
    unfold weight; have hA : A = 1481466 := rfl; have h3 : (three f).card = count f.k 3 := rfl
    rw [hA, h3]; exact weight_int_eq (regular f).card (count f.k 3) f.WF hi
  have p5 : 0 < exactMargin q (weight f) f.WF (5 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have eq5 := exact_endpoint q hq false (weight f) f.WF _ _ _ _ _ part hW
    simp only [Bool.false_eq_true, ↓reduceIte] at eq5; rw [eq5]; exact ok.2.2 q hq false
  have p40 : 0 < exactMargin q (weight f) f.WF (40 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) := by
    have eq40 := exact_endpoint q hq true (weight f) f.WF _ _ _ _ _ part hW
    simp only [↓reduceIte] at eq40; rw [eq40]; exact ok.2.2 q hq true
  have qpos : 0 < q := by rcases hq with rfl | rfl <;> decide
  exact surplus_of_exact_margin hq f height kcap ok.1 ok.2.1
    (endpoint_positive q (weight f) f.WF (mixed q f.F) _ _ _ _ _ qpos (mixed_lower f) height p5 p40)

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 16480 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  refine ⟨fibre.1, fibre.2, ?_⟩
  simp only [primaryDepth, fibre.1, ite_eq_left h, ite_eq_right nt]; decide

private theorem tilted_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5542191) (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 0 ≤ G_val f.WF f.k Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      ((if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
        (if i ∈ regular f then (560 : ℤ) else 0) +
        (if i ∈ three f then (12400 : ℤ) else 0) +
        (if i ∈ Az then (33600 : ℤ) - 400 * B6402ResidualGap.charge (f.k i) else 0) := by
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
      560 * ((regular f).card : ℤ) + 12400 * ((three f).card : ℤ) + 33600 * (Az.card : ℤ) -
        400 * ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) := by
    rw [Nat.cast_sum]
    simp only [split, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW := weight_int_eq (regular f).card (three f).card f.WF hi
  change (weight f : ℤ) = _ at hW
  apply Int.ofNat_lt.mp; rw [hsum, hW]; push_cast at cg
  have hm : (1481466 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  linarith only [cg, gapLo, hm]

private theorem order_at (k r t l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (15800 + 400 * (3 - min k 3) + r + t) k 4100 ≤ l + 2 * r) :
    (33600 : ℤ) + 2 * (t : ℤ) + 3700 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5542191) (n3 : (three f).card ≤ 23717)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 4100 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 66697731299 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481466 := rfl; rw [hA] at wt; omega

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5542191) (forced : three f ⊆ Az)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 4100 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 4100 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 560 else 0))
    (gapHi : G_val f.WF f.k Az ≤ 20971) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (16800 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 77592699 := by
  classical
  have site (i : I) :
      (33600 : ℤ) + (if i ∈ three f then (12400 : ℤ) else 0) + 3700 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 280 else 0) (if i ∈ three f then 6200 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6418RTNative.charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 560 * ((regular f).card : ℤ) ≤
      2 * (16200 * 1481466 + 280 * ((regular f).card : ℤ) + 6200 * ((three f).card : ℤ)) +
      400 * (3 * 1481466 + 1048574 + 0) - (400 * (f.WF : ℤ) + 1) + 4100 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hW : (weight f : ℤ) = 2 * (16200 * 1481466 + 280 * ((regular f).card : ℤ) + 6200 * ((three f).card : ℤ)) +
        400 * (3 * 1481466 + 1048574 + 0) - (400 * (f.WF : ℤ) + 1) := by
      unfold weight; have hA : A = 1481466 := rfl; rw [hA]; exact weight_int_eq _ _ _ hi
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 20971 := by
    push_cast at cg; linarith only [cg, gapHi]
  change _ - _ + 2 * (16800 : ℤ) * ((Az.card : ℤ) - (1481466 : ℕ)) ≤ (77592699 : ℕ)
  push_cast at sumL hG ⊢; nlinarith only [wI, sumL, hG]

theorem payment_with_denominator_reserve {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5542191) (n3 : (three f).card ≤ 23717)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (surplus : Surplus f) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000 * q - 500000000 * q - escapeReserve q - 2000000000 * q) := by
  classical
  let y := linePow u₀ u₁ q
  let H := mixed q f.F
  let T := 1000000000 * q
  let R := Fin (regular f).card
  obtain ⟨reg, mem, onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have hT : H ≤ T := h_le_T_aux_p q H height
  have num :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 4100 q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 4100 280 46200 (T + 4100 * H))) +
        Fintype.card (TotalSlots wY (weight f - wdeg wY f.F) 4099 q (T - H) 46195) <
      Fintype.card (TotalSlots wY (weight f) 4100 q T 46200) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 4099 q (T - H))) := by
    have tc : (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 4100 280 46200 (T + 4100 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 16480 4100 280 46200 (T + 4100 * H)) := by
      have eq : ∀ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 4100 280 46200 (T + 4100 * H)) =
          Fintype.card (B6402RegularSystem.Tests 16480 4100 280 46200 (T + 4100 * H)) := fun r => by rw [(facts r).2.2]
      dsimp only [R]
      simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [tc, f.fw]; exact surplus
  have cover (i : I) (hi' : i ∈ regular f) : ∃ r : R, reg r = i ∧ (280 : ℕ) = 280 := by
    obtain ⟨r, hr⟩ := onto i hi'; exact ⟨r, hr, rfl⟩
  have marks (i : I) (hi' : B6418RTNative.missDepth f i ≠ 0) : ∃ r : R, reg r = i ∧ 280 = B6418RTNative.missDepth f i := by
    by_cases hr : i ∈ regular f
    · obtain ⟨r, hr'⟩ := onto i hr; exact ⟨r, hr', by simp only [B6418RTNative.missDepth, ite_eq_left hr]⟩
    · exact (hi' (by simp only [B6418RTNative.missDepth, ite_eq_right hr])).elim
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, cap⟩ := generic_regular_capture_cleared
    (w := wY) (W := weight f) (WF := f.WF) (s := 4100) (q := q) (T := T) (H := H) (J := 46200)
    (by decide) (by decide) hT BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    f.k (primaryDepth f) (B6418RTNative.missDepth f) reg (fun _ => 280) (regular f) 280 cover marks
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [show Fintype.card R = (regular f).card from Fintype.card_fin _] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 1000164000 * q := by
    have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4100 height) T)
    dsimp [T] at h1; rcases hq with rfl | rfl <;> omega
  have qw : weightedSupportDegree Q wY ≤ 66697731299 := cleaned_weight hi n3 wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨d⟩ := native z hz; intro i hi'; rw [← d.fitSet]; apply d.forcedFits i; rw [d.orders]; exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨d⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    have many : A ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    have hg0 : 0 ≤ G_val f.WF f.k (Az z) := by
      have h1 := d.D.a1_3a2_5a3_le
      have h2 := d.D.hWF_lo
      have hfc : ∀ {P : I → Prop} (i1 i2 : DecidablePred P),
          (@Finset.filter I P i1 d.D.Az).card = (@Finset.filter I P i2 d.D.Az).card :=
        fun _ _ => congrArg Finset.card (by ext i; simp only [Finset.mem_filter])
      have ha0 : (d.D.Az.filter fun i => d.D.k i = 0).card = d.D.a0 := by unfold B6407Table4Common.KerD45Data.a0; exact hfc _ _
      have ha1 : (d.D.Az.filter fun i => d.D.k i = 1).card = d.D.a1 := by unfold B6407Table4Common.KerD45Data.a1; exact hfc _ _
      have ha2 : (d.D.Az.filter fun i => d.D.k i = 2).card = d.D.a2 := by unfold B6407Table4Common.KerD45Data.a2; exact hfc _ _
      have ha3 : (d.D.Az.filter fun i => 3 ≤ d.D.k i).card = d.D.a3 := by unfold B6407Table4Common.KerD45Data.a3; exact hfc _ _
      have hw : (wY : ℕ) = 1048575 := rfl
      have hw1 : (wY - 1 : ℕ) = 1048574 := by decide
      have hg0D : 0 ≤ G_val d.D.W_F d.D.k d.D.Az := by
        unfold G_val
        rw [ha0, ha1, ha2, ha3, hw1]
        rw [hw] at h1 h2
        omega
      simpa only [d.weight, d.orders, d.fitSet] using hg0D
    exact cap z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
      (tilted_load f kcap hi (Az z) many (forced z hzS) hg0)
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (16800 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 77592699 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    have hg : G_val f.WF f.k (Az z) ≤ 20971 := by have := gap z hzS; omega
    exact cleaned_deficit kcap hi (forced z hzS) wt ordQ hg
  let cost := 4950000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 16800 62600 (1000164000 * q) 66697731299 77592699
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
  have hi : f.WF ≤ 5542191 := d.weight ▸ low.degreeHi
  have n3 : (three f).card ≤ 23717 := by
    change count f.k 3 ≤ 23717
    rw [← (same_counts d cap).2.2.2]
    exact low.n3Cap
  by_cases hfail : Failed f
  · exact Or.inr hfail
  · left
    have hpass : Pass f := Classical.not_not.mp hfail
    exact payment_with_denominator_reserve hq f window.height.le cap hi n3 S P Az native gap
      (surplus_of_passes hq f window.height.le cap hi hpass)

theorem failed_at_native {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (low : LowRepresentative d) (fail : Failed f) :
    ¬ EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  classical
  have kcap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have hi : f.WF ≤ 5542191 := d.weight ▸ low.degreeHi
  obtain ⟨c0, c1, c2, c3⟩ := same_counts d kcap
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h).2.1⟩
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    have p := d.D.n_sum_eq_N
    rw [c0, c1, c2, c3] at p
    change count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 at p
    unfold exceptionalCount; omega
  rw [d.weight, c0, c1, c3, ← exceptional_eq_native d]
  intro enc
  apply fail
  have hA : A = 1481466 := rfl
  have hW : (weight f : ℤ) = 2 * (16200 * 1481466 + 280 * ((regular f).card : ℤ) + 6200 * ((three f).card : ℤ)) +
      400 * (3 * 1481466 + 1048574 + 0) - (400 * (f.WF : ℤ) + 1) := by
    unfold weight; rw [hA]; exact weight_int_eq _ _ _ hi
  have h3 : (three f).card = count f.k 3 := rfl
  have hwY : (wY : ℤ) = 1048575 := rfl
  have hpartZ : ((count f.k 0 : ℤ) + (count f.k 1 : ℤ) + (count f.k 3 : ℤ) + ((regular f).card : ℤ) + (exceptionalCount f : ℤ)) = 2097152 := by
    exact_mod_cast part
  obtain ⟨hr1, hr2, hmg⟩ := enc
  refine ⟨?_, ?_, hmg⟩
  · have h1 : (wY * 46200 : ℤ) ≤ (weight f : ℤ) := by
      rw [hwY, hW, h3]; linarith only [hr1, hpartZ]
    exact Int.ofNat_le.mp (by push_cast; exact h1)
  · have hwf : f.WF ≤ weight f := by
      have h2 : (wY * 46195 : ℤ) ≤ (weight f : ℤ) - (f.WF : ℤ) := by
        rw [hwY, hW, h3]; linarith only [hr2, hpartZ]
      have : (f.WF : ℤ) ≤ (weight f : ℤ) := by rw [hwY] at h2; omega
      exact Int.ofNat_le.mp this
    have h2 : (wY * 46195 : ℤ) ≤ ((weight f - f.WF : ℕ) : ℤ) := by
      rw [Nat.cast_sub hwf, hwY, hW, h3]; linarith only [hr2, hpartZ]
    exact Int.ofNat_le.mp (by push_cast; exact h2)

end ProximityPrize.SubmissionBinaryLower.B6418PTH16Ext
