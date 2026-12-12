import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6416ZeroMiddle

set_option Elab.async false

/-! # Joint G-Split TotalSlots Payers (`G ≤ 24500` Reverse-Tilt and `G ≥ 27200` Positive-Tilt)
Both reuse `H16ExtendedMoments6412` (`s = 3666`, `J = 42322`) and `B6416RTNative` helpers,
staying inside the Joint `H16JointFamily6412` budget (`5299500000500000000 * q`). -/

-- ============================================================================
-- Section 1: Reverse-Tilt Joint Payer (G ≤ 24500, H ≤ 40*q)
-- ============================================================================
namespace ProximityPrize.SubmissionBinaryLower.B6416RTJoint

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
open B6416RTNative (local_8664_3666 local_8664_3665 local_11664_3666 local_11663_3665
  local_14664_3666 local_14662_3665 local_14919_3666 local_14917_3665 local_19918_3666 local_19915_3665
  source_linear_eq cofactor_linear_eq charge_gap generic_regular_capture_cleared
  primaryDepth missDepth localCost groupedLocalCost)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def priceWitness (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true, 417, 2863257398, 1343, 433, 432619, 5252021277, 3499949417 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 10164 56986 60083704035 89817000 q (1000146640 * q)
      (5299500000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

attribute [local irreducible] rankKerD localMoment

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (14664 * A + 255 * (regular f).card + 2254 * (three f).card) + 3000 * f.WF - (3000 * (3 * A + 1048574 + 24500) + 1)

def Surplus {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 1000000000 * q
  (∑ i, Fintype.card (Seeds (primaryDepth f i) 3666 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) +
    Fintype.card (TotalSlots wY (weight f - f.WF) 3665 q (T - H) 42317) <
    Fintype.card (TotalSlots wY (weight f) 3666 q T 42322) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H))

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 1000000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 148457502 - q * 3275498213864) -
    (((T : ℤ) + 1) * 3434605271624415716 - q * 97134459427730308061279)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 148400517 - q * 3273833713172) -
    (((T : ℤ) - H + 1) * 3432859917986581445 - q * 97073561247953951722985)) -
  2 * (groupedLocalCost q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 14919 3666 255 42322) * (T + 3666 * H + 1))

def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper then
      (-1762634561269192286400178:ℤ)+319365052109585665*WF+639105536729892558*n₀+381532836550595474*n₁-500641285311130460*n₃+678862500760*nₑ
    else
      (-1762551193295380109749098:ℤ)+319349475249318760*WF+639072217104746548*n₀+381513748991035734*n₁-500620804596468080*n₃+438820020460*nₑ
  else
    if upper then
      (-3525269120775807941191816:ℤ)+638730103899815813*WF+1278211072820708422*n₀+763065672719673932*n₁-1001282570121632666*n₃+1357725001520*nₑ
    else
      (-3525102384828183587889656:ℤ)+638698950179282003*WF+1278144433570416402*n₀+763027497600554452*n₁-1001241608692307906*n₃+877640040920*nₑ

theorem exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 2 * (14664 * 1481627 + 255 * (nᵣ : ℤ) + 2254 * (n₃ : ℤ)) + 3000 * WF - (3000 * (3 * 1481627 + 1048574 + 24500) + 1)) :
    exactMargin q W WF ((if upper then 40 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin, encodedMargin, groupedLocalCost, localCost, feeRows,
      local_8664_3666.1, local_8664_3666.2, local_8664_3665.1, local_8664_3665.2,
      local_11664_3666.1, local_11664_3666.2, local_11663_3665.1, local_11663_3665.2,
      local_14664_3666.1, local_14664_3666.2, local_14662_3665.1, local_14662_3665.2,
      local_14919_3666.1, local_14919_3666.2, local_14917_3665.1, local_14917_3665.2,
      local_19918_3666.1, local_19918_3666.2, local_19915_3665.1, local_19915_3665.2, part] <;>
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
      (if i ∈ s0 then localCost q T H 8664 0 else 0) +
      (if i ∈ s1 then localCost q T H 11664 1 else 0) +
      (if i ∈ s2e then localCost q T H 14664 2 else 0) +
      (if i ∈ s2r then localCost q T H 14919 2 else 0) +
      (if i ∈ s3 then localCost q T H 19918 3 else 0) := by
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
    primaryDepth f i ≤ 20173 := by
  unfold primaryDepth; have h1 : min (f.k i) 3 ≤ 3 := Nat.min_le_right _ _; split_ifs <;> omega

private theorem h_le_T_aux_r (q H : ℕ) (hH : H ≤ 40 * q) : H ≤ 1000000000 * q := by omega
private theorem room1_aux_r (q d : ℕ) (hq : q = 1 ∨ q = 2) (hd : d ≤ 20173) : q * (3666 + 2 * d) ≤ 1000000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem room2_aux_r (q H d : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hd : d ≤ 20173) : q * (3665 + 2 * d) ≤ 1000000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rt_aux_r (q : ℕ) (hq : q = 1 ∨ q = 2) : q * 42322 ≤ 1000000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rc_aux_r (q H : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) : q * 42317 ≤ 1000000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q) (kcap : ∀ i, f.k i ≤ 3)
    (sourceRoom : wY * 42322 ≤ weight f) (cofactorRoom : wY * 42317 ≤ weight f - f.WF)
    (pos : 0 < exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f)) : Surplus f := by
  let T := 1000000000 * q
  let H := mixed q f.F
  let W := weight f
  have hT : H ≤ T := h_le_T_aux_r q H height
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by norm_num [wY] : 0 < wY * 42317).trans_le cofactorRoom))
  have room1 (i : I) : q * (3666 + 2 * primaryDepth f i) ≤ T + 1 := room1_aux_r q _ hq (depth_le f i)
  have room2 (i : I) : q * (3665 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := room2_aux_r q H _ hq height ((Nat.sub_le _ _).trans (depth_le f i))
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 3666 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H)) := by
    have a := seeds_exact (primaryDepth f i) 3666 q T (room1 i)
    have b := seeds_exact (primaryDepth f i - f.k i) 3665 q (T - H) (room2 i)
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have rt : q * 42322 ≤ T + 1 := rt_aux_r q hq
  have rc : q * 42317 ≤ T - H + 1 := rc_aux_r q H hq height
  have low := (linearDimension_bounds wY W 3666 q T 42322 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 3665 q (T - H) 42317 (by decide) cofactorRoom).2
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  have budget : (linearDimension wY (W - f.WF) 3665 q (T - H) 42317 2 : ℤ) +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        (regular f).card * (feeRows 14919 3666 255 42322) * (T + 3666 * H + 1)) <
      (linearDimension wY W 3666 q T 42322 1 : ℤ) := by
    rw [local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 3665 q (T - H) 42317 2 : ℤ) + _ <
      (linearDimension 1048575 W 3666 q T 42322 1 : ℤ)
    rw [se, ce]; unfold exactMargin at pos; dsimp only [T, H, W] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  unfold Surplus; dsimp only
  change (∑ i, Fintype.card (Seeds (primaryDepth f i) 3666 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) +
    Fintype.card (TotalSlots wY (W - f.WF) 3665 q (T - H) 42317) <
    Fintype.card (TotalSlots wY W 3666 q T 42322) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H))
  rw [B6402RegularSystem.card_tests 14919 3666 255 42322 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _ + 2 * (_ - _ + (((regular f).card * (feeRows 14919 3666 255 42322 * (T + 3666 * H + 1)) : ℕ) : ℤ)) < _
  push_cast; rw [← mul_assoc ((regular f).card : ℤ)]; push_cast at budget; exact budget

def Pass {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY * 42322 ≤ weight f ∧ wY * 42317 ≤ weight f - f.WF ∧
    ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)

def Failed {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0 ≤ (-16408951975:ℤ)+3000*WF-510*(n₀+n₁+nₑ)+3998*n₃ ∧
  0 ≤ (-16403709100:ℤ)+2999*WF-510*(n₀+n₁+nₑ)+3998*n₃ ∧
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin qp upper WF n₀ n₁ n₃ nₑ)

private theorem weight_int_eq (nr n3 wf : ℕ) :
    ((2 * (14664 * 1481627 + 255 * nr + 2254 * n3) + 3000 * wf - (3000 * (3 * 1481627 + 1048574 + 24500) + 1) : ℕ) : ℤ) =
      2 * (14664 * 1481627 + 255 * (nr : ℤ) + 2254 * (n3 : ℤ)) + 3000 * (wf : ℤ) - (3000 * (3 * 1481627 + 1048574 + 24500) + 1) := by
  omega

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ) (part : n₀ + n₁ + n₃ + nr + ne = 2097152) :
    let W := 2 * (14664 * 1481627 + 255 * nr + 2254 * n₃) + 3000 * WF - (3000 * (3 * 1481627 + 1048574 + 24500) + 1)
    (wY * 42322 ≤ W ∧ wY * 42317 ≤ W - WF) ↔
      (0 ≤ (-16408951975:ℤ)+3000*(WF:ℤ)-510*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+3998*(n₃:ℤ) ∧
       0 ≤ (-16403709100:ℤ)+2999*(WF:ℤ)-510*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+3998*(n₃:ℤ)) := by
  dsimp only; change (1048575 * 42322 ≤ _ ∧ 1048575 * 42317 ≤ _) ↔ _; omega

theorem surplus_of_passes {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (kcap : ∀ i, f.k i ≤ 3) (ok : Pass f) : Surplus f := by
  classical
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    unfold exceptionalCount; omega
  have hW : (weight f : ℤ) = 2 * (14664 * 1481627 + 255 * ((regular f).card : ℤ) + 2254 * ((count f.k 3) : ℤ)) +
      3000 * (f.WF : ℤ) - (3000 * (3 * 1481627 + 1048574 + 24500) + 1) := by
    unfold weight; have hA : A = 1481627 := rfl; have h3 : (three f).card = count f.k 3 := rfl
    rw [hA, h3]; exact weight_int_eq (regular f).card (count f.k 3) f.WF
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
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 14919 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  refine ⟨fibre.1, fibre.2, ?_⟩
  simp only [primaryDepth, fibre.1, ite_eq_left h, ite_eq_right nt]; decide

private theorem tilted_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az)
    (gapHi : G_val f.WF f.k Az ≤ 24500) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      ((if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
        (if i ∈ regular f then (510 : ℤ) else 0) +
        (if i ∈ three f then (4508 : ℤ) else 0) +
        (if i ∈ Az then (20328 : ℤ) + 3000 * B6402ResidualGap.charge (f.k i) else 0) := by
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
      510 * ((regular f).card : ℤ) + 4508 * ((three f).card : ℤ) + 20328 * (Az.card : ℤ) +
        3000 * ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) := by
    rw [Nat.cast_sum]
    simp only [split, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW := weight_int_eq (regular f).card (three f).card f.WF
  change (weight f : ℤ) = _ at hW
  apply Int.ofNat_lt.mp; rw [hsum, hW]; push_cast at cg
  have hm : (1481627 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  linarith only [cg, gapHi, hm]

private theorem order_at (k r t l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (8664 + 3000 * min k 3 + r + t) k 3666 ≤ l + 2 * r) :
    (2 * 10164 : ℤ) + 2 * t + 6666 * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az)
    (wt : weightedSupportDegree Q wY + 2 * 255 * (regular f).card ≤ weight f + 3666 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 3666 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * 255 else 0))
    (gap : G_val f.WF f.k Az ≤ 24500) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (10164 : ℤ) * ((Az.card : ℤ) - A) ≤ (89817000 : ℕ) := by
  classical
  have site (i : I) :
      (2 * 10164 : ℤ) + (if i ∈ three f then (4508 : ℤ) else 0) + 6666 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 255 else 0) (if i ∈ three f then 2254 else 0)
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
  have wI : (weightedSupportDegree Q wY : ℤ) + 510 * ((regular f).card : ℤ) ≤
      2 * (14664 * 1481627 + 255 * ((regular f).card : ℤ) + 2254 * ((three f).card : ℤ)) +
      3000 * (f.WF : ℤ) - (3000 * (3 * 1481627 + 1048574 + 24500) + 1) + 3666 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower
    have hw : (wY - 1 : ℕ) = 1048574 := by decide
    rw [hw] at h hwf
    have hW := weight_int_eq (regular f).card (three f).card f.WF
    change (weight f : ℤ) = _ at hW
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 24500 := cg ▸ gap
  change _ - _ + 2 * (10164 : ℤ) * ((Az.card : ℤ) - (1481627 : ℕ)) ≤ (89817000 : ℕ)
  push_cast at sumL hG ⊢; nlinarith only [wI, sumL, hG]

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 21128)
    (wt : weightedSupportDegree Q wY + 2 * 255 * (regular f).card ≤ weight f + 3666 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 60083704035 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481627 := rfl; rw [hA] at wt; omega

theorem joint_family_or_failed {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 21128)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 24500) :
    FamilyPayment u₀ u₁ q S P Az (5299500000500000000 * q) ∨ Failed f := by
  classical
  by_cases hfail : Failed f
  · exact Or.inr hfail
  left
  have surplus : Surplus f := surplus_of_passes hq f height cap (Classical.not_not.mp hfail)
  let H := mixed q f.F; let T := 1000000000 * q
  have hT : H ≤ T := h_le_T_aux_r q H height
  let y := linePow u₀ u₁ q; let R := Fin (regular f).card
  obtain ⟨reg, mem, onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 3666 q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 3666 255 42322 (T + 3666 * H))) +
        Fintype.card (TotalSlots wY (weight f - wdeg wY f.F) 3665 q (T - H) 42317) <
      Fintype.card (TotalSlots wY (weight f) 3666 q T 42322) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H))) := by
    have tc : (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 3666 255 42322 (T + 3666 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) := by
      have eq : ∀ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 3666 255 42322 (T + 3666 * H)) =
          Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) := fun r => by rw [(facts r).2.2]
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      rw [show Fintype.card R = (regular f).card from Fintype.card_fin _]
    rw [tc, f.fw]; exact surplus
  have cover (i : I) (hi' : i ∈ regular f) : ∃ r : R, reg r = i ∧ 255 = 255 := by
    obtain ⟨r, hr⟩ := onto i hi'; exact ⟨r, hr, rfl⟩
  have marks (i : I) (hi' : missDepth f i ≠ 0) : ∃ r : R, reg r = i ∧ 255 = missDepth f i := by
    by_cases hr : i ∈ regular f
    · obtain ⟨r, hr'⟩ := onto i hr; exact ⟨r, hr', by simp only [missDepth, ite_eq_left hr]⟩
    · exact (hi' (by simp only [missDepth, ite_eq_right hr])).elim
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := generic_regular_capture_cleared
    (w := wY) (W := weight f) (WF := f.WF) (s := 3666) (q := q) (T := T) (H := H) (J := 42322)
    (by decide) (by decide) hT BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    f.k (primaryDepth f) (missDepth f) reg (fun _ => 255) (regular f) 255 cover marks
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [show Fintype.card R = (regular f).card from Fintype.card_fin _] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 1000146640 * q := by
    have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3666 height) T)
    dsimp [T] at h1; rcases hq with rfl | rfl <;> omega
  have qw : weightedSupportDegree Q wY ≤ 60083704035 := cleaned_weight hi n3 wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨d⟩ := native z hz; intro i hi'; rw [← d.fitSet]; apply d.forcedFits i; rw [d.orders]
    exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨d⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    have many : A ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
      (tilted_load f cap (Az z) many (forced z hzS) (gap z hzS))
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (10164 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 89817000 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit cap (forced z hzS) wt ordQ (gap z hzS)
  let cost := 5299500000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 10164 56986 (1000146640 * q) 60083704035 89817000
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have hroom : 2097152 * (40 * q) + cost ≤ 5299500000500000000 * q := by dsimp [cost]; omega
    exact (Nat.add_le_add_right exc _).trans hroom

theorem failed_at_native {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  classical
  have kcap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨a, b, c, e⟩ := same_counts d kcap
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    have p := d.D.n_sum_eq_N; rw [a, b, c, e] at p
    change count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 at p
    unfold exceptionalCount; omega
  rw [d.weight, a, b, e, ← exceptional_eq_native d]
  intro h; apply failed
  have hroom := (encoded_room f.WF (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) part).mpr ⟨h.1, h.2.1⟩
  have hA : A = 1481627 := rfl; have h3 : (three f).card = count f.k 3 := rfl
  refine ⟨?_, ?_, h.2.2⟩
  · unfold weight; rw [hA, h3]; exact hroom.1
  · unfold weight; rw [hA, h3]; exact hroom.2

end ProximityPrize.SubmissionBinaryLower.B6416RTJoint

-- ============================================================================
-- Section 2: Positive-Tilt Joint Payer (G ≥ 27200, H ≤ 40*q)
-- ============================================================================
namespace ProximityPrize.SubmissionBinaryLower.B6416PTJoint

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
open B6416RTNative (local_14664_3666 local_14662_3665 local_14919_3666 local_14917_3665
  local_19918_3666 local_19915_3665 source_linear_eq cofactor_linear_eq charge_gap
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
  ⟨true, 462, 4522197281, 853, 346, 432706, 5826636872, 4522427202 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 20664 56986 60272461061 99715200 q (900146640 * q)
      (5299500000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_22664_3666 : rankKerD 22664 3666 = 1739279083141 ∧ localMoment 22664 3666 = 28463429199674964 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_22664_3665 : rankKerD 22664 3665 = 1738841771860 ∧ localMoment 22664 3665 = 28455659898493060 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_18664_3666 : rankKerD 18664 3666 = 1160034413141 ∧ localMoment 18664 3666 = 15899502708202964 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_18663_3665 : rankKerD 18663 3665 = 1159617646021 ∧ localMoment 18663 3665 = 15892606509192323 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (14664 * A + 255 * (regular f).card + 9254 * (three f).card) + 4000 * (3 * A + 1048574 + 27200) - (4000 * f.WF + 1)

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  10664 + 4000 * (3 - min (f.k i) 3) + (if i ∈ regular f then 255 else 0) + (if i ∈ three f then 9254 else 0)

def Surplus {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 900000000 * q
  (∑ i, Fintype.card (Seeds (primaryDepth f i) 3666 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) +
    Fintype.card (TotalSlots wY (weight f - f.WF) 3665 q (T - H) 42317) <
    Fintype.card (TotalSlots wY (weight f) 3666 q T 42322) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H))

def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost q T H 22664 0 +
  (n₁ : ℤ) * localCost q T H 18664 1 +
  (nₑ : ℤ) * localCost q T H 14664 2 +
  (nᵣ : ℤ) * localCost q T H 14919 2 +
  (n₃ : ℤ) * localCost q T H 19918 3

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 900000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 148457502 - q * 3275498213864) -
    (((T : ℤ) + 1) * 3434605271624415716 - q * 97134459427730308061279)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 148400517 - q * 3273833713172) -
    (((T : ℤ) - H + 1) * 3432859917986581445 - q * 97073561247953951722985)) -
  2 * (groupedLocalCost q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 14919 3666 255 42322) * (T + 3666 * H + 1))

def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper then
      (395318228563805373504822:ℤ)-71605900629225335*WF-122016171190239442*n₀-84992089623426526*n₁+267492342166491540*n₃+678862500760*nₑ
    else
      (395200917935400354080902:ℤ)-71585119362827240*WF-121943534680975452*n₀-84959998802971266*n₁+267440106627823920*n₃+438820020460*nₑ
  else
    if upper then
      (790636456688487280893184:ℤ)-143211801178911187*WF-244032342244991578*n₀-169984179152454068*n₁+534984684035821334*n₃+1357725001520*nₑ
    else
      (790401835431677242045344:ℤ)-143170238646114997*WF-243887069226463598*n₀-169919997511543548*n₁+534880212958486094*n₃+877640040920*nₑ

theorem exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 2 * (14664 * 1481627 + 255 * (nᵣ : ℤ) + 9254 * (n₃ : ℤ)) + 4000 * (3 * 1481627 + 1048574 + 27200) - (4000 * WF + 1)) :
    exactMargin q W WF ((if upper then 40 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin, encodedMargin, groupedLocalCost, localCost, feeRows,
      local_22664_3666.1, local_22664_3666.2, local_22664_3665.1, local_22664_3665.2,
      local_18664_3666.1, local_18664_3666.2, local_18663_3665.1, local_18663_3665.2,
      local_14664_3666.1, local_14664_3666.2, local_14662_3665.1, local_14662_3665.2,
      local_14919_3666.1, local_14919_3666.2, local_14917_3665.1, local_14917_3665.2,
      local_19918_3666.1, local_19918_3666.2, local_19915_3665.1, local_19915_3665.2, part] <;>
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
      (if i ∈ s0 then localCost q T H 22664 0 else 0) +
      (if i ∈ s1 then localCost q T H 18664 1 else 0) +
      (if i ∈ s2e then localCost q T H 14664 2 else 0) +
      (if i ∈ s2r then localCost q T H 14919 2 else 0) +
      (if i ∈ s3 then localCost q T H 19918 3 else 0) := by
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
    primaryDepth f i ≤ 32173 := by
  unfold primaryDepth; split_ifs <;> omega

private theorem h_le_T_aux_p (q H : ℕ) (hH : H ≤ 40 * q) : H ≤ 900000000 * q := by omega
private theorem room1_aux_p (q d : ℕ) (hq : q = 1 ∨ q = 2) (hd : d ≤ 32173) : q * (3666 + 2 * d) ≤ 900000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem room2_aux_p (q H d : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hd : d ≤ 32173) : q * (3665 + 2 * d) ≤ 900000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rt_aux_p (q : ℕ) (hq : q = 1 ∨ q = 2) : q * 42322 ≤ 900000000 * q + 1 := by rcases hq with rfl | rfl <;> omega
private theorem rc_aux_p (q H : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) : q * 42317 ≤ 900000000 * q - H + 1 := by rcases hq with rfl | rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q) (kcap : ∀ i, f.k i ≤ 3)
    (sourceRoom : wY * 42322 ≤ weight f) (cofactorRoom : wY * 42317 ≤ weight f - f.WF)
    (pos : 0 < exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f)) : Surplus f := by
  let T := 900000000 * q
  let H := mixed q f.F
  let W := weight f
  have hT : H ≤ T := h_le_T_aux_p q H height
  have hW : f.WF ≤ W := Nat.le_of_lt (Nat.lt_of_sub_pos ((by norm_num [wY] : 0 < wY * 42317).trans_le cofactorRoom))
  have room1 (i : I) : q * (3666 + 2 * primaryDepth f i) ≤ T + 1 := room1_aux_p q _ hq (depth_le f i)
  have room2 (i : I) : q * (3665 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := room2_aux_p q H _ hq height ((Nat.sub_le _ _).trans (depth_le f i))
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 3666 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H)) := by
    have a := seeds_exact (primaryDepth f i) 3666 q T (room1 i)
    have b := seeds_exact (primaryDepth f i - f.k i) 3665 q (T - H) (room2 i)
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have rt : q * 42322 ≤ T + 1 := rt_aux_p q hq
  have rc : q * 42317 ≤ T - H + 1 := rc_aux_p q H hq height
  have low := (linearDimension_bounds wY W 3666 q T 42322 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 3665 q (T - H) 42317 (by decide) cofactorRoom).2
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  have budget : (linearDimension wY (W - f.WF) 3665 q (T - H) 42317 2 : ℤ) +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        (regular f).card * (feeRows 14919 3666 255 42322) * (T + 3666 * H + 1)) <
      (linearDimension wY W 3666 q T 42322 1 : ℤ) := by
    rw [local_cost_grouped f T H kcap]
    change (linearDimension 1048575 (W - f.WF) 3665 q (T - H) 42317 2 : ℤ) + _ <
      (linearDimension 1048575 W 3666 q T 42322 1 : ℤ)
    rw [se, ce]; unfold exactMargin at pos; dsimp only [T, H, W] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  unfold Surplus; dsimp only
  change (∑ i, Fintype.card (Seeds (primaryDepth f i) 3666 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) +
    Fintype.card (TotalSlots wY (W - f.WF) 3665 q (T - H) 42317) <
    Fintype.card (TotalSlots wY W 3666 q T 42322) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H))
  rw [B6402RegularSystem.card_tests 14919 3666 255 42322 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _ + 2 * (_ - _ + (((regular f).card * (feeRows 14919 3666 255 42322 * (T + 3666 * H + 1)) : ℕ) : ℤ)) < _
  push_cast; rw [← mul_assoc ((regular f).card : ℤ)]; push_cast at budget; exact budget

def Pass {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  wY * 42322 ≤ weight f ∧ wY * 42317 ≤ weight f - f.WF ∧
    ∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool,
      0 < encodedMargin qp upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)

def Failed {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop := ¬Pass f

def EncodedPass (WF n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0 ≤ (22227533025:ℤ)-4000*WF-510*(n₀+n₁+nₑ)+17998*n₃ ∧
  0 ≤ (22232775900:ℤ)-4001*WF-510*(n₀+n₁+nₑ)+17998*n₃ ∧
  (∀ qp : ℕ, qp = 1 ∨ qp = 2 → ∀ upper : Bool, 0 < encodedMargin qp upper WF n₀ n₁ n₃ nₑ)

private theorem weight_int_eq (nr n3 wf : ℕ) (hi : wf ≤ 5540540) :
    ((2 * (14664 * 1481627 + 255 * nr + 9254 * n3) + 4000 * (3 * 1481627 + 1048574 + 27200) - (4000 * wf + 1) : ℕ) : ℤ) =
      2 * (14664 * 1481627 + 255 * (nr : ℤ) + 9254 * (n3 : ℤ)) + 4000 * (3 * 1481627 + 1048574 + 27200) - (4000 * (wf : ℤ) + 1) := by
  omega

private theorem encoded_room (WF n₀ n₁ n₃ nr ne : ℕ) (hi : WF ≤ 5540540) (part : n₀ + n₁ + n₃ + nr + ne = 2097152) :
    let W := 2 * (14664 * 1481627 + 255 * nr + 9254 * n₃) + 4000 * (3 * 1481627 + 1048574 + 27200) - (4000 * WF + 1)
    (wY * 42322 ≤ W ∧ wY * 42317 ≤ W - WF) ↔
      (0 ≤ (22227533025:ℤ)-4000*(WF:ℤ)-510*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+17998*(n₃:ℤ) ∧
       0 ≤ (22232775900:ℤ)-4001*(WF:ℤ)-510*((n₀:ℤ)+(n₁:ℤ)+(ne:ℤ))+17998*(n₃:ℤ)) := by
  dsimp only; change (1048575 * 42322 ≤ _ ∧ 1048575 * 42317 ≤ _) ↔ _; omega

theorem surplus_of_passes {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (ok : Pass f) : Surplus f := by
  classical
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card
    intro i hi'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi').2.1⟩
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    unfold exceptionalCount; omega
  have hW : (weight f : ℤ) = 2 * (14664 * 1481627 + 255 * ((regular f).card : ℤ) + 9254 * ((count f.k 3) : ℤ)) +
      4000 * (3 * 1481627 + 1048574 + 27200) - (4000 * (f.WF : ℤ) + 1) := by
    unfold weight; have hA : A = 1481627 := rfl; have h3 : (three f).card = count f.k 3 := rfl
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
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 14919 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  refine ⟨fibre.1, fibre.2, ?_⟩
  simp only [primaryDepth, fibre.1, ite_eq_left h, ite_eq_right nt]; decide

private theorem tilted_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 27200 ≤ G_val f.WF f.k Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      ((if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
        (if i ∈ regular f then (510 : ℤ) else 0) +
        (if i ∈ three f then (18508 : ℤ) else 0) +
        (if i ∈ Az then (41328 : ℤ) - 4000 * B6402ResidualGap.charge (f.k i) else 0) := by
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
      510 * ((regular f).card : ℤ) + 18508 * ((three f).card : ℤ) + 41328 * (Az.card : ℤ) -
        4000 * ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) := by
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
  have hm : (1481627 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  linarith only [cg, gapLo, hm]

private theorem order_at (k r t l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (10664 + 4000 * (3 - min k 3) + r + t) k 3666 ≤ l + 2 * r) :
    (2 * 20664 : ℤ) + 2 * t - 334 * (2 * (k : ℤ) - 1) ≤ l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (forced : three f ⊆ Az)
    (wt : weightedSupportDegree Q wY + 2 * 255 * (regular f).card ≤ weight f + 3666 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 3666 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * 255 else 0))
    (gap : 27200 ≤ G_val f.WF f.k Az) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (20664 : ℤ) * ((Az.card : ℤ) - A) ≤ (99715200 : ℕ) := by
  classical
  have site (i : I) :
      (2 * 20664 : ℤ) + (if i ∈ three f then (18508 : ℤ) else 0) - 334 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 255 else 0) (if i ∈ three f then 9254 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 510 * ((regular f).card : ℤ) ≤
      2 * (14664 * 1481627 + 255 * ((regular f).card : ℤ) + 9254 * ((three f).card : ℤ)) +
      4000 * (3 * 1481627 + 1048574 + 27200) - (4000 * (f.WF : ℤ) + 1) + 3666 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower
    have hw : (wY - 1 : ℕ) = 1048574 := by decide
    rw [hw] at h hwf
    have hW := weight_int_eq (regular f).card (three f).card f.WF hi
    change (weight f : ℤ) = _ at hW
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hG : 27200 ≤ (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) := cg ▸ gap
  change _ - _ + 2 * (20664 : ℤ) * ((Az.card : ℤ) - (1481627 : ℕ)) ≤ (99715200 : ℕ)
  push_cast at sumL hG ⊢; nlinarith only [wI, sumL, hG]

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (lo : 5420001 ≤ f.WF) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 21128)
    (wt : weightedSupportDegree Q wY + 2 * 255 * (regular f).card ≤ weight f + 3666 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 60272461061 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481627 := rfl; rw [hA] at wt; omega

theorem joint_family_or_failed {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 40 * q)
    (cap : ∀ i, f.k i ≤ 3) (lo : 5420001 ≤ f.WF) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 21128)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, 27200 ≤ G_val f.WF f.k (Az z)) :
    FamilyPayment u₀ u₁ q S P Az (5299500000500000000 * q) ∨ Failed f := by
  classical
  by_cases hfail : Failed f
  · exact Or.inr hfail
  left
  have surplus : Surplus f := surplus_of_passes hq f height cap hi (Classical.not_not.mp hfail)
  let H := mixed q f.F; let T := 900000000 * q
  have hT : H ≤ T := h_le_T_aux_p q H height
  let y := linePow u₀ u₁ q; let R := Fin (regular f).card
  obtain ⟨reg, mem, onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 3666 q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 3666 255 42322 (T + 3666 * H))) +
        Fintype.card (TotalSlots wY (weight f - wdeg wY f.F) 3665 q (T - H) 42317) <
      Fintype.card (TotalSlots wY (weight f) 3666 q T 42322) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 3665 q (T - H))) := by
    have tc : (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 3666 255 42322 (T + 3666 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) := by
      have eq : ∀ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) 3666 255 42322 (T + 3666 * H)) =
          Fintype.card (B6402RegularSystem.Tests 14919 3666 255 42322 (T + 3666 * H)) := fun r => by rw [(facts r).2.2]
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      rw [show Fintype.card R = (regular f).card from Fintype.card_fin _]
    rw [tc, f.fw]; exact surplus
  have cover (i : I) (hi' : i ∈ regular f) : ∃ r : R, reg r = i ∧ 255 = 255 := by
    obtain ⟨r, hr⟩ := onto i hi'; exact ⟨r, hr, rfl⟩
  have marks (i : I) (hi' : missDepth f i ≠ 0) : ∃ r : R, reg r = i ∧ 255 = missDepth f i := by
    by_cases hr : i ∈ regular f
    · obtain ⟨r, hr'⟩ := onto i hr; exact ⟨r, hr', by simp only [missDepth, ite_eq_left hr]⟩
    · exact (hi' (by simp only [missDepth, ite_eq_right hr])).elim
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := generic_regular_capture_cleared
    (w := wY) (W := weight f) (WF := f.WF) (s := 3666) (q := q) (T := T) (H := H) (J := 42322)
    (by decide) (by decide) hT BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    f.k (primaryDepth f) (missDepth f) reg (fun _ => 255) (regular f) 255 cover marks
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [show Fintype.card R = (regular f).card from Fintype.card_fin _] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 900146640 * q := by
    have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3666 height) T)
    dsimp [T] at h1; rcases hq with rfl | rfl <;> omega
  have qw : weightedSupportDegree Q wY ≤ 60272461061 := cleaned_weight lo hi n3 wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨d⟩ := native z hz; intro i hi'; rw [← d.fitSet]; apply d.forcedFits i; rw [d.orders]
    exact (Finset.mem_filter.mp hi').2
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨d⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← d.message, ← d.contact]; unfold B6407Table4Common.KerD45Data.F; exact d.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← d.fitSet, d.fullFits, d.message, d.received]
    have many : A ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
      (tilted_load f cap hi (Az z) many (forced z hzS) (gap z hzS))
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (20664 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 99715200 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit cap hi (forced z hzS) wt ordQ (gap z hzS)
  let cost := 5299500000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 20664 56986 (900146640 * q) 60272461061 99715200
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one]
    have hroom : 2097152 * (40 * q) + cost ≤ 5299500000500000000 * q := by dsimp [cost]; omega
    exact (Nat.add_le_add_right exc _).trans hroom

theorem failed_at_native {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (failed : Failed f) :
    ¬EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (nativeExceptional d.D) := by
  classical
  have kcap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have hi : f.WF ≤ 5540540 := d.weight ▸ low.degreeHi
  obtain ⟨a, b, c, e⟩ := same_counts d kcap
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card
    intro i hi'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi').2.1⟩
  have part : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 := by
    have p := d.D.n_sum_eq_N; rw [a, b, c, e] at p
    change count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 at p
    unfold exceptionalCount; omega
  rw [d.weight, a, b, e, ← exceptional_eq_native d]
  intro h; apply failed
  have hroom := (encoded_room f.WF (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (exceptionalCount f) hi part).mpr ⟨h.1, h.2.1⟩
  have hA : A = 1481627 := rfl; have h3 : (three f).card = count f.k 3 := rfl
  refine ⟨?_, ?_, h.2.2⟩
  · unfold weight; rw [hA, h3]; exact hroom.1
  · unfold weight; rw [hA, h3]; exact hroom.2

end ProximityPrize.SubmissionBinaryLower.B6416PTJoint
