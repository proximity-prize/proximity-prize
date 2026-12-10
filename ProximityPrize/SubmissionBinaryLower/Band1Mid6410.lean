import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410Band1Mid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6407GateOrdinary (count)
open B6410Band1b (localCost)
open B6410Band1Moments (source_moments cofactor_moments)
open B6407MixedTotal (regular three interpolate)
open B6410HybridP64 (A)
open B6407HybridP64 (linePow BadOn6407)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- Tilted + regular-boosted weight for the Band 1 middle strip `WF ∈ [5465082, 5515870]`.
Uses `(m, s, d, br, J) = (3000, 700, 520, 100, 8680)`, reusing the proved `(700, 8680)` moments. -/
noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  7560 * A + 200 * (regular f).card + 520 * (1048574 + 20972) - 520 * f.WF - 1

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  2480 + 520 * (3 - min (f.k i) 3) + (if i ∈ regular f then 100 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 100 else 0

def Surplus {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 100000000 * q
  (∑ i, Fintype.card (Seeds (primaryDepth f i) 700 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 3100 700 100 8680 (T + 700 * H)) +
    Fintype.card (TotalSlots wY (weight f - f.WF) 699 q (T - H) 8675) <
    Fintype.card (TotalSlots wY (weight f) 700 q T 8680) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 699 q (T - H))

private theorem local_4040_700 : rankKerD 4040 700 = 10502063370 ∧ localMoment 4040 700 = 30804601178295 := by decide +kernel
private theorem local_4040_699 : rankKerD 4040 699 = 10488321080 ∧ localMoment 4040 699 = 30760581921755 := by decide +kernel
private theorem local_3520_700 : rankKerD 3520 700 = 7875475510 ∧ localMoment 3520 700 = 20378672687135 := by decide +kernel
private theorem local_3519_699 : rankKerD 3519 699 = 7860621110 ∧ localMoment 3519 699 = 20332207675145 := by decide +kernel
private theorem local_3000_700 : rankKerD 3000 700 = 5627718050 ∧ localMoment 3000 700 = 12619710211975 := by decide +kernel
private theorem local_2998_699 : rankKerD 2998 699 = 5612667099 ∧ localMoment 2998 699 = 12576485487977 := by decide +kernel
private theorem local_3100_700 : rankKerD 3100 700 = 6030558100 ∧ localMoment 3100 700 = 13923131700275 := by decide +kernel
private theorem local_3098_699 : rankKerD 3098 699 = 6014687249 ∧ localMoment 3098 699 = 13876340019277 := by decide +kernel
private theorem local_2480_700 : rankKerD 2480 700 = 3758790990 ∧ localMoment 2480 700 = 7133730136815 := by decide +kernel
private theorem local_2477_699 : rankKerD 2477 699 = 3744459047 ∧ localMoment 2477 699 = 7097720070973 := by decide +kernel

attribute [local irreducible] rankKerD localMoment

def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * localCost q T H 4040 0 +
  (n₁ : ℤ) * localCost q T H 3520 1 +
  (nₑ : ℤ) * localCost q T H 3000 2 +
  (nᵣ : ℤ) * localCost q T H 3100 2 +
  (n₃ : ℤ) * localCost q T H 2480 3

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 100000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 5836041 - q * 26334673890) -
    (((T : ℤ) + 1) * 27613878661694850 - q * 160126753795103198775)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 5824562 - q * 26266891344) -
    (((T : ℤ) - H + 1) * 27542803585327462 - q * 159622071371246068219)) -
  2 * (groupedLocalCost q T H n₀ n₁ n₃ nᵣ nₑ +
    nᵣ * (feeRows 3100 700 100 8680) * (T + 700 * H + 1))

def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      79964338853583842058 - 14457993095952 * WF + 261691949377296 * n₀ +
        39301115663676 * n₁ + 143812768436924 * n₃ + 6914234700 * nₑ
    else
      81702735638941519462 - 14764487372954 * WF + 260716998391034 * n₀ +
        38856960071354 * n₁ + 144200077581328 * n₃ + 16845352600 * nₑ
  else
    if upper = false then
      159928676907138167570 - 28915986047386 * WF + 523383896137270 * n₀ +
        78602230934250 * n₁ + 287625535435832 * n₃ + 13828469400 * nₑ
    else
      163405470477853522378 - 29528974601390 * WF + 521433994164746 * n₀ +
        77713919749606 * n₁ + 288400153724640 * n₃ + 33690705200 * nₑ

theorem exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (hW : W = 7560 * 1482108 + 200 * (nᵣ : ℤ) + 520 * (1048574 + 20972) - 520 * WF - 1) :
    exactMargin q W WF ((if upper then 106 else 5) * q) n₀ n₁ n₃ nᵣ nₑ =
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [hW]
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [exactMargin, encodedMargin, groupedLocalCost, localCost, feeRows,
      local_4040_700.1, local_4040_700.2, local_4040_699.1, local_4040_699.2,
      local_3520_700.1, local_3520_700.2, local_3519_699.1, local_3519_699.2,
      local_3000_700.1, local_3000_700.2, local_2998_699.1, local_2998_699.2,
      local_3100_700.1, local_3100_700.2, local_3098_699.1, local_3098_699.2,
      local_2480_700.1, local_2480_700.2, local_2477_699.1, local_2477_699.2, part] <;>
    ring

private theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (lo : 5 * q ≤ H) (hi : H ≤ 106 * q)
    (p : 0 < exactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ)
    (p' : 0 < exactMargin q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (101 * (q : ℤ)) * exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((106 * (q : ℤ)) - H) * exactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ +
      ((H : ℤ) - 5 * q) * exactMargin q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold exactMargin groupedLocalCost localCost
    push_cast; ring
  by_contra! n
  have left : 101 * (q : ℤ) * exactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0 ≤ (H : ℤ) - 5 * q := by omega
  have hip : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) - 5 * q ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have a0 := mul_pos a p'
    have a1 := mul_nonneg hip p.le
    omega
  · have a0 := mul_pos a p
    have a1 := mul_nonneg lop p'.le
    omega

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3)
    (nₑ_eq : (B6407LabelAlphabet.exceptions f).card = (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f).card) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card := by
  classical
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost q T H (primaryDepth f i) (f.k i) =
      (if i ∈ s0 then localCost q T H 4040 0 else 0) +
      (if i ∈ s1 then localCost q T H 3520 1 else 0) +
      (if i ∈ s2e then localCost q T H 3000 2 else 0) +
      (if i ∈ s2r then localCost q T H 3100 2 else 0) +
      (if i ∈ s3 then localCost q T H 2480 3 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    interval_cases hki : f.k i
    · have nr := notreg (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, primaryDepth]
    · have nr := notreg (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, primaryDepth]
    · by_cases hr : i ∈ regular f
      · simp [s0, s1, s2e, s2r, s3, hki, hr, primaryDepth]
      · simp [s0, s1, s2e, s2r, s3, hki, hr, primaryDepth]
    · have nr := notreg (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, primaryDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold groupedLocalCost count
  rw [nₑ_eq]

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J → ℕ) :
    (∑ i : J, ((f i : ℤ) - (g i : ℤ))) = (((∑ i : J, f i) : ℕ) : ℤ) - (((∑ i : J, g i) : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv ≤ 2 * V) (hi : 2 * C ≤ lc)
    (b : (lc : ℤ) + 2 * ((P : ℤ) - A + R) < lv) : P + R + C < V + A := by omega

private theorem source_linear_eq (W q T : ℕ) (h : 1048575 * 8680 ≤ W) (r : q * 8680 ≤ T + 1) :
    (linearDimension 1048575 W 700 q T 8680 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 5836041 - q * 26334673890) -
        (((T : ℤ) + 1) * 27613878661694850 - q * 160126753795103198775) := by
  have ss := dimension_eq_moments 1048575 W 700 q T 8680 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [source_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8675 ≤ W - WF) (r : q * 8675 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 699 q (T - H) 8675 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 5824562 - q * 26266891344) -
        (((T : ℤ) - H + 1) * 27542803585327462 - q * 159622071371246068219) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 699 q (T - H) 8675 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [cofactor_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem band1mid_rc_aux (q H : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 106 * q) :
    q * 8675 ≤ 100000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem band1mid_room1_aux (q d : ℕ) (hq : q = 1 ∨ q = 2) (hd : d ≤ 4140) :
    q * (700 + 2 * d) ≤ 100000000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem band1mid_room2_aux (q H d : ℕ) (hq : q = 1 ∨ q = 2) (hH : H ≤ 106 * q) (hd : d ≤ 4140) :
    q * (699 + 2 * d) ≤ 100000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem band1mid_depth_aux (d e : ℕ) (hd : d ≤ 3) (he : e ≤ 100) :
    2480 + 520 * d + e ≤ 4140 := by omega

private theorem surplus_of_exact_margin {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (nₑ_eq : (B6407LabelAlphabet.exceptions f).card = (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f).card)
    (sourceRoom : wY * 8680 ≤ weight f) (cofactorRoom : wY * 8675 ≤ weight f - f.WF)
    (pos : 0 < exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card) : Surplus f := by
  let T := 100000000 * q
  let H := mixed q f.F
  let W := weight f
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF ≤ W :=
    Nat.le_of_lt (Nat.lt_of_sub_pos ((by decide : 0 < wY * 8675).trans_le cofactorRoom))
  have depth (i : I) : primaryDepth f i ≤ 4140 := by
    unfold primaryDepth
    exact band1mid_depth_aux (3 - min (f.k i) 3) (if i ∈ regular f then 100 else 0)
      (Nat.sub_le 3 _) (by split_ifs <;> decide)
  have room1 (i : I) : q * (700 + 2 * primaryDepth f i) ≤ T + 1 :=
    band1mid_room1_aux q (primaryDepth f i) hq (depth i)
  have room2 (i : I) : q * (699 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 :=
    band1mid_room2_aux q H (primaryDepth f i - f.k i) hq height ((Nat.sub_le _ _).trans (depth i))
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 700 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 699 q (T - H)) := by
    have a := seeds_exact (primaryDepth f i) 700 q T (room1 i)
    have b := seeds_exact (primaryDepth f i - f.k i) 699 q (T - H) (room2 i)
    unfold localCost
    zify [hT] at a b
    linarith only [a, b]
  have rt : q * 8680 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
  have rc : q * 8675 ≤ T - H + 1 := band1mid_rc_aux q H hq height
  have low := (linearDimension_bounds wY W 700 q T 8680 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (W - f.WF) 699 q (T - H) 8675 (by decide) cofactorRoom).2
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  have budget : (linearDimension wY (W - f.WF) 699 q (T - H) 8675 2 : ℤ) +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        (regular f).card * (feeRows 3100 700 100 8680) * (T + 700 * H + 1)) <
      (linearDimension wY W 700 q T 8680 1 : ℤ) := by
    rw [local_cost_grouped f T H kcap nₑ_eq]
    change (linearDimension 1048575 (W - f.WF) 699 q (T - H) 8675 2 : ℤ) + _ <
      (linearDimension 1048575 W 700 q T 8680 1 : ℤ)
    rw [se, ce]
    unfold exactMargin at pos
    dsimp only [T, H, W] at pos ⊢
    linarith only [pos]
  simp only [local_eq] at budget
  rw [sum_int_sub] at budget
  unfold Surplus
  dsimp only
  change (∑ i, Fintype.card (Seeds (primaryDepth f i) 700 q T)) +
    (regular f).card * Fintype.card (B6402RegularSystem.Tests 3100 700 100 8680 (T + 700 * H)) +
    Fintype.card (TotalSlots wY (W - f.WF) 699 q (T - H) 8675) <
    Fintype.card (TotalSlots wY W 700 q T 8680) +
    ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 699 q (T - H))
  rw [B6402RegularSystem.card_tests 3100 700 100 8680 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _ + 2 * (_ - _ + (((regular f).card * (feeRows 3100 700 100 8680 * (T + 700 * H + 1)) : ℕ) : ℤ)) < _
  push_cast
  rw [← mul_assoc ((regular f).card : ℤ)]
  push_cast at budget
  exact budget

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi
  exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 3100 := by
  have fibre := (Finset.mem_filter.mp h).2
  refine ⟨fibre.1, fibre.2, ?_⟩
  simp only [primaryDepth, fibre.1, ite_eq_left h]
  decide

private theorem weight_int_aux (nr wf : ℕ) (hi : wf ≤ 5515870) :
    ((7560 * 1482108 + 200 * nr + 520 * (1048574 + 20972) - 520 * wf - 1 : ℕ) : ℤ) =
      7560 * 1482108 + 200 * (nr : ℤ) + 520 * (1048574 + 20972) - 520 * (wf : ℤ) - 1 := by
  omega

private theorem band1mid_rooms_aux (nr wf : ℕ) (hreg : 1100000 ≤ nr) (hi : wf ≤ 5515870) :
    1048575 * 8680 ≤ 7560 * 1482108 + 200 * nr + 520 * (1048574 + 20972) - 520 * wf - 1 ∧
    1048575 * 8675 ≤ 7560 * 1482108 + 200 * nr + 520 * (1048574 + 20972) - 520 * wf - 1 - wf := by
  omega

private theorem band1mid_reg_lo_aux (wf c0 c1 c2 c3 n0 n1 n2 n3 nr ne : ℕ)
    (lo : 5465082 ≤ wf) (hN : n0 + n1 + n2 + n3 = 2097152) (hcard : nr + ne = n2)
    (le1 : c1 ≤ n1) (le2 : c2 ≤ n2) (le3 : c3 ≤ n3) (hch_low : ne + 3 * n3 ≤ 40659)
    (hgHi : (wf : ℤ) - 1048574 - (-(c0 : ℤ) + c1 + 3 * c2 + 5 * c3) ≤ 26999) :
    n0 + n1 + n3 + nr + ne = 2097152 ∧ 1100000 ≤ nr := by
  omega

private theorem tilted_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5515870)
    (Az : Finset I) (many : A ≤ Az.card) (gapLo : 20972 ≤ G_val f.WF f.k Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      ((if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
        (if i ∈ regular f then (200 : ℤ) else 0) +
        (if i ∈ Az then (7560 : ℤ) - 520 * B6402ResidualGap.charge (f.k i) else 0) := by
    have hk := kcap i
    by_cases hA : i ∈ Az
    · by_cases hR : i ∈ regular f
      · interval_cases hki : f.k i <;>
          simp [hA, hR, primaryDepth, B6402ResidualGap.charge, hki]
      · interval_cases hki : f.k i <;>
          simp [hA, hR, primaryDepth, B6402ResidualGap.charge, hki]
    · by_cases hR : i ∈ regular f <;> simp [hA, hR, missDepth]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i : ℕ) : ℤ) =
      200 * ((regular f).card : ℤ) + 7560 * (Az.card : ℤ) -
        520 * ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) := by
    rw [Nat.cast_sum]
    simp only [split, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6410Band1b.charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW : (weight f : ℤ) = 7560 * (A : ℤ) + 200 * ((regular f).card : ℤ) +
      520 * (1048574 + 20972) - 520 * (f.WF : ℤ) - 1 :=
    weight_int_aux (regular f).card f.WF hi
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  push_cast at cg
  have hm : (A : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  linarith only [cg, gapLo, hm]

private theorem tests_const {R : Type} [Fintype R] (p : R → ℕ) (s J T : ℕ)
    (hp : ∀ r, p r = 3100) :
    (∑ r : R, Fintype.card (B6402RegularSystem.Tests (p r) s 100 J T)) =
      Fintype.card R * Fintype.card (B6402RegularSystem.Tests 3100 s 100 J T) := by
  have eq : ∀ r : R, Fintype.card (B6402RegularSystem.Tests (p r) s 100 J T) =
      Fintype.card (B6402RegularSystem.Tests 3100 s 100 J T) := by
    intro r
    rw [hp r]
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

private theorem generic_regular_capture_cleared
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

private theorem model_equation_cleared {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (s J s' J' T H : ℕ) (hs : 1 ≤ s) (hs' : s - 1 = s') (hJ' : J - 5 = J')
    (hT : H ≤ T) (height : mixed q f.F ≤ H)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5515870)
    (surplus : (∑ i, Fintype.card (Seeds (primaryDepth f i) s q T)) +
      (regular f).card * Fintype.card (B6402RegularSystem.Tests 3100 s 100 J (T + s * H)) +
      Fintype.card (TotalSlots wY (weight f - f.WF) s' q (T - mixed q f.F) J') <
      Fintype.card (TotalSlots wY (weight f) s q T J) +
      ∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) s' q (T - H))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
      E.card ≤ 2097152 * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q wY + 2 * 100 * (regular f).card ≤ weight f + s * (f.WF - (wY - 1)) ∧
      (∀ i, resultantOrder (primaryDepth f i) (f.k i) s ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * 100 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I), z ∉ E →
        P.natDegree ≤ wY → evalContact (evalZContact f.F z) P = 0 →
        (∀ i, i ∈ Az ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
        A ≤ Az.card → 20972 ≤ G_val f.WF f.k Az →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg, mem, onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) s q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) s 100 J (T + s * H))) +
        Fintype.card (TotalSlots wY (weight f - wdeg wY f.F) (s - 1) q (T - mixed q f.F) (J - 5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) (s - 1) q (T - H))) := by
    have tc := tests_const (fun r : R => primaryDepth f (reg r)) s J (T + s * H) (fun r => (facts r).2.2)
    rw [tc, show Fintype.card R = (regular f).card from Fintype.card_fin _, f.fw, hs', hJ']
    exact surplus
  have cover (i : I) (h : i ∈ regular f) : ∃ r : R, reg r = i ∧ 100 = 100 := by
    obtain ⟨r, hr⟩ := onto i h; exact ⟨r, hr, rfl⟩
  have marks (i : I) (h : missDepth f i ≠ 0) :
      ∃ r : R, reg r = i ∧ 100 = missDepth f i := by
    by_cases hr : i ∈ regular f
    · obtain ⟨r, hr'⟩ := onto i hr
      exact ⟨r, hr', by simp only [missDepth, ite_eq_left hr]⟩
    · exact (h (by simp only [missDepth, ite_eq_right hr])).elim
  obtain ⟨Q, E, qn, qd, ec, zd, wt, ordQ, cap⟩ := generic_regular_capture_cleared
    (w := wY) (W := weight f) (WF := f.WF) (s := s) (q := q) (T := T) (H := H) (J := J)
    (by decide) hs hT BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    f.k (primaryDepth f) (missDepth f) reg (fun _ => 100) (regular f) 100 cover marks
    f.fc f.F f.eq height f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have rcard : (regular f).card ≤ 2097152 := (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  rw [show Fintype.card R = (regular f).card from Fintype.card_fin _] at ec
  refine ⟨Q, E, qn, qd, ec.trans (Nat.mul_le_mul_right H rcard), zd, wt, ordQ, ?_⟩
  intro z P Az safe pd onF fit many gapLo
  exact cap z safe P Az pd onF fit (tilted_load f kcap hi Az many gapLo)

private theorem zcap_aux (q d : ℕ) (hq : q = 1 ∨ q = 2)
    (h : d ≤ 100000000 * q + 700 * (106 * q)) : d ≤ 100074200 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem capturing_equation_cleared {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (hi : f.WF ≤ 5515870) (surplus : Surplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 11480 ∧
      E.card ≤ 2097152 * (106 * q) ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 100074200 * q) ∧
      weightedSupportDegree Q wY + 200 * (regular f).card ≤ weight f + 700 * (f.WF - (wY - 1)) ∧
      (∀ i, resultantOrder (primaryDepth f i) (f.k i) 700 ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 200 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I), z ∉ E →
        P.natDegree ≤ wY → evalContact (evalZContact f.F z) P = 0 →
        (∀ i, i ∈ Az ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
        A ≤ Az.card → 20972 ≤ G_val f.WF f.k Az →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  let H := mixed q f.F
  let T := 100000000 * q
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨Q, E, qn, qd, ec, zd, wt, ordQ, cap⟩ :=
    model_equation_cleared f 700 8680 699 8675 T H (by decide) rfl rfl hT le_rfl kcap hi surplus
  refine ⟨Q, E, qn, qd, ec.trans (Nat.mul_le_mul_left _ height), ?_, ?_, ?_, cap⟩
  · intro j a
    exact zcap_aux q _ hq ((zd j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 700 height) T))
  · simpa only [show 2 * 100 = 200 by decide] using wt
  · intro i; simpa only [show 2 * 100 = 200 by decide] using ordQ i

private theorem order_at_tilted (k : ℕ) (r l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (2480 + 520 * (3 - min k 3) + r) k 700 ≤ l + 2 * r) :
    (7560 : ℤ) + 180 * B6402ResidualGap.charge k ≤ l := by
  interval_cases k <;> simp [resultantOrder, B6402ResidualGap.charge] at eq ⊢ <;> omega

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5515870)
    (wt : weightedSupportDegree Q wY + 200 * (regular f).card ≤ weight f + 700 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 700 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 200 else 0))
    (gapHi : G_val f.WF f.k Az ≤ 26999) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3780 : ℤ) * ((Az.card : ℤ) - A) ≤ 15765260 := by
  have site (i : I) :
      (7560 : ℤ) + 180 * B6402ResidualGap.charge (f.k i) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at_tilted (f.k i) (if i ∈ regular f then 100 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero, show 2 * 100 = 200 by decide] using ordQ i)
    exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6410Band1b.charge_gap f.WF f.k Az).symm
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have hW : (weight f : ℤ) = 7560 * (A : ℤ) + 200 * ((regular f).card : ℤ) +
      520 * (1048574 + 20972) - 520 * (f.WF : ℤ) - 1 :=
    weight_int_aux (regular f).card f.WF hi
  have wI : (weightedSupportDegree Q wY : ℤ) + 200 * ((regular f).card : ℤ) ≤
      (weight f : ℤ) + 700 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt
    have hwf := f.lower
    push_cast [Nat.cast_sub hwf] at h
    rw [hw] at h
    exact h
  rw [hW] at wI
  push_cast at cg
  linarith only [wI, sumL, cg, gapHi]

private def witnessBand1Mid (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q = 1 then ⟨true, 93, 1538504262, 500, 1244, 432289, 945114379, 1542553192, 0, 0⟩
  else ⟨true, 93, 1538504262, 500, 1244, 432289, 945114379, 3077100226, 0, 0⟩

private theorem price_band1Mid {q : ℕ} (hq : q = 1 ∨ q = 2) :
    B6410CapSound.allowance 3780 11480 12019755199 15765260 q ((100000000 + 74200) * q)
      (95000000000000000 * q) (witnessBand1Mid q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

/-- Direct card bound closing the entire Band 1 middle strip
`5465082 ≤ f.WF ≤ 5515870`, `20972 ≤ G_val ≤ 26999`, low charge (`charge f ≤ 40659`).
Requires ZERO `three f ⊆ Az` filtering and pays `≤ 96e15 * q`. -/
theorem labels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (ht : mixed q f.F ≤ 106 * q)
    (lo : 5465082 ≤ f.WF) (hi : f.WF ≤ 5515870)
    (lowCharge : B6407LabelAlphabet.charge f ≤ 40659)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z ∈ S, 20972 ≤ G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z) ≤ 26999) :
    S.card ≤ 96000000000000000 * q := by
  by_cases hemp : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hemp
    have kcap (i : I) : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have hN : count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 := by
      have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, BinaryLargeGap.index_card, nsmul_eq_mul, mul_one] at h
      have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j = count f.k j := by
        unfold BinaryLargeGap.fittedCount count
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_left (kcap i)]
      rw [fc 0, fc 1, fc 2, fc 3] at h
      exact_mod_cast h.symm
    have hreg_disj : Disjoint (regular f) (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f) := by
      rw [Finset.disjoint_left]; intro i hr he; exact (Finset.mem_filter.mp he).2.2 hr
    have hreg_sum : (regular f).card + (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f).card = count f.k 2 := by
      rw [← Finset.card_union_of_disjoint hreg_disj]
      unfold count; apply congrArg Finset.card; ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hr | ⟨h2, _⟩)
        · exact (Finset.mem_filter.mp hr).2.1
        · exact h2
      · intro h2
        by_cases hr : i ∈ regular f
        · exact Or.inl hr
        · exact Or.inr ⟨h2, hr⟩
    have exc_eq : (B6407LabelAlphabet.exceptions f).card =
        (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f).card := by
      apply congrArg Finset.card; ext i
      simp only [B6407LabelAlphabet.exceptions, regular, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h2, hx⟩; exact ⟨h2, fun hr => hr.2 hx⟩
      · rintro ⟨h2, hnr⟩; exact ⟨h2, by_contra fun hnx => hnr ⟨h2, hnx⟩⟩
    have ch_eq : G_val f.WF f.k (Az z₀) = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az z₀, B6402ResidualGap.charge (f.k i) :=
      (B6410Band1b.charge_gap f.WF f.k (Az z₀)).symm
    let c0 := ((Az z₀).filter fun i => f.k i = 0).card
    let c1 := ((Az z₀).filter fun i => f.k i = 1).card
    let c2 := ((Az z₀).filter fun i => f.k i = 2).card
    let c3 := ((Az z₀).filter fun i => f.k i = 3).card
    have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k (Az z₀) j = ((Az z₀).filter fun i => f.k i = j).card := by
      unfold BinaryLargeGap.fittedCount; apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter, min_eq_left (kcap i)]
    have hch : (∑ i ∈ Az z₀, B6402ResidualGap.charge (f.k i)) = -(c0 : ℤ) + c1 + 3 * c2 + 5 * c3 := by
      have hmin : (∑ i ∈ Az z₀, B6402ResidualGap.charge (f.k i)) =
          ∑ i ∈ Az z₀, B6402ResidualGap.charge (min (f.k i) 3) :=
        Finset.sum_congr rfl fun i _ => by rw [min_eq_left (kcap i)]
      have h := BinaryLargeGap.weighted_partition f.k (Az z₀) B6402ResidualGap.charge
      rw [← hmin, fc 0, fc 1, fc 2, fc 3] at h; rw [h]; norm_num [B6402ResidualGap.charge]; ring
    have le1 : c1 ≤ count f.k 1 :=
      Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have le2 : c2 ≤ count f.k 2 :=
      Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have le3 : c3 ≤ count f.k 3 :=
      Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have h3_forced : count f.k 3 = (B6407LabelAlphabet.forced f).card := by
      unfold count B6407LabelAlphabet.forced; congr 1
    have hch_low : (B6407LabelAlphabet.exceptions f).card + 3 * count f.k 3 ≤ 40659 := by
      rw [h3_forced]; exact lowCharge
    have hgHi := (gap z₀ hz₀).2
    have hw : (wY - 1 : ℕ) = 1048574 := by decide
    rw [ch_eq, hch, hw] at hgHi
    have hreg_sum' : (regular f).card + (B6407LabelAlphabet.exceptions f).card = count f.k 2 := by
      rw [exc_eq]; exact hreg_sum
    obtain ⟨part, regLo⟩ := band1mid_reg_lo_aux f.WF c0 c1 c2 c3 (count f.k 0) (count f.k 1)
      (count f.k 2) (count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card
      lo hN hreg_sum' le1 le2 le3 hch_low hgHi
    have hW_int : (weight f : ℤ) = 7560 * 1482108 + 200 * ((regular f).card : ℤ) +
        520 * (1048574 + 20972) - 520 * (f.WF : ℤ) - 1 :=
      weight_int_aux (regular f).card f.WF hi
    obtain ⟨srcRoom, cofRoom⟩ := band1mid_rooms_aux (regular f).card f.WF regLo hi
    have pass_end (upper : Bool) :
        0 < encodedMargin q upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (B6407LabelAlphabet.exceptions f).card := by
      have hWF : (f.WF : ℤ) ≤ 5515870 := by exact_mod_cast hi
      have z0 : (0 : ℤ) ≤ count f.k 0 := by positivity
      have z1 : (0 : ℤ) ≤ count f.k 1 := by positivity
      have z3 : (0 : ℤ) ≤ count f.k 3 := by positivity
      have ze : (0 : ℤ) ≤ (B6407LabelAlphabet.exceptions f).card := by positivity
      unfold encodedMargin
      rcases hq with rfl | rfl <;> cases upper <;>
        simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
        linarith only [hWF, z0, z1, z3, ze]
    have surp : Surplus f := surplus_of_exact_margin hq f ht kcap exc_eq srcRoom cofRoom (by
      have p₀ := pass_end false
      have p₁ := pass_end true
      rw [← exact_endpoint q hq false _ _ _ _ _ _ _ part hW_int] at p₀
      rw [← exact_endpoint q hq true _ _ _ _ _ _ _ part hW_int] at p₁
      exact endpoint_positive q _ _ _ _ _ _ _ _ (by rcases hq with rfl | rfl <;> decide) (B6410Band1b.mixed_lower f) ht p₀ p₁)
    obtain ⟨Q, E, proper, qcap, exc, upper, wt, ordQ, cap⟩ :=
      capturing_equation_cleared hq f ht kcap hi surp
    have qw : weightedSupportDegree Q wY ≤ 12019755199 := by
      have hw : wY - 1 = 1048574 := by decide
      rw [hw] at wt
      have h1 : (weightedSupportDegree Q wY : ℤ) + 200 * ((regular f).card : ℤ) ≤
          (weight f : ℤ) + 700 * ((f.WF : ℤ) - 1048574) := by
        have h := Int.ofNat_le.mpr wt
        have hwf : 1048574 ≤ f.WF := (by decide : 1048574 ≤ 5465082).trans lo
        push_cast [Nat.cast_sub hwf] at h
        exact h
      rw [hW_int] at h1
      have hwfZ : (f.WF : ℤ) ≤ 5515870 := by exact_mod_cast hi
      have hle : (weightedSupportDegree Q wY : ℤ) ≤ 12019755199 := by linarith only [h1, hwfZ]
      exact_mod_cast hle
    let G := S \ E
    have memS {z : K} (hz : z ∈ G) : z ∈ S := (Finset.mem_sdiff.mp hz).1
    have notE {z : K} (hz : z ∈ G) : z ∉ E := (Finset.mem_sdiff.mp hz).2
    have roots (z : K) (hz : z ∈ G) : BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
        rw [B6407HybridP64.eval_linePow]; exact agree z (memS hz) i
      exact cap z (P z) (Az z) (notE hz) (deg z (memS hz)) (van z (memS hz)) fit
        (many z (memS hz)) (gap z (memS hz)).1
    have deficit (z : K) (hz : z ∈ G) :
        (weightedSupportDegree Q wY : ℤ) -
          (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
          2 * (3780 : ℤ) * ((Az z).card - 1482108) ≤ 15765260 :=
      cleaned_deficit kcap hi wt ordQ (gap z (memS hz)).2
    have gcard : G.card ≤ 95000000000000000 * q := by
      have hqcard := B6410CapSound.priced_labels u₀ u₁ 3780 11480 (100074200 * q) 12019755199 15765260 q
        (95000000000000000 * q) (witnessBand1Mid q) hq (price_band1Mid hq) Q proper qw qcap upper
        G P Az (fun z hz => deg z (memS hz)) roots (fun z hz => many z (memS hz))
        (fun z hz => agree z (memS hz)) (fun z hz => bad z (memS hz)) deficit
      exact_mod_cast hqcard
    have sub : S ⊆ G ∪ E := by
      intro z hz
      by_cases hE : z ∈ E
      · exact Finset.mem_union_right _ hE
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hE⟩)
    have tot := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add gcard exc))
    exact tot.trans (by rcases hq with rfl | rfl <;> decide)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Scalar list bound for the Band 1 middle strip (`5465082 ≤ f.WF ≤ 5515870`, `20972 ≤ G ≤ 26999`, low charge). -/
theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (ht : mixed 1 f.F ≤ 106 * 1) (lo : 5465082 ≤ f.WF) (hi : f.WF ≤ 5515870)
    (lowCharge : B6407LabelAlphabet.charge f ≤ 40659)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, A ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (gap : ∀ P ∈ S,
      20972 ≤ G_val f.WF f.k (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) ∧
      G_val f.WF f.k (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) ≤ 26999) :
    S.card ≤ 11480 := by
  classical
  by_cases hemp : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hemp
    let Az (P : K[X]) : Finset I := Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i
    have kcap (i : I) : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have hN : count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 := by
      have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, BinaryLargeGap.index_card, nsmul_eq_mul, mul_one] at h
      have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j = count f.k j := by
        unfold BinaryLargeGap.fittedCount count
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_left (kcap i)]
      rw [fc 0, fc 1, fc 2, fc 3] at h
      exact_mod_cast h.symm
    have hreg_disj : Disjoint (regular f) (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f) := by
      rw [Finset.disjoint_left]; intro i hr he; exact (Finset.mem_filter.mp he).2.2 hr
    have hreg_sum : (regular f).card + (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f).card = count f.k 2 := by
      rw [← Finset.card_union_of_disjoint hreg_disj]
      unfold count; apply congrArg Finset.card; ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hr | ⟨h2, _⟩)
        · exact (Finset.mem_filter.mp hr).2.1
        · exact h2
      · intro h2; by_cases hr : i ∈ regular f
        · exact Or.inl hr
        · exact Or.inr ⟨h2, hr⟩
    have exc_eq : (B6407LabelAlphabet.exceptions f).card =
        (Finset.univ.filter fun i => f.k i = 2 ∧ i ∉ regular f).card := by
      apply congrArg Finset.card; ext i
      simp only [B6407LabelAlphabet.exceptions, regular, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h2, hx⟩; exact ⟨h2, fun hr => hr.2 hx⟩
      · rintro ⟨h2, hnr⟩; exact ⟨h2, by_contra fun hnx => hnr ⟨h2, hnx⟩⟩
    have ch_eq : G_val f.WF f.k (Az P₀) = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az P₀, B6402ResidualGap.charge (f.k i) :=
      (B6410Band1b.charge_gap f.WF f.k (Az P₀)).symm
    let c0 := ((Az P₀).filter fun i => f.k i = 0).card
    let c1 := ((Az P₀).filter fun i => f.k i = 1).card
    let c2 := ((Az P₀).filter fun i => f.k i = 2).card
    let c3 := ((Az P₀).filter fun i => f.k i = 3).card
    have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k (Az P₀) j = ((Az P₀).filter fun i => f.k i = j).card := by
      unfold BinaryLargeGap.fittedCount; apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter, min_eq_left (kcap i)]
    have hch : (∑ i ∈ Az P₀, B6402ResidualGap.charge (f.k i)) = -(c0 : ℤ) + c1 + 3 * c2 + 5 * c3 := by
      have hmin : (∑ i ∈ Az P₀, B6402ResidualGap.charge (f.k i)) =
          ∑ i ∈ Az P₀, B6402ResidualGap.charge (min (f.k i) 3) :=
        Finset.sum_congr rfl fun i _ => by rw [min_eq_left (kcap i)]
      have h := BinaryLargeGap.weighted_partition f.k (Az P₀) B6402ResidualGap.charge
      rw [← hmin, fc 0, fc 1, fc 2, fc 3] at h
      have h0 : B6402ResidualGap.charge 0 = -1 := by decide
      have h1 : B6402ResidualGap.charge 1 = 1 := by decide
      have h2 : B6402ResidualGap.charge 2 = 3 := by decide
      have h3 : B6402ResidualGap.charge 3 = 5 := by decide
      rw [h0, h1, h2, h3] at h; rw [h]; ring
    have le1 : c1 ≤ count f.k 1 :=
      Finset.card_le_card fun i hi' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩
    have le2 : c2 ≤ count f.k 2 :=
      Finset.card_le_card fun i hi' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩
    have le3 : c3 ≤ count f.k 3 :=
      Finset.card_le_card fun i hi' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩
    have h3_forced : count f.k 3 = (B6407LabelAlphabet.forced f).card := by
      unfold count B6407LabelAlphabet.forced; congr 1
    have hch_low : (B6407LabelAlphabet.exceptions f).card + 3 * count f.k 3 ≤ 40659 := by
      rw [h3_forced]; exact lowCharge
    have hgHi := (gap P₀ hP₀).2
    have hw : (wY - 1 : ℕ) = 1048574 := by decide
    rw [ch_eq, hch, hw] at hgHi
    have hreg_sum' : (regular f).card + (B6407LabelAlphabet.exceptions f).card = count f.k 2 := by
      rw [exc_eq]; exact hreg_sum
    obtain ⟨part, regLo⟩ := band1mid_reg_lo_aux f.WF c0 c1 c2 c3 (count f.k 0) (count f.k 1)
      (count f.k 2) (count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card
      lo hN hreg_sum' le1 le2 le3 hch_low hgHi
    have hW_int : (weight f : ℤ) = 7560 * 1482108 + 200 * ((regular f).card : ℤ) +
        520 * (1048574 + 20972) - 520 * (f.WF : ℤ) - 1 :=
      weight_int_aux (regular f).card f.WF hi
    obtain ⟨srcRoom, cofRoom⟩ := band1mid_rooms_aux (regular f).card f.WF regLo hi
    have pass_end (upper : Bool) :
        0 < encodedMargin 1 upper f.WF (count f.k 0) (count f.k 1) (count f.k 3) (B6407LabelAlphabet.exceptions f).card := by
      have hWF : (f.WF : ℤ) ≤ 5515870 := by exact_mod_cast hi
      have z0 : (0 : ℤ) ≤ count f.k 0 := by positivity
      have z1 : (0 : ℤ) ≤ count f.k 1 := by positivity
      have z3 : (0 : ℤ) ≤ count f.k 3 := by positivity
      have ze : (0 : ℤ) ≤ (B6407LabelAlphabet.exceptions f).card := by positivity
      unfold encodedMargin
      cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
        linarith only [hWF, z0, z1, z3, ze]
    have surp : Surplus f := surplus_of_exact_margin (Or.inl rfl) f ht kcap exc_eq srcRoom cofRoom (by
      have p₀ := pass_end false; have p₁ := pass_end true
      rw [← exact_endpoint 1 (Or.inl rfl) false _ _ _ _ _ _ _ part hW_int] at p₀
      rw [← exact_endpoint 1 (Or.inl rfl) true _ _ _ _ _ _ _ part hW_int] at p₁
      exact endpoint_positive 1 _ _ _ _ _ _ _ _ (by decide) (B6410Band1b.mixed_lower f) ht p₀ p₁)
    obtain ⟨Q, E, proper, qcap, exc, upper, _, _, cap⟩ :=
      capturing_equation_cleared (Or.inl rfl) f ht kcap hi surp
    have hroom : E.card + 100074200 * 1 < Fintype.card K := by
      rw [BF64.card_ext3]; omega
    exact (B6402ScalarEquation.count Q proper (100074200 * 1) upper E hroom S fun z hz P hP => by
      have hvan : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
      have hfit (i : I) : i ∈ Az P ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u (fun _ => 0) 1 i).eval z := by
        rw [B6407HybridP64.eval_linePow]; simp [Az]
      exact cap z P (Az P) hz (deg P hP) hvan hfit (many P hP) (gap P hP).1).trans qcap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; exact Nat.zero_le _

end ProximityPrize.SubmissionBinaryLower.B6410Band1Mid
