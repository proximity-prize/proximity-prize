-- Serialize large gate proofs following RKursatV PR 799 (96873c69-f06b-4085-bdfd-f20dcfcba6c5).
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411

-- Source unit GateCoarse41.lean
section UnitOfGateCoarse41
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

private theorem g1_src_early :
    affineMoments 1048575 910 8463 911 =
      ![415416, 252019040, 0, 264260738858480, 180424019455627220, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 910 8463 8463 =
      ![7291512, 32476844832, 0, 34054404316799280, 192805576732047819540, 0, 0, 0] := by
  apply extendPairReceipt 1048575 910 8463 911 3776 0 910 0 911 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 910 8463 =
      (7291512, 32476844832, 34054404316799280, 192805576732047819540) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 909 8458 910 =
      ![414505, 251190030, 0, 263391460112235, 179632975796544270, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 909 8458 8458 =
      ![7279411, 32402979168, 0, 33976950637106091, 192252734055741840138, 0, 0, 0] := by
  apply extendPairReceipt 1048575 909 8458 910 3774 0 909 0 910 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 909 8458 =
      (7279411, 32402979168, 33976950637106091, 192252734055741840138) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_3000_910 :
    rankKerD 3000 910 = 7079311515 ∧ localMoment 3000 910 = 16418751762405 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3000_909 :
    rankKerD 3000 909 = 7072624920 ∧ localMoment 3000 909 = 16400623852985 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2999_909 :
    rankKerD 2999 909 = 7067581515 ∧ localMoment 2999 909 = 16384257896390 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2998_909 :
    rankKerD 2998 909 = 7062539929 ∧ localMoment 2998 909 = 16367902850157 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_4000_910 :
    rankKerD 4000 910 = 13039217015 ∧ localMoment 4000 910 = 38878165660405 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3997_909 :
    rankKerD 3997 909 = 13005857662 ∧ localMoment 3997 909 = 38748122403648 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (3000 * A6430 + 1000 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000 + if i ∈ three f then 1000 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 910 : ℤ) * (T + 1) - q * localMoment m 910 -
    ((rankKerD (m - k) 909 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 909)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 3000 2
  2097152 * c + n₀ * (gate1LocalCost q T H 3000 0 - c) +
    n₁ * (gate1LocalCost q T H 3000 1 - c) + n₃ * (gate1LocalCost q T H 4000 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 7291512 - q * 32476844832) -
    (((T : ℤ) + 1) * 34054404316799280 - q * 192805576732047819540)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 7279411 - q * 32402979168) -
    (((T : ℤ) - H + 1) * 33976950637106091 - q * 192252734055741840138)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1675101865404546522400 + 5459525854300243 * t + 15127421078164326 * n₀ +
        7562346299990706 * n₁ - 6730139851612516 * n₃
    else
      -1674999084173983591260 + 5459525082682677 * t + 15127418940146234 * n₀ +
        7562345231174474 * n₁ - 6729856599839912 * n₃
  else
    if upper = false then
      -3350203728575703025270 + 10919051701321075 * t + 30254842136158670 * n₀ +
        15124692589898240 * n₁ - 13460279694251498 * n₃
    else
      -3349998166114577162990 + 10919050158085943 * t + 30254837860122486 * n₀ +
        15124690452265776 * n₁ - 13459713190706290 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (6000 * A6430 - 1 + 2000 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_3000_910.1, g1_loc_3000_910.2, g1_loc_3000_909.1, g1_loc_3000_909.2,
      g1_loc_2999_909.1, g1_loc_2999_909.2, g1_loc_2998_909.1, g1_loc_2998_909.2,
      g1_loc_4000_910.1, g1_loc_4000_910.2, g1_loc_3997_909.1, g1_loc_3997_909.2] <;>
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

theorem gate1_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 58755) (vn : n₃ ≤ t)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    t + 5242874 ≤ 5622874 ∧ n₀ + n₁ ≤ 270000 := by
  have hbase : 1000 * t + 1384 * (n₀ + n₁) ≤ 306900000 + 1232 * n₃ := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  omega

def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 12110 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750096460 * q) ∧
    weightedSupportDegree Q wY ≤ 13400000000 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 57330000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 3000 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 3000 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 3000 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 4000 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 8462 ≤ W) (r : q * 8462 ≤ T + 1) :
    (linearDimension 1048575 W 910 q T 8462 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 7291512 - q * 32476844832) -
        (((T : ℤ) + 1) * 34054404316799280 - q * 192805576732047819540) := by
  have ss := dimension_eq_moments 1048575 W 910 q T 8462 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8457 ≤ W - WF) (r : q * 8457 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 909 q (T - H) 8457 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 7279411 - q * 32402979168) -
        (((T : ℤ) - H + 1) * 33976950637106091 - q * 192252734055741840138) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 909 q (T - H) 8457 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g1_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem gate1_rooms_aux (wf n₃ : ℕ) (hwf : wf ≤ 5872020) :
    1048575 * 8462 ≤ 2 * (3000 * 1479222 + 1000 * n₃) - 1 ∧
    1048575 * 8457 ≤ 2 * (3000 * 1479222 + 1000 * n₃) - 1 - wf ∧
    wf ≤ 2 * (3000 * 1479222 + 1000 * n₃) - 1 := by
  omega

theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 58755) (vn : count f.k 3 ≤ f.WF - 5242874)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 63000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (f.WF ≤ 5622874 ∧ count f.k 0 + count f.k 1 ≤ 270000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 6000 * A6430 - 1 + 2000 * ((count f.k 3 : ℕ) : ℤ) := by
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
    obtain ⟨hsr, hcr, hWle⟩ := gate1_rooms_aux f.WF (three f).card wfHi
    have hrt : q * 8462 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 8457 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 910 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 909 q (T - H)) := by
      have hd : gate1Depth f i ≤ 4000 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (910 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (909 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 910 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 909 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 910 q T 8462 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 909 q (T - H) 8457 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 910 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 909 q (T - H) 8457) <
        Fintype.card (TotalSlots wY W 910 q T 8462) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 909 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 909 q (T - H) 8457 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 910 q T 8462 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 909 q (T - H) 8457 2 : ℤ) + _ <
          (linearDimension 1048575 W 910 q T 8462 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 910) (q := q) (T := T) (H := H) (J := 8462)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 3000 0 1000 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 910 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 13400000000 := by
      have : W + 910 * (f.WF - (wY - 1)) ≤ 13400000000 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (3000 * 1479222 + 1000 * (three f).card) - 1 + 910 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750096460 * q := by
      intro j a
      have := zcap j a
      have : T + 910 * H ≤ 750096460 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 57330000 := by
      intro z hz
      have hsite (i : I) :
          (6000 : ℤ) + (if i ∈ three f then (2000 : ℤ) else 0) +
            (910 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 910 ≤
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
          (6000 * A6430 - 1 + 2000 * ((three f).card : ℤ)) + 910 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    have result := gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vn hpass
    omega

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end UnitOfGateCoarse41

-- Source unit GateMiddle41.lean
section UnitOfGateMiddle41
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

attribute [local irreducible] rankKerD localMoment

namespace Regular41

private theorem g2_src_early :
    affineMoments 1048575 2496 29678 2497 =
      ![3118753, 5189604992, 0, 5441687459683904, 10188199346393189264, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_src_8607 :
    affineMoments 1048575 2496 29678 29677 =
      ![70973623, 1096736978042, 0, 1150010889489670214, 22802543538273727626884, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2496 29678 2497 13590 0 2496 0 2497 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_src_full :
    affineMoments 1048575 2496 29678 29678 =
      ![70976119, 1096811051834, 0, 1150088561413002854, 22804848607942470384164, 0, 0, 0] := by
  rw [show (29678 : ℕ) = 29677 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

private theorem g2_src_moments :
    moments 1048575 2496 29678 =
      (70976119, 1096811051834, 1150088561413002854, 22804848607942470384164) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

private theorem g2_cof_early :
    affineMoments 1048575 2495 29673 2496 =
      ![3116256, 5183372480, 0, 5435152206529760, 10171887354520445840, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_cof_8602 :
    affineMoments 1048575 2495 29673 29672 =
      ![70933964, 1095929485892, 0, 1149164173491877960, 22781893095253789814060, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2495 29673 2496 13588 0 2495 0 2496 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_cof_full :
    affineMoments 1048575 2495 29673 29673 =
      ![70936459, 1096003517532, 0, 1149241801215679695, 22784196465074434894980, 0, 0, 0] := by
  rw [show (29673 : ℕ) = 29672 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

private theorem g2_cof_moments :
    moments 1048575 2495 29673 =
      (70936459, 1096003517532, 1149241801215679695, 22784196465074434894980) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

private theorem g2_loc_4192_1550 :
    rankKerD 10292 2496 = 234987295042 ∧ localMoment 10292 2496 = 1816075573654868 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_4192_1549 :
    rankKerD 10292 2495 = 234903934558 ∧ localMoment 10292 2495 = 1815346170855692 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3596_1550 :
    rankKerD 10290 2496 = 234890756635 ∧ localMoment 10290 2496 = 1815018003277890 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3595_1549 :
    rankKerD 10289 2495 = 234759188695 ∧ localMoment 10289 2495 = 1813760604802960 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3060_1550 :
    rankKerD 10495 2496 = 244889835200 ∧ localMoment 10495 2496 = 1925571398214640 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3058_1549 :
    rankKerD 10493 2495 = 244704232861 ∧ localMoment 10493 2495 = 1923698871073848 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3000_1550 :
    rankKerD 10288 2496 = 234794238200 ∧ localMoment 10288 2496 = 1813960843924672 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_2998_1549 :
    rankKerD 10286 2495 = 234614487751 ∧ localMoment 10286 2495 = 1812175963093410 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3850_1550 :
    rankKerD 13585 2496 = 421025893145 ∧ localMoment 13585 2496 = 4174378191194640 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3847_1549 :
    rankKerD 13582 2495 = 420678069783 ∧ localMoment 13582 2495 = 4169941441117122 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  20576 * A6430 + 414 * (regular f).card + 2 * 243366 + 6598 * (three f).card -
    2 * (f.WF - 5242874) - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i = 0 then 10292
  else if f.k i = 1 then 10290
  else if f.k i = 2 then (if i ∈ regular f then 10495 else 10288)
  else 13585

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 207 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2496 : ℤ) * (T + 1) - q * localMoment m 2496 -
    ((rankKerD (m - k) 2495 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2495)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 10292 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 10290 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 10288 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 10495 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 13585 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 611682574 * q
  ((W + 1) * (((T : ℤ) + 1) * 70976119 - q * 1096811051834) -
    (((T : ℤ) + 1) * 1150088561413002854 - q * 22804848607942470384164)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 70936459 - q * 1096003517532) -
    (((T : ℤ) - H + 1) * 1149241801215679695 - q * 22784196465074434894980)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 10495 2496 207 29677 : ℤ) * ((T : ℤ) + 2496 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -13243980276224146451248 + 43340982852203997 * t + 117918172061237546 * n₀ +
        58943906412030654 * n₁ - 45551344329581066 * n₃ + 159026581968 * nₑ
    else
      -13241858379373976218716 + 43340960294410035 * t + 117918384346455986 * n₀ +
        58944149383372050 * n₁ - 45540904052843234 * n₃ + 432674523492 * nₑ
  else
    if upper = false then
      -26487960530800692178188 + 86681965633550855 * t + 235836343929695162 * n₀ +
        117887812727696290 * n₁ - 91102688584692986 * n₃ + 318053163936 * nₑ
    else
      -26483716737100351713124 + 86681920517962931 * t + 235836768500132042 * n₀ +
        117888298670379082 * n₁ - 91081808031217322 * n₃ + 865349046984 * nₑ

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (20576 * A6430 - 1 + 414 * (nᵣ : ℤ) + 2 * (243366 - t) + 6598 * (n₃ : ℤ))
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

theorem gate2_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ nₑ : ℕ) (h3 : n₃ ≤ t) (hv : n₃ ≤ 58755) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ) :
    1000 * t + 1360 * (n₀ + n₁) ≤ 305600000 + 1051 * n₃ := by
  have result : 1000 * t + 1360 * (n₀ + n₁) ≤ 305600000 + 1051 * n₃ := by
    unfold Gate2Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
    · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  exact result

def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 39661 ∧
    E.card ≤ 2097152 * (106 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 611947150 * q) ∧
    weightedSupportDegree Q wY ≤ 42241316893 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (10291 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 157122000)

private theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 29677 ≤ W) (r : q * 29677 ≤ T + 1) :
    (linearDimension 1048575 W 2496 q T 29677 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 70976119 - q * 1096811051834) -
        (((T : ℤ) + 1) * 1150088561413002854 - q * 22804848607942470384164) := by
  have ss := dimension_eq_moments 1048575 W 2496 q T 29677 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 29672 ≤ W - WF) (r : q * 29672 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 2495 q (T - H) 29672 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 70936459 - q * 1096003517532) -
        (((T : ℤ) - H + 1) * 1149241801215679695 - q * 22784196465074434894980) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 2495 q (T - H) 29672 2 (by decide) (by decide) h r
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
      (if i ∈ s0 then gate2LocalCost q T H 10292 0 else 0) +
      (if i ∈ s1 then gate2LocalCost q T H 10290 1 else 0) +
      (if i ∈ s2e then gate2LocalCost q T H 10288 2 else 0) +
      (if i ∈ s2r then gate2LocalCost q T H 10495 2 else 0) +
      (if i ∈ s3 then gate2LocalCost q T H 13585 3 else 0) := by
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
    (kcap : ∀ i, f.k i ≤ 3) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5622874)
    (Az : Finset I) (many : A6430 ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 0 ≤ G_val f.WF f.k Az) :
    gate2Weight f < ∑ i : I, if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i := by
  have hsplit (i : I) :
      ((if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (414 : ℤ) else 0) +
        (if i ∈ three f then (6594 : ℤ) else 0) +
        (if i ∈ Az then (20576 : ℤ) + (if f.k i = 0 then 8 else 0) + (if f.k i = 1 then 4 else 0) else 0) := by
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
      414 * ((regular f).card : ℤ) + 6594 * ((three f).card : ℤ) + 20576 * (Az.card : ℤ) +
      8 * ((Az.filter fun i => f.k i = 0).card : ℤ) +
      4 * ((Az.filter fun i => f.k i = 1).card : ℤ) := by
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
      20576 * A6430 - 1 + 414 * ((regular f).card : ℤ) +
        2 * (243366 - ((f.WF - 5242874 : ℕ) : ℤ)) + 6598 * ((three f).card : ℤ) := by
    unfold gate2Weight A6430
    omega
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  rw [hG] at gapLo
  change (A6430 : ℕ) ≤ Az.card at many
  have hA : (1479222 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  have hpartZ : ((Az.filter fun i => f.k i = 0).card : ℤ) +
      ((Az.filter fun i => f.k i = 1).card : ℤ) + ((Az.filter fun i => f.k i = 2).card : ℤ) +
      ((three f).card : ℤ) = (Az.card : ℤ) := by
    rw [← ha3]; exact_mod_cast hapart
  have hA6430 : (A6430 : ℤ) = 1479222 := rfl
  rw [hA6430]
  have hwfZ : ((f.WF - 5242874 : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by omega
  rw [hwfZ]
  linarith only [gapLo, hA, hpartZ]

private theorem gate2_rooms_aux (wf nr n₃ : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5622874)
    (hnr : 2097152 - 270000 - 176267 ≤ nr) :
    let W := 20576 * 1479222 + 414 * nr + 2 * 243366 + 6598 * n₃ - 2 * (wf - 5242874) - 1
    1048575 * 29677 ≤ W ∧ 1048575 * 29672 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

private theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5622874)
    (hn₃ : n₃ ≤ 58755)
    (hwt : Wq + 414 * nr ≤
      (20576 * 1479222 + 414 * nr + 2 * 243366 + 6598 * n₃ - 2 * (wf - 5242874) - 1) +
        2496 * (wf - 1048574)) :
    Wq ≤ 42241316893 := by
  omega

theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5622874)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (h3 : count f.k 3 ≤ f.WF - 5242874)
    (pCap : count f.k 0 + count f.k 1 ≤ 270000)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 176267)
    (vCap : (three f).card ≤ 58755)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gapLo : ∀ z ∈ S, 0 ≤ G_val f.WF f.k (Az z))
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 63000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      (1000 * (f.WF - 5242874) + 1360 * (count f.k 0 + count f.k 1) ≤ 305600000 + 1051 * count f.k 3) := by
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
    let T := 611682574 * q
    let W := gate2Weight f
    have hWint : (W : ℤ) =
        20576 * A6430 - 1 + 414 * ((regular f).card : ℤ) +
        2 * (243366 - ((f.WF - 5242874 : ℕ) : ℤ)) + 6598 * (count f.k 3 : ℤ) := by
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
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 176267 := by rw [← h3eq]; exact evCap
    have hRegLo : 2097152 - 270000 - 176267 ≤ (regular f).card := by omega
    obtain ⟨hsr, hcr, hWle⟩ := gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
    have hrt : q * 29677 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 29672 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate2LocalCost q T H (gate2Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f i) 2496 q T) : ℤ) -
            Fintype.card (Seeds (gate2Depth f i - f.k i) 2495 q (T - H)) := by
      have hd : gate2Depth f i ≤ 13585 := by unfold gate2Depth; split_ifs <;> omega
      have hr1 : q * (2496 + 2 * gate2Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (2495 + 2 * (gate2Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate2Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate2Depth f i) 2496 q T hr1
      have b := seeds_exact (gate2Depth f i - f.k i) 2495 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 2496 q T 29677 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 2495 q (T - H) 29672 (by decide) hcr).2
    have hse := gate2_src_linear_eq W q T hsr hrt
    have hce := gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f r.val = 10495 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2496 207 29677 (T + 2496 * H))) =
          (regular f).card * (feeRows 10495 2496 207 29677 * (T + 2496 * H + 1)) := by
      have heq (r : R) :
          Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2496 207 29677 (T + 2496 * H)) =
            feeRows 10495 2496 207 29677 * (T + 2496 * H + 1) := by
        rw [hRdepth r, B6402RegularSystem.card_tests 10495 2496 207 29677 _ (by decide) (by decide)]
        rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 2496 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2496 207 29677 (T + 2496 * H))) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 2495 q (T - H) 29672) <
        Fintype.card (TotalSlots wY W 2496 q T 29677) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 2495 q (T - H)) := by
      rw [f.fw, hTestsSum]
      have hlin : (linearDimension wY (W - f.WF) 2495 q (T - H) 29672 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 10495 2496 207 29677 : ℤ) * ((T : ℤ) + 2496 * H + 1)) <
          (linearDimension wY W 2496 q T 29677 1 : ℤ) := by
        rw [gate2_local_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 2495 q (T - H) 29672 2 : ℤ) + _ <
          (linearDimension 1048575 W 2496 q T 29677 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T, H, W, exc2] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      have hcast : (((regular f).card * (feeRows 10495 2496 207 29677 * (T + 2496 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 10495 2496 207 29677 : ℤ) * ((T : ℤ) + 2496 * H + 1) := by
        push_cast; ring
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := generic_regular_capture_cleared_6430
      (w := wY) (W := W) (WF := f.WF) (s := 2496) (q := q) (T := T) (H := H) (J := 29677)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 207) (regular f) 207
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
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 611947150 * q := by
      intro j a
      have : T + 2496 * H ≤ 611947150 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 42241316893 := by
      have h1 : weightedSupportDegree Q wY + 414 * (regular f).card ≤
          W + 2496 * (f.WF - 1048574) := by simpa only [show wY - 1 = 1048574 by decide] using wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (10291 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 157122000 := by
      intro z hz
      have hsite (i : I) :
          (20582 : ℤ) + 2494 * B6402ResidualGap.charge (f.k i) +
            (if i ∈ three f then (6598 : ℤ) else 0) ≤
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
      have hcg := charge_gap_identity f kcap (Az z)
      have hgg := gapHi z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) + 414 * ((regular f).card : ℤ) ≤
          (20576 * A6430 - 1 + 414 * ((regular f).card : ℤ) +
            2 * (243366 - ((f.WF - 5242874 : ℕ) : ℤ)) + 6598 * ((three f).card : ℤ)) +
          2496 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr wt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        linarith only [this]
      push_cast at hsumL ⊢
      change _ ≤ (157122000 : ℤ)
      dsimp only [A6430] at hintW ⊢
      omega
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass

end Regular41

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end UnitOfGateMiddle41
