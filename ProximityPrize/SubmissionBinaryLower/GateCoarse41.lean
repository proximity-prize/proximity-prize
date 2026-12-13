import ProximityPrize.SubmissionBinaryLower.GateBase41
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
    affineMoments 1048575 910 8465 911 =
      ![415416, 252019040, 0, 264260738858480, 180424019455627220, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 910 8465 8465 =
      ![7293333, 32492256866, 0, 34070564989522730, 192942352590557409185, 0, 0, 0] := by
  apply extendPairReceipt 1048575 910 8465 911 3777 0 910 0 911 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 910 8465 =
      (7293333, 32492256866, 34070564989522730, 192942352590557409185) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 909 8460 910 =
      ![414505, 251190030, 0, 263391460112235, 179632975796544270, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 909 8460 8460 =
      ![7281230, 32418365180, 0, 33993084023812710, 192389198312111301795, 0, 0, 0] := by
  apply extendPairReceipt 1048575 909 8460 910 3775 0 909 0 910 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 909 8460 =
      (7281230, 32418365180, 33993084023812710, 192389198312111301795) := by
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
  ((W + 1) * (((T : ℤ) + 1) * 7293333 - q * 32492256866) -
    (((T : ℤ) + 1) * 34070564989522730 - q * 192942352590557409185)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 7281230 - q * 32418365180) -
    (((T : ℤ) - H + 1) * 33993084023812710 - q * 192389198312111301795)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1657672612405000517732 + 5460890088916050 * t + 15127421078164326 * n₀ +
        7562346299990706 * n₁ - 6727139903652516 * n₃
    else
      -1657568349160133954828 + 5460889317105670 * t + 15127418940146234 * n₀ +
        7562345231174474 * n₁ - 6726856266251912 * n₃
  else
    if upper = false then
      -3315345222599850209090 + 10921780170550870 * t + 30254842136158670 * n₀ +
        15124692589898240 * n₁ - 13454279798335498 * n₃
    else
      -3315136696110117083282 + 10921778626930110 * t + 30254837860122486 * n₀ +
        15124690452265776 * n₁ - 13453712523534290 * n₃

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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 53964)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    t + 5242874 ≤ 5613874 ∧ n₀ + n₁ ≤ 269000 := by
  have hbase : 1000 * t + 1384 * (n₀ + n₁) ≤ 303560000 + 1232 * n₃ := by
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
      2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 54600000)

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

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 8464 ≤ W) (r : q * 8464 ≤ T + 1) :
    (linearDimension 1048575 W 910 q T 8464 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 7293333 - q * 32492256866) -
        (((T : ℤ) + 1) * 34070564989522730 - q * 192942352590557409185) := by
  have ss := dimension_eq_moments 1048575 W 910 q T 8464 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8459 ≤ W - WF) (r : q * 8459 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 909 q (T - H) 8459 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 7281230 - q * 32418365180) -
        (((T : ℤ) - H + 1) * 33993084023812710 - q * 192389198312111301795) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 909 q (T - H) 8459 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g1_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem gate1_rooms_aux (wf n₃ : ℕ) (hwf : wf ≤ 5872020) :
    1048575 * 8464 ≤ 2 * (3000 * 1479542 + 1000 * n₃) - 1 ∧
    1048575 * 8459 ≤ 2 * (3000 * 1479542 + 1000 * n₃) - 1 - wf ∧
    wf ≤ 2 * (3000 * 1479542 + 1000 * n₃) - 1 := by
  omega

theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 53964)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (f.WF ≤ 5613874 ∧ count f.k 0 + count f.k 1 ≤ 269000) := by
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
    have hrt : q * 8464 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 8459 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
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
    have hlow := (linearDimension_bounds wY W 910 q T 8464 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 909 q (T - H) 8459 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 910 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 909 q (T - H) 8459) <
        Fintype.card (TotalSlots wY W 910 q T 8464) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 909 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 909 q (T - H) 8459 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 910 q T 8464 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 909 q (T - H) 8459 2 : ℤ) + _ <
          (linearDimension 1048575 W 910 q T 8464 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 910) (q := q) (T := T) (H := H) (J := 8464)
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
        change 2 * (3000 * 1479542 + 1000 * (three f).card) - 1 + 910 * (f.WF - 1048574) ≤ _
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
        2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 54600000 := by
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
    have result := gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap hpass
    omega

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
