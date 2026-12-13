import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallLabels6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407

/-!
# 64.37 quartic gates
The first certificate gives a coarse bound on t and p. The second uses
60 regular-site miss orders to derive the fourth and derivative inequalities.
The last certificate restricts t+2p to 444900.
Adapted from the public 64.37 proof.
-/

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

/-! ### Part 1: Self-Contained `64.37` P64 Allowance Checker (`A = 1479863`) -/

def A6430 : ℕ := 1479863

/-- All 22+ `hybrid_p64_card_le` side conditions specialized to `A = 1,479,943`
and `Ch_light ≤ 300,000,000,000`. -/
def checkSideP64_6430 (d m B W_Phi DeltaMax q₀ : ℕ) (w : CapWitness) : Bool :=
  let M_W : ℕ := (4 * W_Phi) / wY
  let N_eff : ℕ := (A6430 - wY) + DeltaMax
  let tNum : ℕ := N - wY
  let tDen : ℕ := A6430 - wY
  let psi0 : ℕ := 1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))
  (d == 1) && (q₀ == 1 || q₀ == 2) &&
  (2 * B * W_Phi < 2 ^ 64) &&
  ((M_W + B) * (4 * W_Phi) < 2 ^ 64) &&
  (1 ≤ w.h0) && (1 ≤ w.q_aux) && (0 < w.M0) &&
  (B ≤ 2 * m * (w.h0 + 1)) &&
  (A6430 + 4 * DeltaMax + 1 ≤ 4 * (w.h0 + 1) * wY) &&
  (4 * B ≤ w.q_aux) &&
  (M_W * (8 * N) ≤ w.q_aux * w.slack) &&
  (8 * wY * w.slack * (w.h0 + 1) ^ 2 +
    16 * wY * (A6430 - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 ≤
    64 * wY * w.P0 * (w.h0 + 1) ^ 2) &&
  (w.M0 + w.P0 == A6430 - wY) &&
  (2 * N_eff ≤ w.M0 * (w.h0 + 1)) &&
  ((2 * w.h0 - 1) * tDen + tNum * psi0 ≤ w.Cd * tDen) &&
  (208984 ≤ w.Cd) &&
  (2 * N_eff * N * 6 + N * w.M0 ≤ w.Cd * w.M0) &&
  (16 * N_eff * N + N * 10000 ^ 2 ≤ w.Cd * 10000 ^ 2) &&
  (q₀ * (w.q_aux + M_W) ≤ w.Ch) &&
  (300000000000 ≤ w.Ch * (w.h0 + 1)) &&
  (q₀ * (tNum + (N - wY - 1) * tDen) ≤ w.Ch * tDen) &&
  (2 * N_eff * N * (2 * q₀ + 2) ≤ w.Ch * w.M0) &&
  (2 * N_eff * (4 * q₀ + 1) ≤ w.Ch * 10000)

def allowance6430 (m B W D q H cap : ℕ) (c : CapWitness) : Bool :=
  if c.useP64 then
    let mb := max (4 * W / 1048575) (4 * B)
    checkSideP64_6430 1 m B W D q c &&
    decide ((c.Cd + mb + B + 1) * H + (c.Cd + mb + B) * q * B + c.Ch * B ≤ cap)
  else
    let den := A6430 - 1048575
    let num := 2097152 - 1048575
    let psi := 1 + (2 * 1048575 - 1) * (2 * B - 1) + 2 * (B - (2 * 1048575 + 1))
    decide (1 ≤ B ∧ (((2 * B - 1) * den + num * psi) * H + num * q * B +
      q * (2097152 - 1048575 - 1) * B * den ≤ cap * den))

def gateWitness (q : ℕ) : CapWitness :=
  ⟨true, 400, 20000000000, 120, 500, 430788, 5000000000, 21000000000 * q, 0, 0⟩

private theorem moments_eq_affineMoments (w s n : ℕ) :
    moments w s n =
      (affineMoments w s n n 0, affineMoments w s n n 1,
        affineMoments w s n n 3, affineMoments w s n n 4) := by
  have hterm : ∀ d ∈ Finset.range n,
      momentsAt w s d =
        (affineMomentAt w s n d 0, affineMomentAt w s n d 1,
          affineMomentAt w s n d 3, affineMomentAt w s n d 4) := by
    intro d hd
    have hlt : d < n := Finset.mem_range.mp hd
    have hcut : cut n d = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hdw : diagonalWidth s n d = gradeCount s d := by
      simp [diagonalWidth, gradeCount, hcut]
    have hch : diagonalChargeSum w s n d = gradeCharge w s d := by
      simp [diagonalChargeSum, diagonalIndexSum, gradeCharge, hcut, hdw, gradeCount,
        Nat.mul_comm]
    simp [momentsAt, affineMomentAt, hdw, hch]
  have h1 : (moments w s n).1 = affineMoments w s n n 0 := by
    unfold moments affineMoments
    change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h2 : (moments w s n).2.1 = affineMoments w s n n 1 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
      (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h3 : (moments w s n).2.2.1 = affineMoments w s n n 3 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h4 : (moments w s n).2.2.2 = affineMoments w s n n 4 := by
    unfold moments affineMoments
    change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  ext <;> assumption

private theorem g1_src_early :
    affineMoments 1048575 910 8467 911 =
      ![415416, 252019040, 0, 264260738858480, 180424019455627220, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 910 8467 8467 =
      ![7295154, 32507672542, 0, 34086729481156330, 193079193099397369130, 0, 0, 0] := by
  apply extendPairReceipt 1048575 910 8467 911 3778 0 910 0 911 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 910 8467 =
      (7295154, 32507672542, 34086729481156330, 193079193099397369130) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 909 8462 910 =
      ![414505, 251190030, 0, 263391460112235, 179632975796544270, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 909 8462 8462 =
      ![7283049, 32433754830, 0, 34009221225235179, 192525727109658674190, 0, 0, 0] := by
  apply extendPairReceipt 1048575 909 8462 910 3776 0 909 0 910 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 909 8462 =
      (7283049, 32433754830, 34009221225235179, 192525727109658674190) := by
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
  ((W + 1) * (((T : ℤ) + 1) * 7295154 - q * 32507672542) -
    (((T : ℤ) + 1) * 34086729481156330 - q * 193079193099397369130)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 7283049 - q * 32433754830) -
    (((T : ℤ) - H + 1) * 34009221225235179 - q * 192525727109658674190)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1640186273119246949776 + 5462254323528219 * t + 15127421078164326 * n₀ +
        7562346299990706 * n₁ - 6724139955700516 * n₃
    else
      -1640080522892011711208 + 5462253551525025 * t + 15127418940146234 * n₀ +
        7562345231174474 * n₁ - 6723855932671912 * n₃
  else
    if upper = false then
      -3280372544051658382034 + 10924508639773389 * t + 30254842136158670 * n₀ +
        15124692589898240 * n₁ - 13448279902435498 * n₃
    else
      -3280161043597187904898 + 10924507095767001 * t + 30254837860122486 * n₀ +
        15124690452265776 * n₁ - 13447711856378290 * n₃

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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 48977)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    t + 5242874 ≤ 5603574 ∧ n₀ + n₁ ≤ 261000 := by
  have hbase : 1000 * t + 1384 * (n₀ + n₁) ≤ 300280000 + 1232 * n₃ := by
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

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 8466 ≤ W) (r : q * 8466 ≤ T + 1) :
    (linearDimension 1048575 W 910 q T 8466 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 7295154 - q * 32507672542) -
        (((T : ℤ) + 1) * 34086729481156330 - q * 193079193099397369130) := by
  have ss := dimension_eq_moments 1048575 W 910 q T 8466 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8461 ≤ W - WF) (r : q * 8461 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 909 q (T - H) 8461 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 7283049 - q * 32433754830) -
        (((T : ℤ) - H + 1) * 34009221225235179 - q * 192525727109658674190) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 909 q (T - H) 8461 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g1_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem charge_gap_identity {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) :
    (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      G_val f.WF f.k Az := by
  have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
      (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
      (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [B6402ResidualGap.charge]
  have hsum : (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      -((Az.filter fun i => f.k i = 0).card : ℤ) + ((Az.filter fun i => f.k i = 1).card : ℤ) +
      3 * ((Az.filter fun i => f.k i = 2).card : ℤ) + 5 * ((Az.filter fun i => 3 ≤ f.k i).card : ℤ) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold G_val
  rw [hsum]
  push_cast
  rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
  ring

private theorem gate1_rooms_aux (wf n₃ : ℕ) (hwf : wf ≤ 5872020) :
    1048575 * 8466 ≤ 2 * (3000 * 1479863 + 1000 * n₃) - 1 ∧
    1048575 * 8461 ≤ 2 * (3000 * 1479863 + 1000 * n₃) - 1 - wf ∧
    wf ≤ 2 * (3000 * 1479863 + 1000 * n₃) - 1 := by
  omega

theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 48977)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (f.WF ≤ 5603574 ∧ count f.k 0 + count f.k 1 ≤ 261000) := by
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
    have hrt : q * 8466 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 8461 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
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
    have hlow := (linearDimension_bounds wY W 910 q T 8466 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 909 q (T - H) 8461 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 910 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 909 q (T - H) 8461) <
        Fintype.card (TotalSlots wY W 910 q T 8466) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 909 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 909 q (T - H) 8461 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 910 q T 8466 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 909 q (T - H) 8461 2 : ℤ) + _ <
          (linearDimension 1048575 W 910 q T 8466 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 910) (q := q) (T := T) (H := H) (J := 8466)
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
        change 2 * (3000 * 1479863 + 1000 * (three f).card) - 1 + 910 * (f.WF - 1048574) ≤ _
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

namespace Regular37

private theorem g2_src_early :
    affineMoments 1048575 750 8720 751 =
      ![282376, 141188000, 0, 148046136506000, 83312963318751500, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_src_8607 :
    affineMoments 1048575 750 8720 8719 =
      ![6262360, 28453424240, 0, 29835547010864000, 173814253120495125500, 0, 0, 0] := by
  apply extendPairReceipt 1048575 750 8720 751 3984 0 750 0 751 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_src_full :
    affineMoments 1048575 750 8720 8720 =
      ![6263110, 28459963490, 0, 29842403904651875, 173874038377431607625, 0, 0, 0] := by
  rw [show (8720 : ℕ) = 8719 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

private theorem g2_src_moments :
    moments 1048575 750 8720 =
      (6263110, 28459963490, 29842403904651875, 173874038377431607625) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

private theorem g2_cof_early :
    affineMoments 1048575 749 8715 750 =
      ![281625, 140624750, 0, 147455526918875, 82870006128407750, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_cof_8602 :
    affineMoments 1048575 749 8715 8714 =
      ![6250643, 28383035408, 0, 29761739048725243, 173284243850827253858, 0, 0, 0] := by
  apply extendPairReceipt 1048575 749 8715 750 3982 0 749 0 750 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_cof_full :
    affineMoments 1048575 749 8715 8715 =
      ![6251392, 28389562194, 0, 29768582873075067, 173343880936211620194, 0, 0, 0] := by
  rw [show (8715 : ℕ) = 8714 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

private theorem g2_cof_moments :
    moments 1048575 749 8715 =
      (6251392, 28389562194, 29768582873075067, 173343880936211620194) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

private theorem g2_loc_4192_1550 :
    rankKerD 3016 750 = 6049935011 ∧ localMoment 3016 750 = 13740295103485 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_4192_1549 :
    rankKerD 3016 749 = 6042816864 ∧ localMoment 3016 749 = 13721933273265 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3596_1550 :
    rankKerD 3008 750 = 6016013911 ∧ localMoment 3008 750 = 13631354485293 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3595_1549 :
    rankKerD 3007 749 = 6004709847 ∧ localMoment 3007 749 = 13599578995638 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3060_1550 :
    rankKerD 3080 750 = 6324762115 ∧ localMoment 3080 750 = 14632809648765 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3058_1549 :
    rankKerD 3078 749 = 6308631169 ∧ localMoment 3078 749 = 14584836243717 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3000_1550 :
    rankKerD 3000 750 = 5982188875 ∧ localMoment 3000 750 = 13522991788125 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_2998_1549 :
    rankKerD 2998 749 = 5966724249 ∧ localMoment 2998 749 = 13477954931877 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3850_1550 :
    rankKerD 4000 750 = 10954814375 ∧ localMoment 4000 750 = 32035606246125 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3847_1549 :
    rankKerD 3997 749 = 10924388622 ∧ localMoment 3997 749 = 31920967660008 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  6000 * A6430 + 160 * (regular f).card + 8 * 245289 + 2016 * (three f).card -
    8 * (f.WF - 5242874) - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i = 0 then 3016
  else if f.k i = 1 then 3008
  else if f.k i = 2 then (if i ∈ regular f then 3080 else 3000)
  else 4000

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 80 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 750 : ℤ) * (T + 1) - q * localMoment m 750 -
    ((rankKerD (m - k) 749 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 749)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 3016 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 3008 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 3000 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 3080 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 4000 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 6263110 - q * 28459963490) -
    (((T : ℤ) + 1) * 29842403904651875 - q * 173874038377431607625)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 6251392 - q * 28389562194) -
    (((T : ℤ) - H + 1) * 29768582873075067 - q * 173343880936211620194)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 3080 750 80 8719 : ℤ) * ((T : ℤ) + 750 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1380004660176036154291 + 4618208179805822 * t + 12519670557750662 * n₀ +
        6240821876697698 * n₁ - 4724071840742004 * n₃ + 5391109760 * nₑ
    else
      -1379951388421124453281 + 4618202215977854 * t + 12519663994855002 * n₀ +
        6240823392489642 * n₁ - 4723777399385528 * n₃ + 14959848480 * nₑ
  else
    if upper = false then
      -2760009318512154546702 + 9236416353453996 * t + 25039341098808366 * n₀ +
        12481643745074272 * n₁ - 9448143675185242 * n₃ + 10782219520 * nₑ
    else
      -2759902775002331144682 + 9236404425798060 * t + 25039327973017046 * n₀ +
        12481646776658160 * n₁ - 9447554792472290 * n₃ + 29919696960 * nₑ

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (6000 * A6430 - 1 + 160 * (nᵣ : ℤ) + 8 * (245289 - t) + 2016 * (n₃ : ℤ))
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
    (t n₀ n₁ n₃ nₑ : ℕ) (h3 : n₃ ≤ t) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ) :
    1000 * t + 1350 * (n₀ + n₁) ≤ 298900000 + 1024 * n₃ := by
  have result : 1000 * t + 1350 * (n₀ + n₁) ≤ 298900000 + 1024 * n₃ := by
    unfold Gate2Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
    · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  exact result

def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 11719 ∧
    E.card ≤ 2097152 * (106 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750079500 * q) ∧
    weightedSupportDegree Q wY ≤ 13000000000 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3012 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 44520000)

private theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 8719 ≤ W) (r : q * 8719 ≤ T + 1) :
    (linearDimension 1048575 W 750 q T 8719 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 6263110 - q * 28459963490) -
        (((T : ℤ) + 1) * 29842403904651875 - q * 173874038377431607625) := by
  have ss := dimension_eq_moments 1048575 W 750 q T 8719 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8714 ≤ W - WF) (r : q * 8714 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 749 q (T - H) 8714 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 6251392 - q * 28389562194) -
        (((T : ℤ) - H + 1) * 29768582873075067 - q * 173343880936211620194) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 749 q (T - H) 8714 2 (by decide) (by decide) h r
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
      (if i ∈ s0 then gate2LocalCost q T H 3016 0 else 0) +
      (if i ∈ s1 then gate2LocalCost q T H 3008 1 else 0) +
      (if i ∈ s2e then gate2LocalCost q T H 3000 2 else 0) +
      (if i ∈ s2r then gate2LocalCost q T H 3080 2 else 0) +
      (if i ∈ s3 then gate2LocalCost q T H 4000 3 else 0) := by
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
    (kcap : ∀ i, f.k i ≤ 3) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5603574)
    (Az : Finset I) (many : A6430 ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 0 ≤ G_val f.WF f.k Az) :
    gate2Weight f < ∑ i : I, if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i := by
  have hsplit (i : I) :
      ((if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (160 : ℤ) else 0) +
        (if i ∈ three f then (2000 : ℤ) else 0) +
        (if i ∈ Az then (6000 : ℤ) + (if f.k i = 0 then 32 else 0) + (if f.k i = 1 then 16 else 0) else 0) := by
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
      160 * ((regular f).card : ℤ) + 2000 * ((three f).card : ℤ) + 6000 * (Az.card : ℤ) +
      32 * ((Az.filter fun i => f.k i = 0).card : ℤ) +
      16 * ((Az.filter fun i => f.k i = 1).card : ℤ) := by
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
      6000 * A6430 - 1 + 160 * ((regular f).card : ℤ) +
        8 * (245289 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2016 * ((three f).card : ℤ) := by
    unfold gate2Weight A6430
    omega
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  rw [hG] at gapLo
  change (A6430 : ℕ) ≤ Az.card at many
  have hA : (1479863 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  have hpartZ : ((Az.filter fun i => f.k i = 0).card : ℤ) +
      ((Az.filter fun i => f.k i = 1).card : ℤ) + ((Az.filter fun i => f.k i = 2).card : ℤ) +
      ((three f).card : ℤ) = (Az.card : ℤ) := by
    rw [← ha3]; exact_mod_cast hapart
  have hA6430 : (A6430 : ℤ) = 1479863 := rfl
  rw [hA6430]
  have hwfZ : ((f.WF - 5242874 : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by omega
  rw [hwfZ]
  linarith only [gapLo, hA, hpartZ]

private theorem gate2_rooms_aux (wf nr n₃ : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5603574)
    (hnr : 2097152 - 261000 - 146933 ≤ nr) :
    let W := 6000 * 1479863 + 160 * nr + 8 * 245289 + 2016 * n₃ - 8 * (wf - 5242874) - 1
    1048575 * 8719 ≤ W ∧ 1048575 * 8714 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

private theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5603574)
    (hn₃ : n₃ ≤ 48977)
    (hwt : Wq + 160 * nr ≤
      (6000 * 1479863 + 160 * nr + 8 * 245289 + 2016 * n₃ - 8 * (wf - 5242874) - 1) +
        750 * (wf - 1048574)) :
    Wq ≤ 13000000000 := by
  omega

theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5603574)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (h3 : count f.k 3 ≤ f.WF - 5242874)
    (pCap : count f.k 0 + count f.k 1 ≤ 261000)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 146933)
    (vCap : (three f).card ≤ 48977)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gapLo : ∀ z ∈ S, 0 ≤ G_val f.WF f.k (Az z))
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      (1000 * (f.WF - 5242874) + 1350 * (count f.k 0 + count f.k 1) ≤ 298900000 + 1024 * count f.k 3) := by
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
    let T := 750000000 * q
    let W := gate2Weight f
    have hWint : (W : ℤ) =
        6000 * A6430 - 1 + 160 * ((regular f).card : ℤ) +
        8 * (245289 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2016 * (count f.k 3 : ℤ) := by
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
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 146933 := by rw [← h3eq]; exact evCap
    have hRegLo : 2097152 - 261000 - 146933 ≤ (regular f).card := by omega
    obtain ⟨hsr, hcr, hWle⟩ := gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
    have hrt : q * 8719 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 8714 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate2LocalCost q T H (gate2Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f i) 750 q T) : ℤ) -
            Fintype.card (Seeds (gate2Depth f i - f.k i) 749 q (T - H)) := by
      have hd : gate2Depth f i ≤ 4000 := by unfold gate2Depth; split_ifs <;> omega
      have hr1 : q * (750 + 2 * gate2Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (749 + 2 * (gate2Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate2Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate2Depth f i) 750 q T hr1
      have b := seeds_exact (gate2Depth f i - f.k i) 749 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 750 q T 8719 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 749 q (T - H) 8714 (by decide) hcr).2
    have hse := gate2_src_linear_eq W q T hsr hrt
    have hce := gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f r.val = 3080 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 750 80 8719 (T + 750 * H))) =
          (regular f).card * (feeRows 3080 750 80 8719 * (T + 750 * H + 1)) := by
      have heq (r : R) :
          Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 750 80 8719 (T + 750 * H)) =
            feeRows 3080 750 80 8719 * (T + 750 * H + 1) := by
        rw [hRdepth r, B6402RegularSystem.card_tests 3080 750 80 8719 _ (by decide) (by decide)]
        rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 750 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 750 80 8719 (T + 750 * H))) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 749 q (T - H) 8714) <
        Fintype.card (TotalSlots wY W 750 q T 8719) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 749 q (T - H)) := by
      rw [f.fw, hTestsSum]
      have hlin : (linearDimension wY (W - f.WF) 749 q (T - H) 8714 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 3080 750 80 8719 : ℤ) * ((T : ℤ) + 750 * H + 1)) <
          (linearDimension wY W 750 q T 8719 1 : ℤ) := by
        rw [gate2_local_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 749 q (T - H) 8714 2 : ℤ) + _ <
          (linearDimension 1048575 W 750 q T 8719 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T, H, W, exc2] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      have hcast : (((regular f).card * (feeRows 3080 750 80 8719 * (T + 750 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 3080 750 80 8719 : ℤ) * ((T : ℤ) + 750 * H + 1) := by
        push_cast; ring
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := generic_regular_capture_cleared_6430
      (w := wY) (W := W) (WF := f.WF) (s := 750) (q := q) (T := T) (H := H) (J := 8719)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 80) (regular f) 80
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
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750079500 * q := by
      intro j a
      have : T + 750 * H ≤ 750079500 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 13000000000 := by
      have h1 : weightedSupportDegree Q wY + 160 * (regular f).card ≤
          W + 750 * (f.WF - 1048574) := by simpa only [show wY - 1 = 1048574 by decide] using wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3012 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 44520000 := by
      intro z hz
      have hsite (i : I) :
          (6024 : ℤ) + 742 * B6402ResidualGap.charge (f.k i) +
            (if i ∈ three f then (2016 : ℤ) else 0) ≤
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
      have hintW : (weightedSupportDegree Q wY : ℤ) + 160 * ((regular f).card : ℤ) ≤
          (6000 * A6430 - 1 + 160 * ((regular f).card : ℤ) +
            8 * (245289 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2016 * ((three f).card : ℤ)) +
          750 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr wt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        linarith only [this]
      push_cast at hsumL ⊢
      change _ ≤ (44520000 : ℤ)
      dsimp only [A6430] at hintW ⊢
      omega
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 hpass

end Regular37

private theorem g2_src_early :
    affineMoments 1048575 1892 11462 1893 =
      ![1792671, 2261155688, 0, 2370990194966756, 3365027834206568453, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_src_8607 :
    affineMoments 1048575 1892 11462 11461 =
      ![19900111, 123155481240, 0, 129137740485542580, 994572965018742368325, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1892 11462 1893 4784 0 1892 0 1893 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_src_full :
    affineMoments 1048575 1892 11462 11462 =
      ![19902003, 123177165452, 0, 129160478006351594, 994833559744734477779, 0, 0, 0] := by
  rw [show (11462 : ℕ) = 11461 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

private theorem g2_src_moments :
    moments 1048575 1892 11462 =
      (19902003, 123177165452, 129160478006351594, 994833559744734477779) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

private theorem g2_cof_early :
    affineMoments 1048575 1891 11457 1892 =
      ![1790778, 2257574132, 0, 2367234666674834, 3357922374678252029, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_cof_8602 :
    affineMoments 1048575 1891 11457 11456 =
      ![19881084, 122983233614, 0, 128957125958150042, 992747256136172409311, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1891 11457 1892 4782 0 1891 0 1892 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_cof_full :
    affineMoments 1048575 1891 11457 11457 =
      ![19882975, 123004896910, 0, 128979841546966247, 993007485921650853791, 0, 0, 0] := by
  rw [show (11457 : ℕ) = 11456 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

private theorem g2_cof_moments :
    moments 1048575 1891 11457 =
      (19882975, 123004896910, 128979841546966247, 993007485921650853791) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

private theorem g2_loc_4192_1550 :
    rankKerD 5280 1892 = 44443343626 ∧ localMoment 5280 1892 = 186257549974925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_4192_1549 :
    rankKerD 5280 1891 = 44423660820 ∧ localMoment 5280 1891 = 186158281022505 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3596_1550 :
    rankKerD 4640 1892 = 33573126346 ∧ localMoment 4640 1892 = 126578804257805 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3595_1549 :
    rankKerD 4639 1891 = 33542817866 ∧ localMoment 4639 1891 = 126429639541939 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3060_1550 :
    rankKerD 4072 1892 = 25224336030 ∧ localMoment 4072 1892 = 85726582140421 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3058_1549 :
    rankKerD 4070 1891 = 25186438915 ∧ localMoment 4070 1891 = 85555039847255 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3000_1550 :
    rankKerD 4000 1892 = 24253245066 ∧ localMoment 4000 1892 = 81287176620685 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_2998_1549 :
    rankKerD 3998 1891 = 24216337735 ∧ localMoment 3998 1891 = 81122376333167 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3850_1550 :
    rankKerD 4784 1892 = 35883755314 ∧ localMoment 4784 1892 = 138681496375037 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3847_1549 :
    rankKerD 4781 1891 = 35819210707 ∧ localMoment 4781 1891 = 138347783978831 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  8000 * A6430 + 144 * (regular f).card + 640 * 245289 + 2848 * (three f).card -
    640 * (f.WF - 5242874) - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i = 0 then 5280
  else if f.k i = 1 then 4640
  else if f.k i = 2 then (if i ∈ regular f then 4072 else 4000)
  else 4784

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 72 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1892 : ℤ) * (T + 1) - q * localMoment m 1892 -
    ((rankKerD (m - k) 1891 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1891)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 5280 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 4640 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 4000 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 4072 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 4784 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 19902003 - q * 123177165452) -
    (((T : ℤ) + 1) * 129160478006351594 - q * 994833559744734477779)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 19882975 - q * 123004896910) -
    (((T : ℤ) - H + 1) * 128979841546966247 - q * 993007485921650853791)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 4072 1892 72 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -2201720997734573381510 + 5778778504675025 * t + 25836667794437606 * n₀ +
        9898256564713150 * n₁ - 812247475014296 * n₃ + 11322658752 * nₑ
    else
      -2201002596210066731858 + 5777427536055675 * t + 25832438522239474 * n₀ +
        9896334031221266 * n₁ - 808650172231672 * n₃ + 66002954640 * nₑ
  else
    if upper = false then
      -4403441992533809253104 + 11557557001644995 * t + 51673335554426162 * n₀ +
        19796513116228598 * n₁ - 1624494948945784 * n₃ + 22645317504 * nₑ
    else
      -4402005189484795953800 + 11554855064406295 * t + 51664877010029898 * n₀ +
        19792668049244830 * n₁ - 1617300343380536 * n₃ + 132005909280 * nₑ

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (8000 * A6430 - 1 + 144 * (nᵣ : ℤ) + 640 * (245289 - t) + 2848 * (n₃ : ℤ))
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
    (t n₀ n₁ n₃ nₑ : ℕ) (h3 : n₃ ≤ t) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ) :
    t + 2 * (n₀ + n₁) ≤ 444900 := by
  have result : t + 2 * (n₀ + n₁) ≤ 444900 := by
    unfold Gate2Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
    · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  exact result

def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 19029 ∧
    E.card ≤ 2097152 * (106 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750200552 * q) ∧
    weightedSupportDegree Q wY ≤ 20600000000 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (4960 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 75120000)

private theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 11461 ≤ W) (r : q * 11461 ≤ T + 1) :
    (linearDimension 1048575 W 1892 q T 11461 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 19902003 - q * 123177165452) -
        (((T : ℤ) + 1) * 129160478006351594 - q * 994833559744734477779) := by
  have ss := dimension_eq_moments 1048575 W 1892 q T 11461 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 11456 ≤ W - WF) (r : q * 11456 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1891 q (T - H) 11456 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 19882975 - q * 123004896910) -
        (((T : ℤ) - H + 1) * 128979841546966247 - q * 993007485921650853791) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1891 q (T - H) 11456 2 (by decide) (by decide) h r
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
      (if i ∈ s0 then gate2LocalCost q T H 5280 0 else 0) +
      (if i ∈ s1 then gate2LocalCost q T H 4640 1 else 0) +
      (if i ∈ s2e then gate2LocalCost q T H 4000 2 else 0) +
      (if i ∈ s2r then gate2LocalCost q T H 4072 2 else 0) +
      (if i ∈ s3 then gate2LocalCost q T H 4784 3 else 0) := by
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
    (kcap : ∀ i, f.k i ≤ 3) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5592400)
    (Az : Finset I) (many : A6430 ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 0 ≤ G_val f.WF f.k Az) :
    gate2Weight f < ∑ i : I, if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i := by
  have hsplit (i : I) :
      ((if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (144 : ℤ) else 0) +
        (if i ∈ three f then (1568 : ℤ) else 0) +
        (if i ∈ Az then (8000 : ℤ) + (if f.k i = 0 then 2560 else 0) + (if f.k i = 1 then 1280 else 0) else 0) := by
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
      144 * ((regular f).card : ℤ) + 1568 * ((three f).card : ℤ) + 8000 * (Az.card : ℤ) +
      2560 * ((Az.filter fun i => f.k i = 0).card : ℤ) +
      1280 * ((Az.filter fun i => f.k i = 1).card : ℤ) := by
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
      8000 * A6430 - 1 + 144 * ((regular f).card : ℤ) +
        640 * (245289 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * ((three f).card : ℤ) := by
    unfold gate2Weight A6430
    omega
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  rw [hG] at gapLo
  change (A6430 : ℕ) ≤ Az.card at many
  have hA : (1479863 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  have hpartZ : ((Az.filter fun i => f.k i = 0).card : ℤ) +
      ((Az.filter fun i => f.k i = 1).card : ℤ) + ((Az.filter fun i => f.k i = 2).card : ℤ) +
      ((three f).card : ℤ) = (Az.card : ℤ) := by
    rw [← ha3]; exact_mod_cast hapart
  have hA6430 : (A6430 : ℤ) = 1479863 := rfl
  rw [hA6430]
  have hwfZ : ((f.WF - 5242874 : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by omega
  rw [hwfZ]
  linarith only [gapLo, hA, hpartZ]

private theorem gate2_rooms_aux (wf nr n₃ : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5592400)
    (hnr : 2097152 - 230000 - 146933 ≤ nr) :
    let W := 8000 * 1479863 + 144 * nr + 640 * 245289 + 2848 * n₃ - 640 * (wf - 5242874) - 1
    1048575 * 11461 ≤ W ∧ 1048575 * 11456 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

private theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5592400)
    (hn₃ : n₃ ≤ 48977)
    (hwt : Wq + 144 * nr ≤
      (8000 * 1479863 + 144 * nr + 640 * 245289 + 2848 * n₃ - 640 * (wf - 5242874) - 1) +
        1892 * (wf - 1048574)) :
    Wq ≤ 20600000000 := by
  omega

theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5592400)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (h3 : count f.k 3 ≤ f.WF - 5242874)
    (pCap : count f.k 0 + count f.k 1 ≤ 230000)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 146933)
    (vCap : (three f).card ≤ 48977)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gapLo : ∀ z ∈ S, 0 ≤ G_val f.WF f.k (Az z))
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      ((f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 444900) := by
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
    let T := 750000000 * q
    let W := gate2Weight f
    have hWint : (W : ℤ) =
        8000 * A6430 - 1 + 144 * ((regular f).card : ℤ) +
        640 * (245289 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * (count f.k 3 : ℤ) := by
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
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 146933 := by rw [← h3eq]; exact evCap
    have hRegLo : 2097152 - 230000 - 146933 ≤ (regular f).card := by omega
    obtain ⟨hsr, hcr, hWle⟩ := gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
    have hrt : q * 11461 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 11456 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate2LocalCost q T H (gate2Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f i) 1892 q T) : ℤ) -
            Fintype.card (Seeds (gate2Depth f i - f.k i) 1891 q (T - H)) := by
      have hd : gate2Depth f i ≤ 5280 := by unfold gate2Depth; split_ifs <;> omega
      have hr1 : q * (1892 + 2 * gate2Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (1891 + 2 * (gate2Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate2Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate2Depth f i) 1892 q T hr1
      have b := seeds_exact (gate2Depth f i - f.k i) 1891 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 1892 q T 11461 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 1891 q (T - H) 11456 (by decide) hcr).2
    have hse := gate2_src_linear_eq W q T hsr hrt
    have hce := gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f r.val = 4072 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 72 11461 (T + 1892 * H))) =
          (regular f).card * (feeRows 4072 1892 72 11461 * (T + 1892 * H + 1)) := by
      have heq (r : R) :
          Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 72 11461 (T + 1892 * H)) =
            feeRows 4072 1892 72 11461 * (T + 1892 * H + 1) := by
        rw [hRdepth r, B6402RegularSystem.card_tests 4072 1892 72 11461 _ (by decide) (by decide)]
        rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 1892 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 72 11461 (T + 1892 * H))) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1891 q (T - H) 11456) <
        Fintype.card (TotalSlots wY W 1892 q T 11461) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 1891 q (T - H)) := by
      rw [f.fw, hTestsSum]
      have hlin : (linearDimension wY (W - f.WF) 1891 q (T - H) 11456 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 4072 1892 72 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1)) <
          (linearDimension wY W 1892 q T 11461 1 : ℤ) := by
        rw [gate2_local_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1891 q (T - H) 11456 2 : ℤ) + _ <
          (linearDimension 1048575 W 1892 q T 11461 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T, H, W, exc2] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      have hcast : (((regular f).card * (feeRows 4072 1892 72 11461 * (T + 1892 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 4072 1892 72 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1) := by
        push_cast; ring
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := generic_regular_capture_cleared_6430
      (w := wY) (W := W) (WF := f.WF) (s := 1892) (q := q) (T := T) (H := H) (J := 11461)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 72) (regular f) 72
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
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750200552 * q := by
      intro j a
      have : T + 1892 * H ≤ 750200552 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 20600000000 := by
      have h1 : weightedSupportDegree Q wY + 144 * (regular f).card ≤
          W + 1892 * (f.WF - 1048574) := by simpa only [show wY - 1 = 1048574 by decide] using wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (4960 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 75120000 := by
      intro z hz
      have hsite (i : I) :
          (9920 : ℤ) + 1252 * B6402ResidualGap.charge (f.k i) +
            (if i ∈ three f then (2848 : ℤ) else 0) ≤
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
      have hintW : (weightedSupportDegree Q wY : ℤ) + 144 * ((regular f).card : ℤ) ≤
          (8000 * A6430 - 1 + 144 * ((regular f).card : ℤ) +
            640 * (245289 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * ((three f).card : ℤ)) +
          1892 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr wt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        linarith only [this]
      push_cast at hsumL ⊢
      change _ ≤ (75120000 : ℤ)
      dsimp only [A6430] at hintW ⊢
      omega
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 hpass

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
