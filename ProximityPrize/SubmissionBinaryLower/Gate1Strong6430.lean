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

/-! ### Part 1: Self-Contained `64.37` P64 Allowance Checker (`A = 1479782`) -/

def A6430 : ℕ := 1479782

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
  ⟨true, 400, 20000000000, 120, 500, 431087, 5000000000, 21000000000 * q, 0, 0⟩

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
      -1644598509701121947776 + 5462254323528219 * t + 15127421078164326 * n₀ +
        7562346299990706 * n₁ - 6724139955700516 * n₃
    else
      -1644493134667438993208 + 5462253551525025 * t + 15127418940146234 * n₀ +
        7562345231174474 * n₁ - 6723855932671912 * n₃
  else
    if upper = false then
      -3289197017209525348034 + 10924508639773389 * t + 30254842136158670 * n₀ +
        15124692589898240 * n₁ - 13448279902435498 * n₃
    else
      -3288986267142159438898 + 10924507095767001 * t + 30254837860122486 * n₀ +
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
    t + 5242874 ≤ 5604300 ∧ n₀ + n₁ ≤ 262000 := by
  have hbase : 1000 * t + 1384 * (n₀ + n₁) ≤ 301085000 + 1232 * n₃ := by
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
    1048575 * 8466 ≤ 2 * (3000 * 1479782 + 1000 * n₃) - 1 ∧
    1048575 * 8461 ≤ 2 * (3000 * 1479782 + 1000 * n₃) - 1 - wf ∧
    wf ≤ 2 * (3000 * 1479782 + 1000 * n₃) - 1 := by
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
      (f.WF ≤ 5604300 ∧ count f.k 0 + count f.k 1 ≤ 262000) := by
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
        change 2 * (3000 * 1479782 + 1000 * (three f).card) - 1 + 910 * (f.WF - 1048574) ≤ _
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
