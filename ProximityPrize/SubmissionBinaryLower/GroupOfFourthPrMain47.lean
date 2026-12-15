import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthJointNearProof47
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
set_option Elab.async false

section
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
section
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace JointFar47

private theorem g2_src_early :
    affineMoments 1048575 2190 14716 2191 =
      ![2401336, 3505950560, 0, 3676250355476720, 6039160271459381780, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_src_8607 :
    affineMoments 1048575 2190 14716 14715 =
      ![29835158, 235390334146, 0, 246824387840988470, 2437251278666290250390, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2190 14716 2191 6262 0 2190 0 2191 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_src_full :
    affineMoments 1048575 2190 14716 14716 =
      ![29837348, 235422559996, 0, 246858179059255265, 2437748516443086138815, 0, 0, 0] := by
  rw [show (14716 : ℕ) = 14715 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

private theorem g2_src_moments :
    moments 1048575 2190 14716 =
      (29837348, 235422559996, 246858179059255265, 2437748516443086138815) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

private theorem g2_cof_early :
    affineMoments 1048575 2189 14711 2190 =
      ![2399145, 3501152270, 0, 3671218990939115, 6028141583122026830, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_cof_8602 :
    affineMoments 1048575 2189 14711 14710 =
      ![29811685, 235123412130, 0, 246544500127465155, 2433656774223905406990, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2189 14711 2190 6260 0 2189 0 2190 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_cof_full :
    affineMoments 1048575 2189 14711 14711 =
      ![29813874, 235155612320, 0, 246578264439299639, 2434153447250990666630, 0, 0, 0] := by
  rw [show (14711 : ℕ) = 14710 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

private theorem g2_cof_moments :
    moments 1048575 2189 14711 =
      (29813874, 235155612320, 246578264439299639, 2434153447250990666630) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

private theorem g2_loc_4192_1550 :
    rankKerD 0 2190 = 0 ∧ localMoment 0 2190 = 0 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_4192_1549 :
    rankKerD 0 2189 = 0 ∧ localMoment 0 2189 = 0 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3596_1550 :
    rankKerD 4993 2190 = 44391854651 ∧ localMoment 4993 2190 = 182745601296158 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3595_1549 :
    rankKerD 4992 2189 = 44355989932 ∧ localMoment 4992 2189 = 182551709145353 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3060_1550 :
    rankKerD 5167 2190 = 47847238088 ∧ localMoment 5167 2190 = 202420005642652 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3058_1549 :
    rankKerD 5165 2189 = 47788999510 ∧ localMoment 5165 2189 = 202092546413520 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3000_1550 :
    rankKerD 4993 2190 = 44391854651 ∧ localMoment 4993 2190 = 182745601296158 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_2998_1549 :
    rankKerD 4991 2189 = 44336526919 ∧ localMoment 4991 2189 = 182442603648110 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3850_1550 :
    rankKerD 6263 2190 = 72661182796 ∧ localMoment 6263 2190 = 359728631755348 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3847_1549 :
    rankKerD 6260 2189 = 72558197350 ∧ localMoment 6260 2189 = 359048030268785 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem gate_joint_J1 :
    rankKerD 9986 2190 = 196251677836 ∧ localMoment 9986 2190 = 1455190024511105 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem gate_joint_J0 :
    rankKerD 9985 2189 = 196130088300 ∧ localMoment 9985 2189 = 1454087750477860 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (L:ℕ) : ℕ :=
  9986 * A6430 + 348 * (regular f).card + 3068 * L + 2540 * (three f).card + 9986 * (Joint47 f).card - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i = 0 then 0
  else if f.k i = 1 then (if i ∈ Joint47 f then 9986 else 4993)
  else if f.k i = 2 then (if i ∈ regular f then 5167 else 4993)
  else 6263

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 174 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2190 : ℤ) * (T + 1) - q * localMoment m 2190 -
    ((rankKerD (m - k) 2189 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2189)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ M : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 0 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 4993 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 4993 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 5167 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 6263 3 +
  (M:ℤ)*(gate2LocalCost q T H 9986 1-gate2LocalCost q T H 4993 1)

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ M : ℕ) : ℤ :=
  let T := 164271911 * q
  ((W + 1) * (((T : ℤ) + 1) * 29837348 - q * 235422559996) -
    (((T : ℤ) + 1) * 246858179059255265 - q * 2437748516443086138815)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 29813874 - q * 235155612320) -
    (((T : ℤ) - H + 1) * 246578264439299639 - q * 2434153447250990666630)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
    (nᵣ : ℤ) * (feeRows 5167 2190 174 14715 : ℤ) * ((T : ℤ) + 2190 * H + 1) +
    (n₀:ℤ)*21304128*((T:ℤ)+15244*H+1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ L M : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1468665548184308437720 + 4897346781425398 * t + 11174887058833700 * n₀ + 6394286637668326 * n₁ - 5862879784660106 * n₃ + 52325711230 * nₑ + 11830211018856776 * L + 10341965659945244 * M
    else
      -1468515294826941193228 + 4897345708125934 * t + 11154756687402644 * n₀ + 6394345364122870 * n₁ - 5862125436501098 * n₃ + 112453502710 * nₑ + 11833503901612328 * L + 10341755893310252 * M
  else
    if upper = false then
      -2937331087430483659612 + 9794693533036922 * t + 22349774049620192 * n₀ + 12788573236410626 * n₁ - 11725759533628744 * n₃ + 104651422460 * nₑ + 23660421965695320 * L + 20683931256928758 * M
    else
      -2937030580715749170628 + 9794691386437994 * t + 22309513306758080 * n₀ + 12788690689319714 * n₁ - 11724250837310728 * n₃ + 224907005420 * nₑ + 23667007731206424 * L + 20683511723658774 * M

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t L : ℤ) (n₀ n₁ n₃ nᵣ nₑ M : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (9986 * A6430 - 1 + 348 * (nᵣ : ℤ) + 3068 * L + 2540 * (n₃ : ℤ) + 9986*M)
      (t + 5242874) ((if upper then 41 else 5) * q) n₀ n₁ n₃ nᵣ nₑ M =
    gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ L M := by
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows, A6430,
      g2_loc_4192_1550.1, g2_loc_4192_1550.2, g2_loc_4192_1549.1, g2_loc_4192_1549.2,
      g2_loc_3596_1550.1, g2_loc_3596_1550.2, g2_loc_3595_1549.1, g2_loc_3595_1549.2,
      g2_loc_3060_1550.1, g2_loc_3060_1550.2, g2_loc_3058_1549.1, g2_loc_3058_1549.2,
      g2_loc_3000_1550.1, g2_loc_3000_1550.2, g2_loc_2998_1549.1, g2_loc_2998_1549.2,
      g2_loc_3850_1550.1, g2_loc_3850_1550.2, g2_loc_3847_1549.1, g2_loc_3847_1549.2, gate_joint_J1.1, gate_joint_J1.2, gate_joint_J0.1, gate_joint_J0.2, part] <;>
    ring

theorem gate2_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ M : ℕ)
    (hp : 0 < q) (hl : 5 * q ≤ H) (hi : H ≤ 41 * q)
    (p0 : 0 < gate2ExactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ M)
    (p1 : 0 < gate2ExactMargin q W WF (41 * q) n₀ n₁ n₃ nᵣ nₑ M) :
    0 < gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M := by
  have eq : (36 * (q : ℤ)) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M =
      ((41 * (q : ℤ)) - H) * gate2ExactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ M +
      ((H : ℤ)-5*q) * gate2ExactMargin q W WF (41 * q) n₀ n₁ n₃ nᵣ nₑ M := by
    unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
    push_cast; ring
  by_contra! hle
  have hL : 36 * (q : ℤ) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ)-5*q := by omega
  have h2 : 0 ≤ 41 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ)-5*q ∨ 0 < 41 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega

def Gate2Pass (q : ℕ) (t n₀ n₁ n₃ nₑ L M : ℤ) : Prop :=
  0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ L M ∧
  0 < gate2EncodedMargin q true t n₀ n₁ n₃ nₑ L M

theorem gate2_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ nₑ L M : ℕ) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ L M) :
    100000*t+227771*n₀+130566*n₁+241563*L+200000*M ≤ 29989006000+119716*n₃ := by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ L M
  · have h1 := hfail h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ L M ≤ 0 := le_of_not_gt h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega

def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 23475 ∧
    E.card ≤ 2097152 * (41 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 164361701 * q) ∧
    weightedSupportDegree Q wY ≤ 24788475102 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (4993 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 171178224)

theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 14715 ≤ W) (r : q * 14715 ≤ T + 1) :
    (linearDimension 1048575 W 2190 q T 14715 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 29837348 - q * 235422559996) -
        (((T : ℤ) + 1) * 246858179059255265 - q * 2437748516443086138815) := by
  have ss := dimension_eq_moments 1048575 W 2190 q T 14715 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 14710 ≤ W - WF) (r : q * 14710 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 2189 q (T - H) 14710 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 29813874 - q * 235155612320) -
        (((T : ℤ) - H + 1) * 246578264439299639 - q * 2434153447250990666630) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 2189 q (T - H) 14710 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g2_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

theorem gate2_local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
    (∑ i : I, gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
      gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card := by
  dsimp only
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      gate2LocalCost q T H (gate2Depth f i) (f.k i) =
      (if i ∈ s0 then gate2LocalCost q T H 0 0 else 0) +
      (if i ∈ s1 then gate2LocalCost q T H 4993 1 else 0) +
      (if i ∈ s2e then gate2LocalCost q T H 4993 2 else 0) +
      (if i ∈ s2r then gate2LocalCost q T H 5167 2 else 0) +
      (if i ∈ s3 then gate2LocalCost q T H 6263 3 else 0) +
      (if i ∈ Joint47 f then gate2LocalCost q T H 9986 1-gate2LocalCost q T H 4993 1 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    by_cases hj : i ∈ Joint47 f
    · have hki := joint_one47 hj
      have nr := notreg (by omega)
      simp [s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
    interval_cases hki : f.k i
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
    · by_cases hr : i ∈ regular f <;> simp [s0, s1, s2e, s2r, s3, hki, hr, gate2Depth,hj]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem gate2_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5550000)
    (L:ℕ) (Az : Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many : A6430 ≤ Az.card) (forced : three f ⊆ Az) (joint:Joint47 f ⊆ Az)
    :
    gate2Weight f L < ∑ i : I, if i ∈ Az then 2 * fitOrder (gate2Depth f i) (f.k i) 6527 else 2 * gate2Miss f i := by
  have hsplit (i : I) :
      ((if i ∈ Az then 2 * fitOrder (gate2Depth f i) (f.k i) 6527 else 2 * gate2Miss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (348 : ℤ) else 0) +
        (if i ∈ three f then (2540 : ℤ) else 0) +
        (if i ∈ Az then (9986 : ℤ) + (if f.k i = 0 then 3068 else 0) else 0) +
        (if i ∈ Joint47 f then (9986:ℤ) else 0) := by
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    by_cases hj : i ∈ Joint47 f
    · have hki := joint_one47 hj
      have nr := notreg (by omega)
      have hA:=joint hj
      simp [hA,nr,three,hki,gate2Depth,fitOrder,hj]
    by_cases hA : i ∈ Az
    · interval_cases hki : f.k i
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, fitOrder,hj]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, fitOrder,hj]
      · by_cases hr : i ∈ regular f <;> simp [hA, hr, three, hki, gate2Depth, fitOrder,hj]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, fitOrder,hj]
    · have n3 : i ∉ three f := fun h3 => hA (forced h3)
      by_cases hr : i ∈ regular f <;> simp [hA, hr, n3, gate2Miss,hj]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * fitOrder (gate2Depth f i) (f.k i) 6527 else 2 * gate2Miss f i : ℕ) : ℤ) =
      348 * ((regular f).card : ℤ) + 2540 * ((three f).card : ℤ) + 9986 * (Az.card : ℤ) +
      3068 * ((Az.filter fun i => f.k i = 0).card : ℤ) + 9986*((Joint47 f).card:ℤ) := by
    rw [Nat.cast_sum]
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring

  apply Int.ofNat_lt.mp
  rw [hsum]
  unfold gate2Weight A6430 at *
  omega

theorem gate2_rooms_aux (wf nr n₃ L M:ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5550000)
    (hnr : 2097152 - 7152 - 179966 ≤ nr) :
    let W := 9986 * 1479141 + 348 * nr + 3068 * L + 2540 * n₃ + 9986*M - 1
    1048575 * 14715 ≤ W ∧ 1048575 * 14710 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

theorem gate2_wmax_aux (wf nr n₃ L M Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5550000)
    (hn₃ : n₃ ≤ 5070) (hL:L≤7152) (hM:M≤7152)
    (hwt : Wq + 348 * nr ≤
      (9986 * 1479141 + 348 * nr + 3068 * L + 2540 * n₃ + 9986*M -1) +
        2190 * (wf - 1048574)) :
    Wq ≤ 24788475102 := by
  omega

def gateWitness (q : ℕ) : CapWitness :=
  ⟨true,797,7932267725,200,164,430402,10036150447,(if q=1 then 7932362285 else 15864724570),0,0⟩

open B6407NativeLabelAssembly
theorem pay47 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (1650000000000000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (1649999999900000000*q) :=
    SliceTicket.lineOrder Q 4993 23475 (164361701*q) 24788475102 171178224
      (gateWitness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S \ E,fun _ => 1649999999900000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega

end JointFar47
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace JointFar47

theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5550000)
    (height : mixed q f.F ≤ 41 * q) (kcap : ∀ i, f.k i ≤ 3)
    (lower : 5*q ≤ mixed q f.F) (n0 : count f.k 0 ≤ 7152)
    (pCap : count f.k 0 + count f.k 1 ≤ 7152)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 179966)
    (vCap : (three f).card ≤ 5070)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (joint:∀z∈S,Joint47 f ⊆ Az z)
    (L:ℕ) (hL:L≤ count f.k 0)
    (low:∀ z∈S,L≤((Az z).filter fun i=>f.k i=0).card)
    (unitfit:∀ z∈S,∀ i,f.k i=0 → i∈Az z → (fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z ≠ 0)
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 64000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      (100000*(f.WF-5242874)+227771*count f.k 0+130566*count f.k 1+241563*L+200000*(Joint47 f).card ≤ 29989006000+119716*count f.k 3) := by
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
  by_cases hpass : Gate2Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card L (Joint47 f).card
  · left
    let H := mixed q f.F
    let T := 164271911 * q
    let W := gate2Weight f L
    have capM : (Joint47 f).card≤7152 := by
      have l : (Joint47 f).card≤ count f.k 1 := Finset.card_le_card
        (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,joint_one47 hi⟩)
      omega
    have hWint : (W : ℤ) =
        9986 * A6430 - 1 + 348 * ((regular f).card : ℤ) +
        3068 * L + 2540 * (count f.k 3 : ℤ) + 9986*((Joint47 f).card:ℤ) := by
      dsimp only [W, gate2Weight, A6430]
      rw [h3eq]
      omega
    have hWFint : ((f.WF - 5242874 : ℕ) : ℤ) + 5242874 = (f.WF : ℤ) := by omega
    have hp0 : 0 < gate2ExactMargin q W f.WF (5 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card := by
      have he := gate2_exact_endpoint q hq false (f.WF - 5242874 : ℕ) L (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card hpart
      rw [ite_eq_right Bool.false_ne_true, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.1
    have hp1 : 0 < gate2ExactMargin q W f.WF (41 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card := by
      have he := gate2_exact_endpoint q hq true (f.WF - 5242874 : ℕ) L (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card hpart
      rw [ite_eq_left rfl, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.2
    have hpos : 0 < gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card :=
      gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card
        (by rcases hq with rfl | rfl <;> decide) lower height hp0 hp1
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 179966 := by rw [← h3eq]; exact evCap
    have hRegLo : 2097152 - 7152 - 179966 ≤ (regular f).card := by omega
    obtain ⟨hsr, hcr, hWle⟩ := gate2_rooms_aux f.WF (regular f).card (three f).card L (Joint47 f).card wfLo wfHi hRegLo
    have hrt : q * 14715 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 14710 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate2LocalCost q T H (gate2Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f i) 2190 q T) : ℤ) -
            Fintype.card (Seeds (gate2Depth f i - f.k i) 2189 q (T - H)) := by
      have hd : gate2Depth f i ≤ 9986 := by unfold gate2Depth; split_ifs <;> omega
      have hr1 : q * (2190 + 2 * gate2Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (2189 + 2 * (gate2Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate2Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate2Depth f i) 2190 q T hr1
      have b := seeds_exact (gate2Depth f i - f.k i) 2189 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 2190 q T 14715 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 2189 q (T - H) 14710 (by decide) hcr).2
    have hse := gate2_src_linear_eq W q T hsr hrt
    have hce := gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f r.val = 5167 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2190 174 14715 (T + 2190 * H))) =
          (regular f).card * (feeRows 5167 2190 174 14715 * (T + 2190 * H + 1)) := by
      have heq (r : R) :
          Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2190 174 14715 (T + 2190 * H)) =
            feeRows 5167 2190 174 14715 * (T + 2190 * H + 1) := by
        rw [hRdepth r, B6402RegularSystem.card_tests 5167 2190 174 14715 _ (by decide) (by decide)]
        rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
    have hx : Fintype.card ({i : I // f.k i = 0} × Box 6527 (T+15244*H)) =
        count f.k 0 * (21304128 * (T+15244*H+1)) := by
      rw [Fintype.card_prod,box_card,Fintype.card_subtype]
      rfl
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 2190 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2190 174 14715 (T + 2190 * H))) +
          Fintype.card ({i : I // f.k i = 0} × Box 6527 (T+15244*H)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 2189 q (T - H) 14710) <
        Fintype.card (TotalSlots wY W 2190 q T 14715) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 2189 q (T - H)) := by
      rw [f.fw, hTestsSum,hx]
      have hlin : (linearDimension wY (W - f.WF) 2189 q (T - H) 14710 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 5167 2190 174 14715 : ℤ) * ((T : ℤ) + 2190 * H + 1) +
            (count f.k 0:ℤ)*21304128*((T:ℤ)+15244*H+1)) <
          (linearDimension wY W 2190 q T 14715 1 : ℤ) := by
        rw [gate2_local_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 2189 q (T - H) 14710 2 : ℤ) + _ <
          (linearDimension 1048575 W 2190 q T 14715 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T, H, W, exc2] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      have hcast : (((regular f).card * (feeRows 5167 2190 174 14715 * (T + 2190 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 5167 2190 174 14715 : ℤ) * ((T : ℤ) + 2190 * H + 1) := by
        push_cast; ring
      have hcast2 : (((count f.k 0 * (21304128 * (T+15244*H+1)) : ℕ) : ℤ)) =
          (count f.k 0:ℤ)*21304128*((T:ℤ)+15244*H+1) := by
        push_cast; ring
      omega
    have law (i:I) (_ : f.k i=0) (G:ContactPoly (Polynomial K)) (gd:G.natDegree≤2190)
        (gi:contactDeriv G=0) (gz:mixed q G≤ T)
        (tests:TangentTests f.F G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 2190 6527) :
        PowerLaw f.F G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 2190 6527 := by
      have room:T+2190*H+H< Fintype.card K := by
        rw [BF64.card_ext3]
        unfold T H
        rcases hq with rfl|rfl <;> omega
      exact power_law f.F G _ _ (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i)
        (show mixed q f.F ≤ H from le_rfl) gz room f.slope gd (by decide) f.invariant gi tests
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := capture47
      (w := wY) (W := W) (WF := f.WF) (s := 2190) (q := q) (T := T) (H := H) (J := 14715) (d := 6527)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 174) (regular f) 174
      (fun i hi => ⟨⟨i, hi⟩, rfl, rfl⟩)
      (fun i hi => by
        by_cases hr : i ∈ regular f
        · exact ⟨⟨i, hr⟩, rfl, by simp [gate2Miss, hr]⟩
        · exact (hi (by simp [gate2Miss, hr])).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => (Finset.mem_filter.mp r.property).2.1)
      (fun r => (Finset.mem_filter.mp r.property).2.2) law hsurp
    have hEcard : E.card ≤ 2097152 * (41 * q) := by
      have hRle : Fintype.card R ≤ 2097152 := by
        rw [hRcard]; exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
      exact exc.trans (Nat.mul_le_mul hRle height)
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 164361701 * q := by
      intro j a
      have : T + 2190 * H ≤ 164361701 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 24788475102 := by
      have h1 : weightedSupportDegree Q wY + 348 * (regular f).card ≤
          W + 2190 * (f.WF - 1048574) := by simpa only [show wY - 1 = 1048574 by decide] using wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card L (Joint47 f).card (weightedSupportDegree Q wY) wfLo wfHi vCap (hL.trans n0) capM h1
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (unitfit z hz) (gate2_load f kcap wfLo wfHi L (Az z) (low z hz) (many z hz) (forced z hz) (joint z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (4993 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 171178224 := by
      intro z hz
      have hsite (i : I) (hi:i∈Az z) :
          (9986 : ℤ) + 2190 * B6402ResidualGap.charge (f.k i) +
            (if i ∈ three f then (2540 : ℤ) else 0) + (if i ∈ Joint47 f then (9986:ℤ) else 0) - (if f.k i=0 then (1269 : ℤ) else 0) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o := ord i (fun hk h => unitfit z hz i hk hi (by rw [h, eval_zero]))
        have hk := kcap i
        have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
        unfold payOrder resultantOrder gate2Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        by_cases hj : i ∈ Joint47 f
        · have h:=joint_one47 hj
          have nr:=notreg (by omega)
          simp [h,hj,three,nr] at o ⊢
          omega
        interval_cases h : f.k i
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
        · by_cases hr : i ∈ regular f <;> simp [h, hr, three,hj] at o ⊢ <;> omega
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
      have hsumL := Finset.sum_le_sum (fun i hi => hsite i hi)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (forced z hz),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (joint z hz),
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg := charge_gap_identity f kcap (Az z)
      have hgg := gapHi z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) + 348 * ((regular f).card : ℤ) ≤
          (9986 * A6430 - 1 + 348 * ((regular f).card : ℤ) +
            3068 * L + 2540 * ((three f).card : ℤ) + 9986*((Joint47 f).card:ℤ)) +
          2190 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr wt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        linarith only [this]
      push_cast at hsumL ⊢
      change _ ≤ (171178224 : ℤ)
      dsimp only [A6430] at hintW ⊢
      have aa : ((Az z).filter fun i=>f.k i=0).card ≤ count f.k 0 := by
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      omega
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card L (Joint47 f).card hpass

end JointFar47
end
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end

section
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407LowTangent
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


open B6407NativeLabelAssembly B6407NativePlace B6407GateOrdinary B6430StrongFourthGates
open B6402MixedDegree
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)

section
theorem joint_gate47 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) {f:Model u₀ u₁ q} (win:ResidualWindow f)
    {V:Finset K} {P:K→ K[X]} {Az:K→ Finset I}
    (lab:∀ z∈V, Labels47 f P Az (@GTame47) z)
    (gap:∀z∈V,G_val f.WF f.k (Az z)<62001) :
    ∃U⊆V,(∀z∈U,∀d:NativeAt f z (P z) (Az z),Fits1 d.D (Joint47 f).card) ∧
      FamilyPayment u₀ u₁ q (V\U) P Az (1650000000000000000*q) := by
  let pass (z:K):Prop:=∀ d:NativeAt f z (P z) (Az z),Fits1 d.D (Joint47 f).card
  let U:=V.filter pass
  let W:=V\U
  have sub:W⊆V:=Finset.sdiff_subset
  refine ⟨U,Finset.filter_subset _ _,fun z h=>(Finset.mem_filter.mp h).2,?_⟩
  by_cases ne:W.Nonempty
  · let hits z:=((Az z).filter fun i=>f.k i=0).card
    obtain ⟨z,hz,low⟩:=Finset.exists_min_image W hits ne
    have cap (i:I) : f.k i≤3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    obtain ⟨d,s,t⟩:=lab z (sub hz)
    obtain ⟨tc,pCap,rCap,_⟩:=t.1.bound
    have wh:f.WF≤5550000:=by rw [d.weight] at tc;omega
    obtain ⟨n0,n1,_,n3⟩:=same_counts d cap
    rw [n0,n1] at pCap
    rw [n3] at rCap
    have ev := win.charge
    rw [←charge_regular_6430] at ev
    let d (y:K) (hy:y∈W):NativeAt f y (P y) (Az y):=Classical.choose (lab y (sub hy))
    have deg (y:K) (hy:y∈W):(P y).natDegree≤ wY := by
      rw [← (d y hy).message]
      exact (d y hy).D.hPdeg
    have van (y:K) (hy:y∈W):evalContact (evalZContact f.F y) (P y)=0 := by
      have h := (d y hy).D.hFvan
      rw [←KerD45Data.F,(d y hy).contact,(d y hy).message] at h
      exact h
    have many (y:K) (hy:y∈W): A6430≤(Az y).card := by
      rw [←(d y hy).fitSet]
      exact (d y hy).D.hAz_card
    have agree (y:K) (hy:y∈W) (i:I):
        i∈Az y ↔ (P y).eval (BinaryIRSProfile.domain i)=u₀ i+y^q*u₁ i := by
      have h := (d y hy).fullFits i
      rw [(d y hy).fitSet,(d y hy).message,(d y hy).received] at h
      exact h
    have forced (y:K) (hy:y∈W) : three f ⊆ Az y := by
      intro i hi
      rw [← (d y hy).fitSet]
      exact (d y hy).forcedFits i (by rw [(d y hy).orders];exact (Finset.mem_filter.mp hi).2)
    have unitfit (y:K) (hy:y∈W) (i:I) (hk:f.k i=0) (hit:i∈Az y) :
        (fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval y ≠ 0 :=
      fit_unit (d y hy) i hk hit
    have gapHi (y:K) (hy:y∈W) : G_val f.WF f.k (Az y)≤64000 := by
      have:=gap y (sub hy)
      omega
    have lcap:hits z≤ count f.k 0 := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    have fail : ¬pass z := fun hp => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_filter.mpr ⟨sub hz,hp⟩)
    have ana (d':NativeAt f z (P z) (Az z)) : d'.D.a0=hits z := by
      unfold KerD45Data.a0 hits
      rw [d'.fitSet,d'.orders]
    have lowh:=quartic_lower q f.F f.quartic
    by_cases small:count f.k 0≤680
    · rcases JointNear47.gate2_either_cert_or_plane hq f win.lower wh win.height
        cap lowh small pCap (by omega) rCap W P Az deg van many agree forced (fun y hy=>joint_hits47 (d y hy)) (hits z)
          lcap low unitfit gapHi with pay|ok
      · exact JointNear47.pay47 hq pay
      exfalso
      apply fail
      intro d'
      obtain ⟨a,b,_,c⟩:=same_counts d' cap
      unfold Fits1
      rw [d'.weight,a,b,c,ana d']
      exact Or.inl ⟨small,ok⟩
    · rcases JointFar47.gate2_either_cert_or_plane hq f win.lower wh win.height
        cap lowh (by omega) pCap (by omega) rCap W P Az deg van many agree forced (fun y hy=>joint_hits47 (d y hy)) (hits z)
          lcap low unitfit gapHi with pay|ok
      · exact JointFar47.pay47 hq pay
      exfalso
      apply fail
      intro d'
      obtain ⟨a,b,_,c⟩:=same_counts d' cap
      unfold Fits1
      rw [d'.weight,a,b,c,ana d']
      exact Or.inr ⟨by omega,ok⟩
  · have eq:V\U=∅:= Finset.not_nonempty_iff_eq_empty.mp ne
    rw [eq]
    refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,Finset.empty_subset _,fun i=>Fin.elim0 i,?_⟩
    simp
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
open LinearJet.Pencil.Reduced

theorem close_side_joint47 (done:Bound47Joint) (hq:q=1∨q=2) (win:ResidualWindow g)
    (rate cap:ℕ) (pc:rate+600000000000000000≤ cap)
    (W:Finset K) (side: ((∀z∈W, Labels47 g P Az (@GTame47) z) ∧
        (∀ z∈W,∀d:NativeAt g z (P z) (Az z),Tangent47.Fits1 d.D (Tangent47.Joint47 g).card) ∧ rate=1700000000000000000) ∨
      ((∀z∈W, Labels47 g P Az (@AbInput47) z) ∧ rate=280000000000000000)) :
    FamilyPayment u₀ u₁ q W P Az (cap*q) := by
  by_cases large:10000000000000000≤ W.card
  case neg =>
    apply small_payment47
    rcases hq with rfl|rfl <;> omega
  obtain ⟨A,card,clean⟩:=N47.clean47 g win.lower win.weightCap
  let T:=W \ A
  have t:T⊆W:=Finset.sdiff_subset
  have tc : W.card≤ T.card+21000000000 := by
    have := Finset.le_card_sdiff A W
    unfold T
    omega
  have lab:((∀z∈T,Labels47 g P Az (@GTame47) z) ∧ rate=1700000000000000000) ∨
      ((∀z∈T,Labels47 g P Az (@AbInput47) z) ∧ rate=280000000000000000) :=
    side.imp (fun a=>⟨fun z h=>a.1 z (t h),a.2.2⟩) (fun a=>⟨fun z h=>a.1 z (t h),a.2⟩)
  obtain ⟨f,hard,wide,l,w,x,al⟩:=pinnedRate47 hq win (Finset.card_pos.mp (by omega:0< T.card))
    (fun z hz=>clean z (Finset.mem_sdiff.mp hz).2) rate lab
  have lin:=f.fullLinear47 hard wide l hq (by omega)
  obtain ⟨U,sub,k,loss,⟨j⟩⟩:=f.linearJet hq (by omega) lin
  have hd:=hard.restrict sub
  have wd:=wide.restrict sub
  let a:=x.restrict sub
  obtain ⟨p⟩:=j.pencil hd (by omega)
  obtain ⟨u⟩:=p.flatFamily hd hq k
  obtain ⟨v⟩:=p.reduced
  obtain ⟨B,hb,hside⟩:=reserve a p rate
    (al.imp (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩) (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩))
  have okg : rate=1700000000000000000 → ∀z h,Tangent47.Fits1 (a.d z h).D (Tangent47.Joint47 g).card := by
    intro eq z h
    rcases side with ⟨_,fit,_⟩|⟨_,bad⟩
    · exact fit z (t (sub h)) _
    omega
  obtain ⟨r,ch⟩:=v.choose_anchor47 _ wd hq u a B hb
  obtain ⟨M,subm,d,ok⟩:=r.admit hq wd ch
  obtain ⟨D,sb,skin,pool⟩:=done hq hd wd win a rate (hside.imp_left (fun h=>⟨h.1,okg h.2,h.2⟩)) r ch M ok
  have xu:D⊆U:=fun z h=>(r.good z (subm (sb h))).mem
  have e:W.card≤ D.card+rate+30000000000000000:=by have:=r.loss;omega
  apply Pay47.pool_curve_cost47 hq ((xu.trans sub).trans t) rate cap pc e r.tag47 pool
  intro y hy
  obtain ⟨R,H,J,n,c⟩:=r.cohort y (subm (sb hy))
  refine ⟨R,H,J,n,?_⟩
  intro z hz h
  rw [←a.eq z (xu hz)]
  exact c z (subm (sb hz)) ((r.tags (subm (sb hz)) (subm (sb hy))).mp h)

theorem close_joint47 (done:Bound47Joint) : Close47 := by
  intro u₀ u₁ q hq g win S P Az _ gap W ws _ cap side
  rcases side with ⟨gl,rfl⟩|⟨ab,rfl⟩
  · obtain ⟨U,sub,fit,pay⟩:=Tangent47.joint_gate47 hq win gl (fun z hz=>gap _ (ws hz))
    have p:=close_side_joint47 (P:=P) (Az:=Az) done hq win 1700000000000000000 2330000000000000000 (by decide)
      U (Or.inl ⟨fun z h=>gl z (sub h),fit,rfl⟩)
    rw [show 3980000000000000000*q=2330000000000000000*q+1650000000000000000*q by omega]
    exact combine47 sub p pay
  · exact close_side_joint47 done hq win 280000000000000000 890000000000000000 (by decide)
      W (Or.inr ⟨ab,rfl⟩)

end
end Family47
end
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
open LinearJet.Pencil.Reduced Sphere47

theorem cover_on_poles : CoverJoint47 := by
  intro u₀ u₁ q S g P Az f w j p v B U u x hq win all sz
  unfold Tloss47
  rw [(x.d u.z u.hz.mem).orders]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,hk,ht⟩:=Finset.mem_filter.mp hi
  exact u.tjoint47 x hq win all sz i hk ht

theorem close_main47 : Close47 := close_joint47 (finishJoint47 cover_on_poles)
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
