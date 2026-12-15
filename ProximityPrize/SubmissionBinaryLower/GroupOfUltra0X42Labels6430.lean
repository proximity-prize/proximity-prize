import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearFast6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows

-- Source unit SparseNumbers44.lean
section UnitOfSparseNumbers44
namespace ProximityPrize.SubmissionBinaryLower.BinaryHighFactor6410

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

/-- The order-three cap follows the available weight in the two shorter windows. -/
theorem sparse44_0 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    0 < bandSurplus 59988 5301174 q (41*q+1) := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem sparse44_1 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    0 < bandSurplus 58300 5298194 q (41*q+1) := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem sparse44_2 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    0 < bandSurplus 55320 5293074 q (41*q+1) := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem sparse44_3 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    0 < bandSurplus 50200 5284244 q (41*q+1) := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem sparse44_4 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    0 < bandSurplus 41370 5269044 q (41*q+1) := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem sparse44_5 {q : ℕ} (hq : q = 1 ∨ q = 2) :
    0 < bandSurplus 26170 5242874 q (41*q+1) := by
  rcases hq with rfl | rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.BinaryHighFactor6410
end UnitOfSparseNumbers44

-- Source unit SparseWidth44.lean
section UnitOfSparseWidth44
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common
open B6402HardFactor B6402MixedDegree B6402PrimarySystem B6402LocalInput P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (G_val resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open B6407LabelFibre (exceptional leading leading_ne leading_seed_cap order_three_fits order_three_exceptional)
open B6407TangentInterpolation (pivot pivot_exists pivot_degree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- A single degree-preserving specialization suffices to bound the number of
triple sites. We lose only the slope and resultant zeros, at any mixed height. -/
theorem sparse_width44 {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020) (seed : wYZ q f.F≤1902)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    S.card ≤ 19020 ∨ B6407GateOrdinary.count f.k 3 ≤ f.WF - 5242874 := by
  classical
  let f₀ := f.F.coeff 0
  let f₁ := f.F.coeff 1
  have ne : f₁≠0 := by
    change f.F.coeff 1≠0
    rw [←f.slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
  obtain ⟨_,_,rel⟩ := resY_f0_f1_ne_zero_of_irred_deg1 f.F f.lifted f.slope (by rw [f.quartic]; decide)
  rw [f.quartic] at rel
  let R := resultant f₀ f₁ 5 4
  have Rn : R≠0 := resultant_54_ne_zero (f.degree 0) f.quartic ne rel
  have h0 : ∀ j a,((f₀.coeff j).coeff a).natDegree≤1902 := fun j a => natDegree_Z_le_of_wYZ seed 0 j a
  have h1 : ∀ j a,((f₁.coeff j).coeff a).natDegree≤1902 := fun j a => natDegree_Z_le_of_wYZ seed 1 j a
  let B₂ := S.filter fun z => (evalZBiPoly f₁ z).natDegree≠4
  let B₃ := S.filter fun z => R.map (evalRingHom z)=0
  have c₂ : B₂.card≤1902 := by
    simpa only [B₂,show f₁.natDegree=4 from f.quartic] using card_evalZBiPoly_natDegree_lt_le f₁ ne h1 S
  have c₃ : B₃.card≤9*1902 := card_evalZ_poly_eq_zero_le R Rn
    (degZ_resultant_biPoly_le f₀ f₁ 5 4 1902 h0 h1) S
  by_cases inside : S ⊆ B₂ ∪ B₃
  · have card := (Finset.card_le_card inside).trans (Finset.card_union_le _ _)
    left
    omega
  right
  obtain ⟨z,mem,absent⟩ := Finset.not_subset.mp inside
  have out₂ : z ∉ B₂ := fun h => absent (Finset.mem_union.mpr (Or.inl h))
  have out₃ : z ∉ B₃ := fun h => absent (Finset.mem_union.mpr (Or.inr h))
  have quart : (evalZBiPoly f₁ z).natDegree=4 := by
    by_contra h
    exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
  have hzR : R.map (evalRingHom z)≠0 := fun e => out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
  have r : resultant (evalZBiPoly f₀ z) (evalZBiPoly f₁ z) 5 4≠0 := by
    have e := resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
    change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
    rw [←Polynomial.coe_mapRingHom,←e] at hzR
    simpa only [evalZBiPoly] using hzR
  let fit : ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i :=
    fun i hi => (agree z mem i).mp hi
  let d := B6407ZeroMiddle.retained_data f lo hi z (P z) (Az z)
    (pd z mem) (pa z mem) fit (van z mem) quart r
  let D := d.val
  have count : B6407GateOrdinary.count f.k 3 ≤ D.n3 := by
    unfold B6407GateOrdinary.count KerD45Data.n3
    rw [show D.k = f.k from d.property.2.1]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.ge⟩
  have bound := D.n3_2nt_le
  change D.n3 + 2 * D.nt ≤ D.W_F + 1 - 5242875 at bound
  have wt : D.W_F = f.WF := d.property.1
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfSparseWidth44

-- Source unit Ultra0X42Arithmetic6430.lean
section UnitOfUltra0X42Arithmetic6430
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402LocalMoments B6402DimensionBudget
open B6407TotalDegree B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "I" => BinaryIRSProfile.Index

def depth (k : ℕ) : ℕ :=
  if k = 0 then 1218 else if k = 1 then 1054 else if k = 2 then 890 else 1018

def sourceWeight (t v : ℕ) : ℕ := 2677089315 + 584 * v - 164 * t

noncomputable def orderCount (k : I → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => k i = j).card

theorem sourceWeight_cast (t v : ℕ) (ht : t ≤ 629145) :
    (sourceWeight t v : ℤ) = 2677089315 - 164 * (t : ℤ) + 584 * (v : ℤ) := by
  unfold sourceWeight
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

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

private theorem source_rank0 :
    rankKerD 1218 464 = 574914299 ∧ localMoment 1218 464 = 561600716782 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank1 :
    rankKerD 1054 464 = 419454025 ∧ localMoment 1054 464 = 364626786090 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank2 :
    rankKerD 890 464 = 288980135 ∧ localMoment 890 464 = 220324152870 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank3 :
    rankKerD 1018 464 = 388672999 ∧ localMoment 1018 464 = 328723990182 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank0 :
    rankKerD 1218 463 = 573887293 ∧ localMoment 1218 463 = 560378988890 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank1 :
    rankKerD 1053 463 = 417854053 ∧ localMoment 1053 463 = 362800202540 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank2 :
    rankKerD 888 463 = 287058388 ∧ localMoment 888 463 = 218371749140 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank3 :
    rankKerD 1015 463 = 385494564 ∧ localMoment 1015 463 = 325129804356 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def localCost (q T H k : ℕ) : ℤ :=
  (rankKerD (depth k) 464 : ℤ) * ((T : ℤ) + 1) - q * localMoment (depth k) 464 -
    ((rankKerD (depth k - k) 463 : ℤ) * ((T : ℤ) - H + 1) -
      q * localMoment (depth k - k) 463)

private def groupedCost (q T H : ℕ) (n₀ n₁ v : ℤ) : ℤ :=
  let c := localCost q T H 2
  2097152 * c + n₀ * (localCost q T H 0 - c) + n₁ * (localCost q T H 1 - c) +
    v * (localCost q T H 3 - c)

private theorem grouped_cost (q T H : ℕ) (k : I → ℕ) (cap : ∀ i, k i ≤ 3) :
    (∑ i, localCost q T H (k i)) =
      groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3) := by
  let c := localCost q T H 2
  have term (i : I) :
      localCost q T H (k i) =
      c + (if k i = 0 then localCost q T H 0 - c else 0) +
        (if k i = 1 then localCost q T H 1 - c else 0) +
        (if k i = 3 then localCost q T H 3 - c else 0) := by
    have hk := cap i
    interval_cases k i <;> simp [c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryIRSProfile.card_index,
    orderCount, groupedCost, c]
  rfl

namespace Low35

private theorem source_early :
    affineMoments 1048575 464 2455 465 =
      ![108345, 33514720, 0, 35142680766640, 12238438576982380, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_full :
    affineMoments 1048575 464 2455 2455 =
      ![1032700, 1382611340, 0, 1449771454863620, 2396752221662401100, 0, 0, 0] := by
  apply extendPairReceipt 1048575 464 2455 465 995 0 464 0 465 0 0 (by decide) _ _ source_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_moments :
    moments 1048575 464 2455 =
      (1032700, 1382611340, 1449771454863620, 2396752221662401100) := by
  rw [moments_eq_affineMoments, source_full]
  rfl

private theorem cofactor_early :
    affineMoments 1048575 463 2450 464 =
      ![107880, 33298960, 0, 34916440332520, 12133463015550700, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_full :
    affineMoments 1048575 463 2450 2450 =
      ![1028391, 1374023728, 0, 1440766701069703, 2377008035734903060, 0, 0, 0] := by
  apply extendPairReceipt 1048575 463 2450 464 993 0 463 0 464 0 0 (by decide) _ _ cofactor_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_moments :
    moments 1048575 463 2450 =
      (1028391, 1374023728, 1440766701069703, 2377008035734903060) := by
  rw [moments_eq_affineMoments, cofactor_full]
  rfl

private def sourceDimension (q T : ℕ) (W : ℤ) : ℤ :=
  (W + 1) * (((T : ℤ) + 1) * 1032700 - q * 1382611340) -
    (((T : ℤ) + 1) * 1449771454863620 - q * 2396752221662401100)

private def cofactorDimension (q T H : ℕ) (W WF : ℤ) : ℤ :=
  (W - WF + 2) * (((T : ℤ) - H + 1) * 1028391 - q * 1374023728) -
    (((T : ℤ) - H + 1) * 1440766701069703 - q * 2377008035734903060)

private def margin (q H : ℕ) (W WF n₀ n₁ v : ℤ) : ℤ :=
  let T := 4524000 * q
  sourceDimension q T W - cofactorDimension q T H W WF - 2 * groupedCost q T H n₀ n₁ v

private theorem endpoint_positive (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ v : ℕ) (lower : 0 ≤ t) (gap : 432000 + 0 * v ≤ t + 4 * n₀ + 2 * n₁) :
    0 < margin q ((if upper then 41 else 0) * q)
      (2677089315 - 164 * (t : ℤ) + 584 * (v : ℤ)) ((t : ℤ) + 5242874) n₀ n₁ v := by
  have hl : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast lower
  have hg : 432000 + 0 * (v : ℤ) ≤ (t : ℤ) + 4 * (n₀ : ℤ) + 2 * (n₁ : ℤ) := by
    exact_mod_cast gap
  have hn₀ : 0 ≤ (n₀ : ℤ) := by positivity
  have hn₁ : 0 ≤ (n₁ : ℤ) := by positivity
  have hv : 0 ≤ (v : ℤ) := by positivity
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [margin, sourceDimension, cofactorDimension, groupedCost, localCost, depth,
      source_rank0.1, source_rank0.2, source_rank1.1, source_rank1.2, source_rank2.1,
      source_rank2.2, source_rank3.1, source_rank3.2, cofactor_rank0.1, cofactor_rank0.2,
      cofactor_rank1.1, cofactor_rank1.2, cofactor_rank2.1, cofactor_rank2.2,
      cofactor_rank3.1, cofactor_rank3.2] <;>
    linarith only [hl, hg, hn₀, hn₁, hv]

private theorem margin_positive (q H : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 41 * q)
    (t n₀ n₁ v : ℕ) (ht : t ≤ 629145) (lower : 0 ≤ t) (gap : 432000 + 0 * v ≤ t + 4 * n₀ + 2 * n₁) :
    0 < margin q H (sourceWeight t v) (t + 5242874 : ℕ) n₀ n₁ v := by
  let M := fun H => margin q H (sourceWeight t v) (t + 5242874 : ℕ) n₀ n₁ v
  have p0 : 0 < M 0 := by
    simpa only [M, sourceWeight_cast t v ht, Nat.cast_add, Nat.cast_ofNat, Bool.false_eq_true,
      ite_false, zero_mul] using endpoint_positive q hq false t n₀ n₁ v lower gap
  have p1 : 0 < M (41 * q) := by
    simpa only [M, sourceWeight_cast t v ht, Nat.cast_add, Nat.cast_ofNat, ite_true] using
      endpoint_positive q hq true t n₀ n₁ v lower gap
  have eq : (41 * (q : ℤ)) * M H =
      (41 * (q : ℤ) - H) * M 0 + (H : ℤ) * M (41 * q) := by
    unfold M margin sourceDimension cofactorDimension groupedCost localCost
    push_cast
    ring
  have h₀ : 0 ≤ 41 * (q : ℤ) - H := by omega
  have h₁ : 0 ≤ (H : ℤ) := by positivity
  have hp : 0 < 41 * (q : ℤ) := by omega
  have hR : 0 < (41 * (q : ℤ) - H) * M 0 + (H : ℤ) * M (41 * q) := by
    rcases (show 0 < (H : ℤ) ∨ 0 < 41 * (q : ℤ) - H by omega) with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
    · exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
  have hpM : 0 < (41 * (q : ℤ)) * M H := by rw [eq]; exact hR
  exact pos_of_mul_pos_right hpM hp.le

private theorem source_linear (W q T : ℕ) (hW : 1048575 * 2454 ≤ W) (r : q * 2454 ≤ T + 1) :
    (linearDimension 1048575 W 464 q T 2454 1 : ℤ) = sourceDimension q T W := by
  have h := dimension_eq_moments 1048575 W 464 q T 2454 1 (by decide) (by decide) hW r
  dsimp only at h
  rw [source_moments] at h
  dsimp only at h
  zify at h
  unfold sourceDimension
  linear_combination h

private theorem cofactor_linear (W WF q T H : ℕ) (hWF : WF ≤ W) (hT : H ≤ T)
    (hW : 1048575 * 2449 ≤ W - WF) (r : q * 2449 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 463 q (T - H) 2449 2 : ℤ) =
      cofactorDimension q T H W WF := by
  have h := dimension_eq_moments 1048575 (W - WF) 463 q (T - H) 2449 2
    (by decide) (by decide) hW r
  dsimp only at h
  rw [cofactor_moments] at h
  dsimp only at h
  zify [hWF, hT] at h
  unfold cofactorDimension
  linear_combination h

/-- With the large-gap profile inequality, the source has strictly more
columns than the local tests and the possible multiples of the model. -/
theorem slot_surplus (q H WF : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 41 * q)
    (lo : 5242874 ≤ WF) (hl : 5242874 ≤ WF) (hi : WF < 5872020) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (gap : 432000 + 0 * orderCount k 3 ≤ WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1) :
    let W := sourceWeight (WF - 5242874) (orderCount k 3)
    let T := 4524000 * q
    (∑ i, Fintype.card (Seeds (depth (k i)) 464 q T)) +
        Fintype.card (TotalSlots wY (W - WF) 463 q (T - H) 2449) <
      Fintype.card (TotalSlots wY W 464 q T 2454) +
        ∑ i, Fintype.card (Seeds (depth (k i) - k i) 463 q (T - H)) := by
  dsimp only
  let W := sourceWeight (WF - 5242874) (orderCount k 3)
  let T := 4524000 * q
  change (∑ i, Fintype.card (Seeds (depth (k i)) 464 q T)) +
      Fintype.card (TotalSlots wY (W - WF) 463 q (T - H) 2449) <
    Fintype.card (TotalSlots wY W 464 q T 2454) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 463 q (T - H))
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hsW : 1048575 * 2454 ≤ W := by dsimp [W, sourceWeight]; omega
  have hcW : 1048575 * 2449 ≤ W - WF := by dsimp [W, sourceWeight]; omega
  have hWF : WF ≤ W := by omega
  have hsT : q * 2454 ≤ T + 1 := by unfold T; rcases hq with rfl | rfl <;> decide
  have hcT : q * 2449 ≤ T - H + 1 := by unfold T; rcases hq with rfl | rfl <;> omega
  have hloc (i : I) :
      localCost q T H (k i) =
        (Fintype.card (Seeds (depth (k i)) 464 q T) : ℤ) -
          Fintype.card (Seeds (depth (k i) - k i) 463 q (T - H)) := by
    have hd : depth (k i) ≤ 1218 := by unfold depth; split_ifs <;> decide
    have hc := Nat.sub_le (depth (k i)) (k i)
    have hrs : q * (464 + 2 * depth (k i)) ≤ T + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have hrc : q * (463 + 2 * (depth (k i) - k i)) ≤ T - H + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have a := seeds_exact _ _ _ _ hrs
    have b := seeds_exact _ _ _ _ hrc
    unfold localCost
    zify [hT] at a b
    linarith only [a, b]
  have low := (linearDimension_bounds 1048575 W 464 q T 2454 (by decide) hsW).1
  have high := (linearDimension_bounds 1048575 (W - WF) 463 q (T - H) 2449 (by decide) hcW).2
  have hp := margin_positive q H hq height (WF - 5242874) (orderCount k 0) (orderCount k 1)
    (orderCount k 3) (by omega) (by omega) gap
  rw [Nat.sub_add_cancel lo] at hp
  change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
  have hlin : (linearDimension 1048575 (W - WF) 463 q (T - H) 2449 2 : ℤ) +
      2 * (∑ i, localCost q T H (k i)) < (linearDimension 1048575 W 464 q T 2454 1 : ℤ) := by
    rw [source_linear W q T hsW hsT, cofactor_linear W WF q T H hWF hT hcW hcT,
      grouped_cost q T H k cap]
    unfold margin at hp
    dsimp only [T]
    linarith only [hp]
  simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
  change (∑ i, Fintype.card (Seeds (depth (k i)) 464 q T)) +
      Fintype.card (TotalSlots 1048575 (W - WF) 463 q (T - H) 2449) <
    Fintype.card (TotalSlots 1048575 W 464 q T 2454) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 463 q (T - H))
  omega

end Low35

end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end UnitOfUltra0X42Arithmetic6430

-- Source unit Ultra0X42Profiles6430.lean
section UnitOfUltra0X42Profiles6430
/-! Fit-profile identities for the Large depths from the Astra 4
round-three analysis, using the pinned definition of `G_val`. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42

open B6401Params (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (G_val)
open B6402ResidualGap (charge)
open B6407MixedGradedShear (resultantOrder)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 6500

local notation "I" => BinaryIRSProfile.Index

private theorem sum_indicator (k : I → ℕ) (Az : Finset I) (j : ℕ) (c : ℤ) :
    (∑ i ∈ Az, if k i = j then c else 0) = ((Az.filter fun i => k i = j).card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem third_filter (k : I → ℕ) (Az : Finset I) (forced : ∀ i, k i = 3 → i ∈ Az) :
    Az.filter (fun i => k i = 3) = Finset.univ.filter (fun i => k i = 3) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨forced i h, h⟩⟩

theorem gap_eq_charge (WF : ℕ) (k : I → ℕ) (Az : Finset I) :
    G_val WF k Az = (WF : ℤ) - 1048574 - ∑ i ∈ Az, charge (k i) := by
  have hsum : (∑ i ∈ Az, charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0) := by
      unfold charge
      split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  unfold G_val
  rw [hsum, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
  ring

/-- The interpolation weight is strictly below the available primary load. -/
theorem fit_load (WF : ℕ) (lo : 5242874 ≤ WF) (hi : WF < 5872020)
    (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (many : 1479141 ≤ Az.card) (forced : ∀ i, k i = 3 → i ∈ Az)
    (gap : 26501 ≤ G_val WF k Az) :
    sourceWeight (WF - 5242874) (orderCount k 3) < ∑ i ∈ Az, 2 * depth (k i) := by
  have term (i : I) : ((2 * depth (k i) : ℕ) : ℤ) =
      2272 - 164 * charge (k i) + (if k i = 3 then 584 else 0) := by
    have h := cap i
    interval_cases hki : k i <;> norm_num [charge, depth]
  have hsum : ((∑ i ∈ Az, 2 * depth (k i) : ℕ) : ℤ) =
      2272 * (Az.card : ℤ) - 164 * (∑ i ∈ Az, charge (k i)) + 584 * (orderCount k 3 : ℤ) := by
    rw [Nat.cast_sum]
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_indicator, third_filter k Az forced, orderCount]
    ring
  have hW := sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
  rw [gap_eq_charge] at gap
  omega

private theorem gap_le (WF : ℕ) (hi : WF < 5872020) (k : I → ℕ) (Az : Finset I) :
    G_val WF k Az ≤ 5872020 - 1048574 + 2097152 := by
  have h := Finset.sum_le_sum (s := Az) (fun i (_ : i ∈ Az) => show -1 ≤ charge (k i) by
    unfold charge; omega)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hc := Finset.card_le_card (Finset.subset_univ Az)
  rw [Finset.card_univ, BinaryIRSProfile.card_index] at hc
  rw [gap_eq_charge]
  omega

/-- Order surplus at the four Large depths, summed on an actual fit set. -/
theorem fit_order (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (forced : ∀ i, k i = 3 → i ∈ Az) (ord : I → ℕ)
    (hord : ∀ i, resultantOrder (depth (k i)) (k i) 464 ≤ ord i) :
    2272 * (Az.card : ℤ) + 300 * (∑ i ∈ Az, charge (k i)) + 584 * (orderCount k 3 : ℤ) ≤
      ∑ i ∈ Az, (ord i : ℤ) := by
  have term (i : I) : 2272 + 300 * charge (k i) + (if k i = 3 then 584 else 0) ≤
      (ord i : ℤ) := by
    have h : (resultantOrder (depth (k i)) (k i) 464 : ℤ) ≤ (ord i : ℤ) := by
      exact_mod_cast hord i
    have hk := cap i
    interval_cases hki : k i <;> norm_num [charge, depth, resultantOrder] at h ⊢ <;> exact h
  have h := Finset.sum_le_sum (s := Az) (fun i _ => term i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    sum_indicator, third_filter k Az forced] at h
  rw [orderCount, mul_comm 2272 (Az.card : ℤ), mul_comm 584]
  exact h

theorem weight_cap (WF v W : ℕ) (hi : WF < 5872020) (hv : v ≤ 59988)
    (hW : W ≤ sourceWeight (WF - 5242874) v + 464 * (WF - (wY - 1))) :
    W ≤ 4847021007 := by
  change W ≤ sourceWeight (WF - 5242874) v + 464 * (WF - 1048574) at hW
  unfold sourceWeight at hW
  omega

theorem deficit (WF W : ℕ) (lo : 5242874 ≤ WF) (hi : WF < 5872020)
    (k : I → ℕ) (Az : Finset I) (ord : I → ℕ)
    (hW : W ≤ sourceWeight (WF - 5242874) (orderCount k 3) + 464 * (WF - (wY - 1)))
    (hord : 2272 * (Az.card : ℤ) + 300 * (∑ i ∈ Az, charge (k i)) + 584 * (orderCount k 3 : ℤ) ≤
      ∑ i ∈ Az, (ord i : ℤ)) :
    (W : ℤ) - (∑ i ∈ Az, (ord i : ℤ)) + 2 * (1136 : ℤ) * ((Az.card : ℤ) - 1479141) ≤
      2080525564 := by
  have hg := gap_le WF hi k Az
  rw [gap_eq_charge] at hg
  have hWs := sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
  change W ≤ _ + 464 * (WF - 1048574) at hW
  omega

end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end UnitOfUltra0X42Profiles6430

-- Source unit Ultra0X42Capture6430.lean
section UnitOfUltra0X42Capture6430
/-!
Common large-gap capture for native labels and scalar roots. The unmarked
construction is the total-degree interpolation used in the previous native
payers, with the four depths and fit load from the Astra 4 Large analysis.
-/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402SeedCoordinates B6402ExceptionalSystem
open B6401FactorBound (G_val)
open B6407HybridP64 (linePow)
open B6407TotalDegree B6407MixedGradedShear
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem model_order_cap {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    f.k i ≤ 3 :=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)

/-- A single equation applies to every fit set in the large-gap branch,
at every seed. There are no regular or exceptional miss conditions. -/
structure Capture {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (Q : BiPoly (Polynomial K)) : Prop where
  nonzero : Q ≠ 0
  degree : Q.natDegree ≤ 4310
  seed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 4543024 * q
  spatial : weightedSupportDegree Q wY ≤
    sourceWeight (f.WF - 5242874) (orderCount f.k 3) + 464 * (f.WF - (wY - 1))
  order : ∀ i, resultantOrder (depth (f.k i)) (f.k i) 464 ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  roots : ∀ (z : K) (P : K[X]) (Az : Finset I), P.natDegree ≤ wY →
    evalContact (evalZContact f.F z) P = 0 →
    (∀ i, i ∈ Az ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
    1479141 ≤ Az.card → (∀ i, f.k i = 3 → i ∈ Az) →
    26501 ≤ G_val f.WF f.k Az → triEval Q z P = 0

theorem capture {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020) (hl : 5242874 ≤ f.WF) (band : f.WF < 5872020)
    (height : mixed q f.F ≤ 41 * q)
    (profile : 432000 + 0 * orderCount f.k 3 ≤
      f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1) :
    ∃ Q, Capture f Q := by
  let H := mixed q f.F
  let T := 4524000 * q
  let W := sourceWeight (f.WF - 5242874) (orderCount f.k 3)
  let m := fun i => depth (f.k i)
  let JB := W / (wY - 1)
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have excess := Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) profile
  change (∑ i, Fintype.card (Seeds (m i) 464 q T)) +
      Fintype.card (TotalSlots wY (W - f.WF) 463 q (T - H) 2449) <
    Fintype.card (TotalSlots wY W 464 q T 2454) +
      ∑ i, Fintype.card (Seeds (m i - f.k i) 463 q (T - H)) at excess
  have exRows : Fintype.card (ExceptionalRows Empty 464 JB T H Empty.elim) = 0 := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.sum_empty]
  have exCols :
      Fintype.card (ExceptionalColumns Empty 464 JB T H Empty.elim Empty.elim) = 0 := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.sum_empty]
  have surplus :
      (∑ i, Fintype.card (Seeds (m i) 464 q T)) +
        (∑ r : Empty, Fintype.card (B6402RegularSystem.Tests (m (r.elim : I))
          464 (r.elim : ℕ) 2454 (T + 464 * H))) +
        Fintype.card (ExceptionalRows Empty 464 JB T H Empty.elim) +
        Fintype.card (TotalSlots wY (W - wdeg wY f.F) 463 q (T - mixed q f.F) 2449) <
      Fintype.card (TotalSlots wY W 464 q T 2454) +
        (∑ i, Fintype.card (Seeds (m i - f.k i) 463 q (T - H))) +
        Fintype.card (ExceptionalColumns Empty 464 JB T H Empty.elim Empty.elim) := by
    rw [exRows, exCols, f.fw]
    simpa only [Finset.sum_empty, Finset.univ_eq_empty, add_zero] using excess
  obtain ⟨u, v, proper, total, primary, regular, _⟩ :=
    B6407MixedTotal.interpolate (w := wY) (W := W) (WF := f.WF)
      (s := 464) (q := q) (T := T) (H := H) (J := 2454) (JB := JB)
      (by decide) (by decide) hT (le_refl JB)
      BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
      f.k m (Empty.elim : Empty → I) (Empty.elim : Empty → I) Empty.elim Empty.elim
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
      Empty.elim Empty.elim Empty.elim (fun r => r.elim) (fun r => r.elim)
      (fun r => r.elim) (fun r => r.elim) surplus
  have resultDegree := B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 464 2454
    (f.degree 0) f.quartic.le total
  obtain ⟨Q, E, nonzero, degree, ecard, seed, spatial, order, root⟩ :=
    cleared_from_solution
      (w := wY) (W := W) (WF := f.WF) (s := 464) (q := q) (T := T) (H := H)
      (J := 2454) (by decide) (by decide)
      BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (Empty.elim : Empty → I) (Empty.elim : Empty → I)
      ∅ 0 f.k m (fun _ => 0) Empty.elim Empty.elim Empty.elim
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (h rfl).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
      (fun r => r.elim) (fun r => r.elim) u v proper resultDegree primary regular
      Empty.elim (fun r => r.elim) (fun r => r.elim)
  have he : E = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa only [Fintype.card_empty, zero_mul, nonpos_iff_eq_zero] using ecard
  have hseed : T + 464 * H ≤ 4543024 * q := by
    calc
      T + 464 * H ≤ T + 464 * (41 * q) := Nat.add_le_add_left (Nat.mul_le_mul_left 464 height) _
      _ = _ := by unfold T; ring
  refine ⟨Q, ?_⟩
  constructor
  · exact nonzero
  · exact degree.trans (by decide)
  · exact fun j a => (seed j a).trans hseed
  · simpa only [Nat.mul_zero, zero_mul, Nat.add_zero] using spatial
  · intro i
    simpa only [Finset.notMem_empty, ite_false, Nat.add_zero] using order i
  · intro z P Az pd van agree many forced gap
    have load := fit_load f.WF lo hi f.k (model_order_cap f) Az many forced gap
    apply root z (by simp [he]) P Az pd van agree
    simp only [Nat.mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact load

end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end UnitOfUltra0X42Capture6430

-- Source unit Ultra0X42Price6430.lean
section UnitOfUltra0X42Price6430
/-! The direct Large price from the Astra 4 round-three analysis, checked
against the pinned native verifier at agreement 1,479,141. -/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42

open B6407IntFarkas (CapWitness)

def priceWitness : CapWitness := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 1136 4310 4847021007 2080525564 q
      (4543024 * q) (200000000000000000 * q) priceWitness = true := by
  rcases hq with rfl | rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end UnitOfUltra0X42Price6430

-- Source unit Ultra0X42Labels6430.lean
section UnitOfUltra0X42Labels6430
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- Large-gap payment for retained native labels at agreement 1,479,141. -/
theorem labels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (height : mixed q f.F ≤ 41 * q) (charge : B6407LabelAlphabet.charge f < 179967)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hl : 5242874 ≤ f.WF) (hu : f.WF < 5872020)
    (profile : 432000 + 0 * orderCount f.k 3 ≤
      f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1)
    (gap : ∀ z ∈ S, 26501 ≤ G_val f.WF f.k (Az z)) :
    S.card ≤ 200000000000000000 * q := by
  by_cases nonempty : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := nonempty
    let d (z : K) (hz : z ∈ S) : NativeAt f z (P z) (Az z) := Classical.choice (native z hz)
    have deg (z : K) (hz : z ∈ S) : (P z).natDegree ≤ wY :=
      (d z hz).message ▸ (d z hz).D.hPdeg
    have onF (z : K) (hz : z ∈ S) : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← (d z hz).message, ← (d z hz).contact]
      unfold B6407Table4Common.KerD45Data.F
      exact (d z hz).D.hFvan
    have many (z : K) (hz : z ∈ S) : A ≤ (Az z).card :=
      (d z hz).fitSet ▸ (d z hz).D.hAz_card
    have agree (z : K) (hz : z ∈ S) (i : I) :
        i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i := by
      rw [← (d z hz).fitSet, (d z hz).fullFits, (d z hz).message, (d z hz).received]
    have forced (z : K) (hz : z ∈ S) (i : I) (h : f.k i = 3) : i ∈ Az z := by
      rw [← (d z hz).fitSet]
      exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
    have hv : orderCount f.k 3 ≤ 59988 := by
      change (B6407LabelAlphabet.exceptions f).card + 3 * orderCount f.k 3 < 179967 at charge
      omega
    have cap := model_order_cap f
    obtain ⟨Q, cert⟩ := capture hq f lo hi hl hu height profile
    have van (z : K) (hz : z ∈ S) : triEval Q z (P z) = 0 :=
      cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
    have defBound (z : K) (hz : z ∈ S) :
        (weightedSupportDegree Q wY : ℤ) -
          (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
          2 * (1136 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 2080525564 :=
      deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
    have ticket : SliceTicket u₀ u₁ q S P Az (200000000000000000 * q) :=
      .lineOrder Q 1136 4310 (4543024 * q) 4847021007 2080525564 priceWitness
        (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
        (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
    exact ticket.card_le hq deg many agree bad
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty]
    exact Nat.zero_le _

end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end UnitOfUltra0X42Labels6430
