import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.PackOfH16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfUltra0X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Ultra1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelGroupedTail
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407

-- Source unit Large2X42Arithmetic6430.lean
section UnitOfLarge2X42Arithmetic6430
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42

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
  if k = 0 then 2962 else if k = 1 then 2960 else if k = 2 then 2958 else 3686

def sourceWeight (t v : ℕ) : ℕ := 8750269683 + 1460 * v - 2 * t

noncomputable def orderCount (k : I → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => k i = j).card

theorem sourceWeight_cast (t v : ℕ) (ht : t ≤ 629145) :
    (sourceWeight t v : ℤ) = 8750269683 - 2 * (t : ℤ) + 1460 * (v : ℤ) := by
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
    rankKerD 2962 1104 = 8111100867 ∧ localMoment 2962 1104 = 19198639674398 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank1 :
    rankKerD 2960 1104 = 8099236880 ∧ localMoment 2960 1104 = 19159903546700 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank2 :
    rankKerD 2958 1104 = 8087381729 ∧ localMoment 2958 1104 = 19121219728122 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank3 :
    rankKerD 3686 1104 = 12986415869 ∧ localMoment 3686 1104 = 36939745108050 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank0 :
    rankKerD 2962 1103 = 8104985653 ∧ localMoment 2962 1103 = 19181088125802 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank1 :
    rankKerD 2959 1103 = 8087207440 ∧ localMoment 2959 1103 = 19123056143060 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank2 :
    rankKerD 2956 1103 = 8069449090 ∧ localMoment 2956 1103 = 19065141709552 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank3 :
    rankKerD 3683 1103 = 12953714258 ∧ localMoment 3683 1103 = 36816245111500 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def localCost (q T H k : ℕ) : ℤ :=
  (rankKerD (depth k) 1104 : ℤ) * ((T : ℤ) + 1) - q * localMoment (depth k) 1104 -
    ((rankKerD (depth k - k) 1103 : ℤ) * ((T : ℤ) - H + 1) -
      q * localMoment (depth k - k) 1103)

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
    affineMoments 1048575 1104 8343 1105 =
      ![611065, 449743840, 0, 471589922156080, 390594353025773260, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_full :
    affineMoments 1048575 1104 8343 8343 =
      ![8605436, 38211157068, 0, 40067259386811076, 224017260568433211628, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1104 8343 1105 3619 0 1104 0 1105 0 0 (by decide) _ _ source_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_moments :
    moments 1048575 1104 8343 =
      (8605436, 38211157068, 40067259386811076, 224017260568433211628) := by
  rw [moments_eq_affineMoments, source_full]
  rfl

private theorem cofactor_early :
    affineMoments 1048575 1103 8338 1104 =
      ![609960, 448523920, 0, 470310745152040, 389182141613313100, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_full :
    affineMoments 1048575 1103 8338 8338 =
      ![8592679, 38130950768, 0, 39983157076818887, 223412375193127347188, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1103 8338 1104 3617 0 1103 0 1104 0 0 (by decide) _ _ cofactor_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_moments :
    moments 1048575 1103 8338 =
      (8592679, 38130950768, 39983157076818887, 223412375193127347188) := by
  rw [moments_eq_affineMoments, cofactor_full]
  rfl

private def sourceDimension (q T : ℕ) (W : ℤ) : ℤ :=
  (W + 1) * (((T : ℤ) + 1) * 8605436 - q * 38211157068) -
    (((T : ℤ) + 1) * 40067259386811076 - q * 224017260568433211628)

private def cofactorDimension (q T H : ℕ) (W WF : ℤ) : ℤ :=
  (W - WF + 2) * (((T : ℤ) - H + 1) * 8592679 - q * 38130950768) -
    (((T : ℤ) - H + 1) * 39983157076818887 - q * 223412375193127347188)

private def margin (q H : ℕ) (W WF n₀ n₁ v : ℤ) : ℤ :=
  let T := 38740000 * q
  sourceDimension q T W - cofactorDimension q T H W WF - 2 * groupedCost q T H n₀ n₁ v

private theorem endpoint_positive (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ v : ℕ) (tHigh : t ≤ 629145) (lower : 307125 ≤ t) (gap : 309044 + 2 * v ≤ t + 4 * n₀ + 2 * n₁) :
    0 < margin q ((if upper then 42 else 0) * q)
      (8750269683 - 2 * (t : ℤ) + 1460 * (v : ℤ)) ((t : ℤ) + 5242874) n₀ n₁ v := by
  have hhigh : (t : ℤ) ≤ 629145 := by exact_mod_cast tHigh
  have hl : (307125 : ℤ) ≤ (t : ℤ) := by exact_mod_cast lower
  have hg : 309044 + 2 * (v : ℤ) ≤ (t : ℤ) + 4 * (n₀ : ℤ) + 2 * (n₁ : ℤ) := by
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
    linarith only [hl, hhigh, hg, hn₀, hn₁, hv]

private theorem margin_positive (q H : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 42 * q)
    (t n₀ n₁ v : ℕ) (ht : t ≤ 629145) (tHigh : t ≤ 629145) (lower : 307125 ≤ t) (gap : 309044 + 2 * v ≤ t + 4 * n₀ + 2 * n₁) :
    0 < margin q H (sourceWeight t v) (t + 5242874 : ℕ) n₀ n₁ v := by
  let M := fun H => margin q H (sourceWeight t v) (t + 5242874 : ℕ) n₀ n₁ v
  have p0 : 0 < M 0 := by
    simpa only [M, sourceWeight_cast t v ht, Nat.cast_add, Nat.cast_ofNat, Bool.false_eq_true,
      ite_false, zero_mul] using endpoint_positive q hq false t n₀ n₁ v tHigh lower gap
  have p1 : 0 < M (42 * q) := by
    simpa only [M, sourceWeight_cast t v ht, Nat.cast_add, Nat.cast_ofNat, ite_true] using
      endpoint_positive q hq true t n₀ n₁ v tHigh lower gap
  have eq : (42 * (q : ℤ)) * M H =
      (42 * (q : ℤ) - H) * M 0 + (H : ℤ) * M (42 * q) := by
    unfold M margin sourceDimension cofactorDimension groupedCost localCost
    push_cast
    ring
  have h₀ : 0 ≤ 42 * (q : ℤ) - H := by omega
  have h₁ : 0 ≤ (H : ℤ) := by positivity
  have hp : 0 < 42 * (q : ℤ) := by omega
  have hR : 0 < (42 * (q : ℤ) - H) * M 0 + (H : ℤ) * M (42 * q) := by
    rcases (show 0 < (H : ℤ) ∨ 0 < 42 * (q : ℤ) - H by omega) with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
    · exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
  have hpM : 0 < (42 * (q : ℤ)) * M H := by rw [eq]; exact hR
  exact pos_of_mul_pos_right hpM hp.le

private theorem source_linear (W q T : ℕ) (hW : 1048575 * 8342 ≤ W) (r : q * 8342 ≤ T + 1) :
    (linearDimension 1048575 W 1104 q T 8342 1 : ℤ) = sourceDimension q T W := by
  have h := dimension_eq_moments 1048575 W 1104 q T 8342 1 (by decide) (by decide) hW r
  dsimp only at h
  rw [source_moments] at h
  dsimp only at h
  zify at h
  unfold sourceDimension
  linear_combination h

private theorem cofactor_linear (W WF q T H : ℕ) (hWF : WF ≤ W) (hT : H ≤ T)
    (hW : 1048575 * 8337 ≤ W - WF) (r : q * 8337 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1103 q (T - H) 8337 2 : ℤ) =
      cofactorDimension q T H W WF := by
  have h := dimension_eq_moments 1048575 (W - WF) 1103 q (T - H) 8337 2
    (by decide) (by decide) hW r
  dsimp only at h
  rw [cofactor_moments] at h
  dsimp only at h
  zify [hWF, hT] at h
  unfold cofactorDimension
  linear_combination h

/-- With the large-gap profile inequality, the source has strictly more
columns than the local tests and the possible multiples of the model. -/
theorem slot_surplus (q H WF : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 42 * q)
    (lo : 5242874 ≤ WF) (hl : 5549999 ≤ WF) (hi : WF < 5872020) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (gap : 309044 + 2 * orderCount k 3 ≤ WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1) :
    let W := sourceWeight (WF - 5242874) (orderCount k 3)
    let T := 38740000 * q
    (∑ i, Fintype.card (Seeds (depth (k i)) 1104 q T)) +
        Fintype.card (TotalSlots wY (W - WF) 1103 q (T - H) 8337) <
      Fintype.card (TotalSlots wY W 1104 q T 8342) +
        ∑ i, Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H)) := by
  dsimp only
  let W := sourceWeight (WF - 5242874) (orderCount k 3)
  let T := 38740000 * q
  change (∑ i, Fintype.card (Seeds (depth (k i)) 1104 q T)) +
      Fintype.card (TotalSlots wY (W - WF) 1103 q (T - H) 8337) <
    Fintype.card (TotalSlots wY W 1104 q T 8342) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H))
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hsW : 1048575 * 8342 ≤ W := by dsimp [W, sourceWeight]; omega
  have hcW : 1048575 * 8337 ≤ W - WF := by dsimp [W, sourceWeight]; omega
  have hWF : WF ≤ W := by omega
  have hsT : q * 8342 ≤ T + 1 := by unfold T; rcases hq with rfl | rfl <;> decide
  have hcT : q * 8337 ≤ T - H + 1 := by unfold T; rcases hq with rfl | rfl <;> omega
  have hloc (i : I) :
      localCost q T H (k i) =
        (Fintype.card (Seeds (depth (k i)) 1104 q T) : ℤ) -
          Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H)) := by
    have hd : depth (k i) ≤ 3686 := by unfold depth; split_ifs <;> decide
    have hc := Nat.sub_le (depth (k i)) (k i)
    have hrs : q * (1104 + 2 * depth (k i)) ≤ T + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have hrc : q * (1103 + 2 * (depth (k i) - k i)) ≤ T - H + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have a := seeds_exact _ _ _ _ hrs
    have b := seeds_exact _ _ _ _ hrc
    unfold localCost
    zify [hT] at a b
    linarith only [a, b]
  have low := (linearDimension_bounds 1048575 W 1104 q T 8342 (by decide) hsW).1
  have high := (linearDimension_bounds 1048575 (W - WF) 1103 q (T - H) 8337 (by decide) hcW).2
  have hp := margin_positive q H hq height (WF - 5242874) (orderCount k 0) (orderCount k 1)
    (orderCount k 3) (by omega) (by omega) (by omega) gap
  rw [Nat.sub_add_cancel lo] at hp
  change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
  have hlin : (linearDimension 1048575 (W - WF) 1103 q (T - H) 8337 2 : ℤ) +
      2 * (∑ i, localCost q T H (k i)) < (linearDimension 1048575 W 1104 q T 8342 1 : ℤ) := by
    rw [source_linear W q T hsW hsT, cofactor_linear W WF q T H hWF hT hcW hcT,
      grouped_cost q T H k cap]
    unfold margin at hp
    dsimp only [T]
    linarith only [hp]
  simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
  change (∑ i, Fintype.card (Seeds (depth (k i)) 1104 q T)) +
      Fintype.card (TotalSlots 1048575 (W - WF) 1103 q (T - H) 8337) <
    Fintype.card (TotalSlots 1048575 W 1104 q T 8342) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H))
  omega

end Low35

end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end UnitOfLarge2X42Arithmetic6430

-- Source unit Large2X42Profiles6430.lean
section UnitOfLarge2X42Profiles6430
/-! Fit-profile identities for the Large depths from the Astra 4
round-three analysis, using the pinned definition of `G_val`. -/
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42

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

/-- The fitted order-zero and order-one counts are bounded by their global
counts. This gives the profile inequality used in the column surplus. -/
theorem profile_room (WF : ℕ) (lo : 5242874 ≤ WF) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (many : 1478981 ≤ Az.card) (forced : ∀ i, k i = 3 → i ∈ Az)
    (gap : 66401 ≤ G_val WF k Az) :
    309044 + 2 * orderCount k 3 ≤ WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1 := by
  have term (i : I) : charge (k i) = 3 - (if k i = 0 then 4 else 0) -
      (if k i = 1 then 2 else 0) + (if k i = 3 then 2 else 0) := by
    have h := cap i
    interval_cases hki : k i <;> norm_num [charge]
  have hsum : (∑ i ∈ Az, charge (k i)) =
      3 * (Az.card : ℤ) - 4 * ((Az.filter fun i => k i = 0).card : ℤ) -
        2 * ((Az.filter fun i => k i = 1).card : ℤ) + 2 * (orderCount k 3 : ℤ) := by
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_indicator, third_filter k Az forced, orderCount]
    ring
  have count_le (j : ℕ) : (Az.filter fun i => k i = j).card ≤ orderCount k j := by
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h₀ := count_le 0
  have h₁ := count_le 1
  rw [gap_eq_charge, hsum] at gap
  omega

/-- The interpolation weight is strictly below the available primary load. -/
theorem profileUpper43 (WF : ℕ) (lo : 5242874 ≤ WF) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (many : 1478981 ≤ Az.card) (forced : ∀ i, k i = 3 → i ∈ Az)
    (narrow43 : WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1 < 440000) :
    G_val WF k Az ≤ 197356 := by
  have term (i : I) : charge (k i) = 3 - (if k i = 0 then 4 else 0) -
      (if k i = 1 then 2 else 0) + (if k i = 3 then 2 else 0) := by
    have h := cap i
    interval_cases hki : k i <;> norm_num [charge]
  have hsum : (∑ i ∈ Az, charge (k i)) =
      3 * (Az.card : ℤ) - 4 * ((Az.filter fun i => k i = 0).card : ℤ) -
        2 * ((Az.filter fun i => k i = 1).card : ℤ) + 2 * (orderCount k 3 : ℤ) := by
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_indicator, third_filter k Az forced, orderCount]
    ring
  have count_le (j : ℕ) : (Az.filter fun i => k i = j).card ≤ orderCount k j := by
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h₀ := count_le 0
  have h₁ := count_le 1
  rw [gap_eq_charge, hsum]
  omega

theorem fit_load (WF : ℕ) (lo : 5242874 ≤ WF) (hi : WF < 5872020)
    (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (many : 1478981 ≤ Az.card) (forced : ∀ i, k i = 3 → i ∈ Az)
    (gap : 66401 ≤ G_val WF k Az) :
    sourceWeight (WF - 5242874) (orderCount k 3) < ∑ i ∈ Az, 2 * depth (k i) := by
  have term (i : I) : ((2 * depth (k i) : ℕ) : ℤ) =
      5922 - 2 * charge (k i) + (if k i = 3 then 1460 else 0) := by
    have h := cap i
    interval_cases hki : k i <;> norm_num [charge, depth]
  have hsum : ((∑ i ∈ Az, 2 * depth (k i) : ℕ) : ℤ) =
      5922 * (Az.card : ℤ) - 2 * (∑ i ∈ Az, charge (k i)) + 1460 * (orderCount k 3 : ℤ) := by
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
    (hord : ∀ i, resultantOrder (depth (k i)) (k i) 1104 ≤ ord i) :
    5922 * (Az.card : ℤ) + 1102 * (∑ i ∈ Az, charge (k i)) + 1460 * (orderCount k 3 : ℤ) ≤
      ∑ i ∈ Az, (ord i : ℤ) := by
  have term (i : I) : 5922 + 1102 * charge (k i) + (if k i = 3 then 1460 else 0) ≤
      (ord i : ℤ) := by
    have h : (resultantOrder (depth (k i)) (k i) 1104 : ℤ) ≤ (ord i : ℤ) := by
      exact_mod_cast hord i
    have hk := cap i
    interval_cases hki : k i <;> norm_num [charge, depth, resultantOrder] at h ⊢ <;> exact h
  have h := Finset.sum_le_sum (s := Az) (fun i _ => term i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    sum_indicator, third_filter k Az forced] at h
  rw [orderCount, mul_comm 5922 (Az.card : ℤ), mul_comm 1460]
  exact h

theorem weight_cap (WF v W : ℕ) (hi : WF < 5872020) (hv : v ≤ 62419)
    (hW : W ≤ sourceWeight (WF - 5242874) v + 1104 * (WF - (wY - 1))) :
    W ≤ 14165226413 := by
  change W ≤ sourceWeight (WF - 5242874) v + 1104 * (WF - 1048574) at hW
  unfold sourceWeight at hW
  omega

theorem deficit (WF W : ℕ) (lo : 5242874 ≤ WF) (hi : WF < 5872020)
    (k : I → ℕ) (Az : Finset I) (ord : I → ℕ)
    (hW : W ≤ sourceWeight (WF - 5242874) (orderCount k 3) + 1104 * (WF - (wY - 1)))
    (bounded : G_val WF k Az ≤ 197356)
    (hord : 5922 * (Az.card : ℤ) + 1102 * (∑ i ∈ Az, charge (k i)) + 1460 * (orderCount k 3 : ℤ) ≤
      ∑ i ∈ Az, (ord i : ℤ)) :
    (W : ℤ) - (∑ i ∈ Az, (ord i : ℤ)) + 2 * (2961 : ℤ) * ((Az.card : ℤ) - 1478981) ≤
      217619114 := by
  have hg := bounded
  rw [gap_eq_charge] at hg
  have hWs := sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
  change W ≤ _ + 1104 * (WF - 1048574) at hW
  omega

end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end UnitOfLarge2X42Profiles6430

-- Source unit Large2X42Capture6430.lean
section UnitOfLarge2X42Capture6430
/-!
Common large-gap capture for native labels and scalar roots. The unmarked
construction is the total-degree interpolation used in the previous native
payers, with the four depths and fit load from the Astra 4 Large analysis.
-/
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42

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
  degree : Q.natDegree ≤ 12758
  seed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 38786368 * q
  spatial : weightedSupportDegree Q wY ≤
    sourceWeight (f.WF - 5242874) (orderCount f.k 3) + 1104 * (f.WF - (wY - 1))
  order : ∀ i, resultantOrder (depth (f.k i)) (f.k i) 1104 ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  roots : ∀ (z : K) (P : K[X]) (Az : Finset I), P.natDegree ≤ wY →
    evalContact (evalZContact f.F z) P = 0 →
    (∀ i, i ∈ Az ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
    1478981 ≤ Az.card → (∀ i, f.k i = 3 → i ∈ Az) →
    66401 ≤ G_val f.WF f.k Az → triEval Q z P = 0

theorem capture {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020) (hl : 5549999 ≤ f.WF) (band : f.WF < 5872020)
    (height : mixed q f.F ≤ 42 * q)
    (profile : 309044 + 2 * orderCount f.k 3 ≤
      f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1) :
    ∃ Q, Capture f Q := by
  let H := mixed q f.F
  let T := 38740000 * q
  let W := sourceWeight (f.WF - 5242874) (orderCount f.k 3)
  let m := fun i => depth (f.k i)
  let JB := W / (wY - 1)
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have excess := Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) profile
  change (∑ i, Fintype.card (Seeds (m i) 1104 q T)) +
      Fintype.card (TotalSlots wY (W - f.WF) 1103 q (T - H) 8337) <
    Fintype.card (TotalSlots wY W 1104 q T 8342) +
      ∑ i, Fintype.card (Seeds (m i - f.k i) 1103 q (T - H)) at excess
  have exRows : Fintype.card (ExceptionalRows Empty 1104 JB T H Empty.elim) = 0 := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.sum_empty]
  have exCols :
      Fintype.card (ExceptionalColumns Empty 1104 JB T H Empty.elim Empty.elim) = 0 := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.sum_empty]
  have surplus :
      (∑ i, Fintype.card (Seeds (m i) 1104 q T)) +
        (∑ r : Empty, Fintype.card (B6402RegularSystem.Tests (m (r.elim : I))
          1104 (r.elim : ℕ) 8342 (T + 1104 * H))) +
        Fintype.card (ExceptionalRows Empty 1104 JB T H Empty.elim) +
        Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1103 q (T - mixed q f.F) 8337) <
      Fintype.card (TotalSlots wY W 1104 q T 8342) +
        (∑ i, Fintype.card (Seeds (m i - f.k i) 1103 q (T - H))) +
        Fintype.card (ExceptionalColumns Empty 1104 JB T H Empty.elim Empty.elim) := by
    rw [exRows, exCols, f.fw]
    simpa only [Finset.sum_empty, Finset.univ_eq_empty, add_zero] using excess
  obtain ⟨u, v, proper, total, primary, regular, _⟩ :=
    B6407MixedTotal.interpolate (w := wY) (W := W) (WF := f.WF)
      (s := 1104) (q := q) (T := T) (H := H) (J := 8342) (JB := JB)
      (by decide) (by decide) hT (le_refl JB)
      BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
      f.k m (Empty.elim : Empty → I) (Empty.elim : Empty → I) Empty.elim Empty.elim
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
      Empty.elim Empty.elim Empty.elim (fun r => r.elim) (fun r => r.elim)
      (fun r => r.elim) (fun r => r.elim) surplus
  have resultDegree := B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 1104 8342
    (f.degree 0) f.quartic.le total
  obtain ⟨Q, E, nonzero, degree, ecard, seed, spatial, order, root⟩ :=
    cleared_from_solution
      (w := wY) (W := W) (WF := f.WF) (s := 1104) (q := q) (T := T) (H := H)
      (J := 8342) (by decide) (by decide)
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
  have hseed : T + 1104 * H ≤ 38786368 * q := by
    calc
      T + 1104 * H ≤ T + 1104 * (42 * q) := Nat.add_le_add_left (Nat.mul_le_mul_left 1104 height) _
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

end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end UnitOfLarge2X42Capture6430

-- Source unit Large2X42Price6430.lean
section UnitOfLarge2X42Price6430
/-! A profile-specific price using the native line order bound, checked
against the pinned native verifier at agreement 1,479,061. -/
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42

open B6407IntFarkas (CapWitness)

def priceWitness (q : ℕ) : CapWitness := ⟨true, 1013, 7554780365, 120, 124, 430282, 12755119225, (if q=1 then 8502014716 else 15109668802), 0, 0⟩

theorem allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 2961 12758 14165226413 217619114 q
      (38786368 * q) (495000000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end UnitOfLarge2X42Price6430

-- Source unit Large2X42Labels6430.lean
section UnitOfLarge2X42Labels6430
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42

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

/-- Large-gap payment for retained native labels at agreement 1,479,061. -/
theorem labels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (height : mixed q f.F ≤ 42 * q) (charge : B6407LabelAlphabet.charge f < 187257)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hl : 5549999 ≤ f.WF) (hu : f.WF < 5872020)
    (narrow43 : f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1 < 440000)
    (gap : ∀ z ∈ S, 66401 ≤ G_val f.WF f.k (Az z)) :
    S.card ≤ 495000000000000000 * q := by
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
    have hv : orderCount f.k 3 ≤ 62419 := by
      change (B6407LabelAlphabet.exceptions f).card + 3 * orderCount f.k 3 < 187257 at charge
      omega
    have cap := model_order_cap f
    have profile := profile_room f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
    obtain ⟨Q, cert⟩ := capture hq f lo hi hl hu height profile
    have van (z : K) (hz : z ∈ S) : triEval Q z (P z) = 0 :=
      cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
    have defBound (z : K) (hz : z ∈ S) :
        (weightedSupportDegree Q wY : ℤ) -
          (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
          2 * (2961 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 217619114 :=
      deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
        (profileUpper43 f.WF lo f.k cap (Az z) (many z hz) (forced z hz) narrow43) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
    have ticket : SliceTicket u₀ u₁ q S P Az (495000000000000000 * q) :=
      .lineOrder Q 2961 12758 (38786368 * q) 14165226413 217619114 (priceWitness q)
        (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
        (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
    exact ticket.card_le hq deg many agree bad
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty]
    exact Nat.zero_le _

end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end UnitOfLarge2X42Labels6430

-- Source unit LargeLabels6430.lean
section UnitOfLargeLabels6430
namespace ProximityPrize.SubmissionBinaryLower.B6430Large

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

theorem labels {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (height : mixed q f.F ≤ 42 * q) (charge : B6407LabelAlphabet.charge f < 187257)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (narrow43 : f.WF - 5242874 + 4 * BLarge0X42.orderCount f.k 0 + 2 * BLarge0X42.orderCount f.k 1 < 440000)
    (gap : ∀ z ∈ S, (if f.WF < 5534675 then 63401 else 66401) ≤ G_val f.WF f.k (Az z)) :
    S.card ≤ 495000000000000000 * q := by
  by_cases h0 : f.WF < 5534675
  · exact BLarge0X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_pos h0] using gap)
  by_cases h1 : f.WF < 5549999
  · exact BLarge1X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
  exact BLarge2X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)

end ProximityPrize.SubmissionBinaryLower.B6430Large
end UnitOfLargeLabels6430

-- Source unit LinearComplete6410.lean
section UnitOfLinearComplete6410
namespace ProximityPrize.SubmissionBinaryLower.B6410LinearComplete

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val wdegBiDom_coeff_le_of_wdeg wdegBiDom_ge_natDegree_mul)
open B6407NativeLabelAssembly
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem wf_bounds {F : ContactPoly (Polynomial K)}
    (hirr : Irreducible F) (hslope : F.natDegree = 1)
    (hquart : (F.coeff 1).natDegree = 4)
    (hlt : (wdeg wY F : ℚ) / (wY : ℚ) < 28 / 5) :
    5242874 ≤ wdeg wY F ∧ wdeg wY F < 5872020 := by
  have hf1_ne : F.coeff 1 ≠ 0 := by
    rw [← hslope, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hw1 : B6401SmallAlg.wdegBiDom wY (F.coeff 1) + (wY - 1) ≤ wdeg wY F := by
    simpa only [one_mul] using wdegBiDom_coeff_le_of_wdeg (le_rfl : wdeg wY F ≤ wdeg wY F) 1 hf1_ne
  have h1 := wdegBiDom_ge_natDegree_mul wY (F.coeff 1) hf1_ne
  rw [hquart] at h1
  have hwQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
  have hmul : (wdeg wY F : ℚ) * 5 < 28 * (wY : ℚ) := by
    have := (div_lt_div_iff₀ hwQ (by norm_num : (0 : ℚ) < 5)).mp hlt
    linarith
  have hnat : wdeg wY F * 5 < 28 * wY := by exact_mod_cast hmul
  have hw : wY = 1048575 := rfl
  rw [hw] at hw1 h1 hnat ⊢
  omega

/-- Pay the native residual once after retaining the seeds for both gap ranges. -/
private theorem retained_bound (core : JetStabilizedPricing)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F ≤ 1902) (lo : 5242874 ≤ f.WF)
    (hi : f.WF < 5872020) (height : mixed q f.F ≤ 42 * q)
    (charge : B6407LabelAlphabet.charge f < 187257)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    S.card ≤ 6_140_000_000_000_000_000 * q := by
  classical
  obtain ⟨excluded, loss, native⟩ :=
    retained_supply hq f lo hi.le seed (by omega) S P Az deg onF many agree
  let retained := S \ excluded
  let very : Prop := 440000 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1
  let ultra : Prop := 425900 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1
  let threshold : ℤ := if ultra then ((if very then 39000 else 43100) - (B6407GateOrdinary.count f.k 3 : ℤ)/3) else (if f.WF < 5534675 then 63401 else 66401)
  have gt : threshold ≤ (if f.WF < 5534675 then 63401 else 66401) := by unfold threshold; split_ifs <;> omega
  let large := retained.filter fun z => threshold ≤ G_val f.WF f.k (Az z)
  let small := retained.filter fun z => G_val f.WF f.k (Az z) < threshold
  have largeBound : large.card ≤ 495_000_000_000_000_000 * q := by
    by_cases hu : ultra
    · by_cases hv : very
      · have profile : 440000 + 0 * BUltra0X42.orderCount f.k 3 ≤
            f.WF - 5242874 + 4 * BUltra0X42.orderCount f.k 0 + 2 * BUltra0X42.orderCount f.k 1 := by
          simpa only [very, B6407GateOrdinary.count, BUltra0X42.orderCount, zero_mul, Nat.add_zero] using hv
        exact (BUltra0X42.labels hq f lo hi height charge large P Az
          (fun z hz => native z (Finset.mem_filter.mp hz).1)
          (fun z hz => bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
          (by omega) (by omega) profile (fun z hz => by simpa only [threshold, if_pos hu, if_pos hv, B6407GateOrdinary.count, BUltra0X42.orderCount] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
      · have profile : 425900 + 0 * BUltra1X42.orderCount f.k 3 ≤
            f.WF - 5242874 + 4 * BUltra1X42.orderCount f.k 0 + 2 * BUltra1X42.orderCount f.k 1 := by
          simpa only [ultra, B6407GateOrdinary.count, BUltra1X42.orderCount, zero_mul, Nat.add_zero] using hu
        exact (BUltra1X42.labels hq f lo hi height charge large P Az
          (fun z hz => native z (Finset.mem_filter.mp hz).1)
          (fun z hz => bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
          (by omega) (by omega) profile (fun z hz => by simpa only [threshold, if_pos hu, if_neg hv, B6407GateOrdinary.count, BUltra1X42.orderCount] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
    exact B6430Large.labels hq f lo hi height charge large P Az
        (fun z hz => native z (Finset.mem_filter.mp hz).1)
        (fun z hz => bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
        (by have z := lt_of_not_ge hu; change _ < 425900 at z; unfold BLarge0X42.orderCount; unfold B6407GateOrdinary.count at z; omega) (fun z hz => by simpa only [threshold, if_neg hu] using (Finset.mem_filter.mp hz).2)
  have back {z : K} (hz : z ∈ small) : z ∈ S :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have smallBound : small.card ≤ 5_640_000_000_000_000_000 * q - 500_000_000 * q :=
    card_le_of_family_payment hq
      (native_small_payment_6430 core hq f lo hi seed height charge small P Az
        (fun z hz => native z (Finset.mem_filter.mp hz).1) (fun z hz => bad z (back hz))
        (fun z hz => lt_of_lt_of_le (Finset.mem_filter.mp hz).2 gt)
        (fun hu z hz => by
          have hu' : ultra := hu
          simpa only [threshold, if_pos hu', very] using (Finset.mem_filter.mp hz).2))
      (fun z hz => deg z (back hz)) (fun z hz => many z (back hz))
      (fun z hz => agree z (back hz)) (fun z hz => bad z (back hz))
  have cover : S ⊆ excluded ∪ (large ∪ small) := by
    intro z hz
    by_cases he : z ∈ excluded
    · exact Finset.mem_union_left _ he
    · have hr : z ∈ retained := Finset.mem_sdiff.mpr ⟨hz, he⟩
      apply Finset.mem_union_right
      rcases lt_or_ge (G_val f.WF f.k (Az z)) threshold with gap | gap
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, gap⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, gap⟩)
  have total := (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le large small) _))
  omega

private theorem hard_quartic_model_bound (core : JetStabilizedPricing)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (seed : wYZ q f.F ≤ 1902) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    S.card ≤ 6_140_000_000_000_000_000 * q := by
  have fitted z hz i hi := (agree z hz i).mp hi
  by_cases dense : 114 * q + 1 ≤ mixed q f.F
  · have bound := BinaryHighFactor6410.high_factor hq f seed lo hi.le dense
      S P Az deg many fitted onF bad
    omega
  rcases B6410GroupedAlphabet.labels_or_small hq f (by omega) S P Az deg onF many agree bad with
    bound | twiceCharge
  · omega
  have charge : B6407LabelAlphabet.charge f < 187257 := by
    unfold B6407LabelAlphabet.charge B6410GroupedAlphabet.twiceCharge at *
    omega
  by_cases sparse : 42 * q + 1 ≤ mixed q f.F
  · have threes : (B6407LabelAlphabet.forced f).card ≤ 62419 := by
      unfold B6407LabelAlphabet.charge at charge
      omega
    by_cases b0 : 5282479 ≤ f.WF
    · have bound := BinaryHighFactor6410.high_factor_of_order_three_cap43 (q:=q) 62419 5282479 42
        (BinaryHighFactor6410.sparse44_0 hq) hq f seed b0 hi.le sparse
        threes S P Az deg many fitted onF bad
      omega
    rcases sparse_width44 f lo hi.le seed S P Az deg onF many agree with small | vn
    · omega
    have few : (B6407LabelAlphabet.forced f).card ≤ 39605 := by
      change B6407GateOrdinary.count f.k 3 ≤ 39605
      omega
    have bound := BinaryHighFactor6410.high_factor_of_order_three_cap43 (q:=q) 39605 5242874 42
      (BinaryHighFactor6410.sparse44_1 hq) hq f seed lo hi.le sparse
      few S P Az deg many fitted onF bad
    omega
  exact (retained_bound core hq f seed lo hi (by omega) charge S P Az deg onF many agree bad).trans (by omega)

theorem linear_bound_6410 (core : B6407NativeLabelAssembly.JetStabilizedPricing) :
    B6410FactorCases.LinearFactorBound 6_140_000_000_000_000_000 12_280_000_000_000_000_000 := by
  classical
  intro u₀ u₁ q hq F irr invariant slope hw _ hz S P Az deg onF many agree bad
  let W := wdeg wY F
  obtain ⟨fc, hF_eq, _⟩ :=
    (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W) (s := 1) (by decide) F).mp
      ⟨invariant, slope.le, le_rfl⟩
  by_cases case4 : (F.coeff 1).natDegree = 4 ∧ (F.coeff 0).natDegree ≤ 5 ∧ (W : ℚ) / wY < 28 / 5
  · obtain ⟨hquart, hdeg0, hlt⟩ := case4
    have ⟨hlo, hhi⟩ := wf_bounds irr slope hquart hlt
    have hdeg_all : ∀ j, (F.coeff j).natDegree ≤ 5 := by
      intro j
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · exact hdeg0
      · omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j)]; simp
    let Loc (i : I) : LocalPoly (Polynomial K) :=
      B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc
    have hLoc_ne (i : I) : Loc i ≠ 0 :=
      B6401PointSurplus.localShift_ne_zero (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) fc
        (hF_eq ▸ irr.ne_zero)
    let k (i : I) : ℕ := B6401PointSurplus.exactTwOrd (Loc i)
    let f : Model u₀ u₁ q := {
      WF := W
      fc := fc
      F := F
      eq := hF_eq
      fw := rfl
      qz := hz.trans (by decide)
      slope := slope
      invariant := invariant
      irreducible := irr
      lifted := B6401Main.irreducible_liftCRat_of_irred irr (by omega)
      degree := hdeg_all
      quartic := hquart
      k := k
      ord := fun i => B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
      exactOrd := fun i => B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)
      lower := (by decide : wY - 1 ≤ 5242874).trans hlo
    }
    have hcard_cap : S.card ≤ 6_140_000_000_000_000_000 * q :=
      hard_quartic_model_bound core hq f (f.qz.trans (by decide)) hlo hhi S P Az deg onF many agree bad
    have hQ : (S.card : ℚ) ≤ ((6_140_000_000_000_000_000 * q : ℕ) : ℚ) := by exact_mod_cast hcard_cap
    rcases hq with rfl | rfl <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]; norm_num at hQ ⊢; linarith)
  · have hW_cMax : (W : ℚ) / (wY : ℚ) ≤ B6410CertsT1T2.cMax := by
      rw [div_le_iff₀ (by decide : (0 : ℚ) < wY)]
      have hnat : W ≤ 20751299 := by omega
      have h : (W : ℚ) ≤ 20751299 := by exact_mod_cast hnat
      norm_num [wY, B6410CertsT1T2.cMax]
      linarith
    have seed : wYZ q F ≤ 349 := by omega
    have ci := B6410CertsT1T2.small_linear (D_ZF := 349) u₀ u₁ hq hW_cMax le_rfl fc
      (hF_eq ▸ B6401Main.irreducible_liftCRat_of_irred irr (by omega))
      (hF_eq ▸ slope) (by rw [← hF_eq]) (hF_eq ▸ seed) S P Az deg (hF_eq ▸ onF) many agree bad (hF_eq ▸ case4)
    rcases hq with rfl | rfl <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]; exact ci.trans (by norm_num))

end ProximityPrize.SubmissionBinaryLower.B6410LinearComplete
end UnitOfLinearComplete6410

-- Source unit Binary6410CertsT3Part0.lean
section UnitOfBinary6410CertsT3Part0
namespace ProximityPrize.SubmissionBinaryLower.B6410CertsT3
open B6407IntSmallCerts B6410PointSurplus
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536


def checkT3Entry (c : T3Cert) : Bool :=
  B6410TiltedT3.recoveryRow c || B6410PointSurplus.checkT3Cert c

def certsT3_2B : List T3_2BCert := [
  ⟨11534323, 1048575, 502267341, 44739200, 14, 5, 0, 0, 0, 0, 78266359, 0, 72826954, 30748267, 42078688, 1000000000, 5049443, 10940459, 544948451664, 484926, 471166567, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨502267341, 44739200, 1147, 100, 100, 12, 0, 0, 0, 0, 47003351, 10108248, 25270619, 0, 25270619, 1000000000, 3032475, 6570361, 23285123660000, 234711, 784317016, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_2B_ok : certsT3_2B.all B6410PointSurplus.checkT3_2BCert = true := by decide +kernel

def certsT3_0Block0 : List T3Cert := [
  ⟨2, 2, 2, false, 0, 0, 4194298, 1048575, 1979, 100, 361, 52, 168380644, 56126882, 56126882, 0, 134222421, 134222421, 0, 0, 0, 1000000000, 0, 279560999872859, 426005, 235710019, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 4, 0, 4194298, 1048575, 1979, 100, 170, 12, 0, 0, 0, 0, 0, 56153211, 0, 0, 14038303, 1000000000, 0, 58114344404200, 1358374, 344989337, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 6, 0, 6291448, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 75112501, 0, 0, 12518751, 1000000000, 0, 21088499970000, 5601961, 627705810, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 8, 0, 8388598, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 80120000, 0, 0, 10015000, 1000000000, 0, 21288800000000, 22614134, 906686025, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 10, 0, 10485748, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 240, 0, 0, 24, 10000, 0, 2118000, 2877248, 763853753, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 12, 0, 12582898, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 25836561, 0, 0, 2153047, 1000000000, 0, 138322860608, 11251393, 994421720, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 14, 0, 0, 1, 1000, 0, 145296, 388763, 965025000, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 125000000, 0, 0, 7812500, 1000000000, 0, 243000000000, 104327032, 651231891, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 3, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 74, 0, 0, 4, 10000, 0, 1506752, 260779, 594987965, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 5, 0, 5242873, 1048575, 1979, 100, 100, 12, 117939153, 39313051, 39313051, 0, 0, 0, 71535715, 0, 14307143, 1000000000, 0, 20945428560000, 3083170, 830988187, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 6, 0, 6291448, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 75112500, 0, 12518750, 1000000000, 0, 21088500000000, 1493493, 167347763, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 8, 0, 8388598, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 80120000, 0, 10015000, 1000000000, 0, 21288800000000, 3259039, 130667280, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 10, 0, 10485748, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 240, 0, 24, 10000, 0, 2118000, 3288736, 873097193, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 12, 0, 12582898, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 25836561, 0, 2153047, 1000000000, 0, 138322860608, 9774950, 863931003, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 14, 0, 1, 1000, 0, 145296, 329583, 818129477, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 125000000, 0, 7812500, 1000000000, 0, 243000000000, 57311887, 357753257, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 4, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 74, 0, 4, 10000, 0, 1506752, 206761, 471743514, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 6, false, 0, 0, 7340023, 1048575, 1979, 100, 100, 12, 82826102, 39838051, 1050000, 0, 99100001, 38788051, 99100000, 0, 0, 1000000000, 0, 22111000000000, 36397, 17078360, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 8, false, 0, 0, 9437173, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 244444031, 0, 244444031, 0, 0, 1000000000, 0, 212422328064, 4137866, 846667303, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 10, false, 0, 0, 11534323, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 28, 0, 28, 0, 0, 1000, 0, 214200, 1289213, 524053224, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 12, false, 0, 0, 13631473, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 28194357, 0, 28194357, 0, 0, 1000000000, 0, 140173366912, 8822702, 996417669, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 14, false, 0, 0, 15728623, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 140625000, 0, 140625000, 0, 0, 1000000000, 0, 247000000000, 100037759, 691946269, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 16, false, 0, 0, 17825773, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 140625000, 0, 140625000, 0, 0, 1000000000, 0, 247000000000, 100037759, 691946269, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨2, 2, 18, false, 0, 0, 19922923, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 8, 0, 8, 0, 0, 1000, 0, 150880, 3153845, 959490167, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block0_ok : certsT3_0Block0.all checkT3Entry = true := by decide +kernel

def certsT3_0Block1 : List T3Cert := [
  ⟨4, 2, 2, false, 0, 0, 6291448, 1048575, 1979, 100, 100, 12, 78101102, 39050551, 0, 0, 100150000, 100150000, 0, 0, 0, 1000000000, 0, 21088500000000, 12456497, 750080389, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 3, true, 6, 0, 6291448, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 75112500, 0, 0, 12518750, 1000000000, 0, 21088500000000, 7282962, 816063385, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 3, true, 8, 0, 8388598, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 80120000, 0, 0, 10015000, 1000000000, 0, 21288800000000, 22614134, 906686025, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 3, true, 10, 0, 10485748, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 240, 0, 0, 24, 10000, 0, 2118000, 2877248, 763853753, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 3, true, 12, 0, 12582898, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 25836561, 0, 0, 2153047, 1000000000, 0, 138322860608, 1294435, 114404866, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 3, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 14, 0, 0, 1, 1000, 0, 145296, 388763, 965025000, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 3, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 125000000, 0, 0, 7812500, 1000000000, 0, 243000000000, 104327032, 651231891, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 3, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 74, 0, 0, 4, 10000, 0, 1506752, 260779, 594987965, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 4, true, 6, 0, 6291448, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 54627273, 0, 0, 27313637, 9104546, 1000000000, 0, 21361636340000, 851237, 406108995, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 4, true, 8, 0, 8388598, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 0, 22800001, 11400001, 1000000000, 0, 5373999990000, 7852873, 488626569, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 4, true, 10, 0, 10485748, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 60, 24, 10000, 0, 2130000, 502518, 655389815, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 4, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 6, 2, 1000, 0, 213800, 7476023, 993039032, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 4, true, 14, 0, 14680048, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 21448438, 6128125, 1000000000, 0, 22091718740000, 51105724, 746427413, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 4, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 31250000, 7812500, 1000000000, 0, 247000000000, 113388601, 784291932, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 4, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 31640626, 7031250, 1000000000, 0, 247449999872, 135556602, 949165225, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 5, true, 6, 0, 6291448, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 30891316, 0, 0, 23604894, 10588043, 1000000000, 0, 21406141260000, 69790, 107148641, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 5, true, 8, 0, 8388598, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 0, 20019513, 12512196, 1000000000, 0, 5382341455000, 1169581, 120871917, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 5, true, 10, 0, 10485748, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 37867740, 18933870, 1000000000, 0, 216835151360, 24123551, 627279372, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 5, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 2, 2, 2, 2, 2, 2, 2, 4510113, 1879215, 1000000000, 2, 215515275700, 3541735, 866860053, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 5, true, 14, 0, 14680048, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 17158750, 6128125, 1000000000, 0, 22349100000000, 31950959, 515067474, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 5, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 21693406, 6779190, 1000000000, 0, 258605556736, 64146427, 473535124, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 5, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 15661528, 4350425, 1000000000, 0, 276233586688, 132554813, 983353716, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 6, true, 7, 0, 7340023, 1048575, 1979, 100, 170, 12, 0, 0, 0, 0, 10191230, 10191230, 0, 9559217, 8193615, 1000000000, 0, 60333886310400, 300788, 797192655, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 6, true, 8, 0, 8388598, 1048575, 1979, 100, 28, 4, 106717687, 21343537, 21343537, 0, 0, 0, 0, 10374150, 7780612, 1000000000, 0, 1711000004544, 185939, 78346197, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block1_ok : certsT3_0Block1.all checkT3Entry = true := by decide +kernel

def certsT3_0Block2 : List T3Cert := [
  ⟨4, 2, 6, true, 10, 0, 10485748, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 0, 13944445, 8366667, 1000000000, 0, 5597833315000, 6276974, 285789175, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 6, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1000, 0, 215000, 3331210, 735622317, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 6, true, 14, 0, 14680048, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 14298959, 6128125, 1000000000, 0, 22520687460000, 49624637, 859407182, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 6, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 14370371, 5388889, 1000000000, 0, 22647110980000, 74675835, 980875663, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 6, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 13029696, 4343232, 1000000000, 0, 277304972800, 25253587, 192931902, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 8, true, 9, 0, 9437173, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 21265221, 31833642, 0, 10568422, 10568422, 1000000000, 0, 5582421010000, 8393899, 968251603, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 8, true, 10, 0, 10485748, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 23630751, 18904601, 1000000000, 0, 222369591296, 1145201, 64071713, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 8, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1000, 0, 215600, 3007846, 993205563, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 8, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 2869085, 1639477, 1000000000, 0, 141923855232, 1656515, 242878947, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 8, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 10777778, 5388889, 1000000000, 0, 22862666560000, 16631283, 235094684, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 8, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 9788455, 4350425, 1000000000, 0, 278488846720, 122720672, 974057871, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 10, false, 0, 0, 11534323, 1048575, 1979, 100, 100, 12, 79676102, 39838051, 0, 0, 98050000, 39838051, 0, 9805000, 0, 1000000000, 0, 23525700000000, 1757111, 182352504, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 12, false, 0, 0, 13631473, 1048575, 1979, 100, 100, 12, 78626102, 39313051, 0, 0, 98050000, 39313051, 0, 8170834, 0, 1000000000, 0, 23623749960000, 18673922, 669629197, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 14, false, 0, 0, 15728623, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 226, 0, 0, 16, 0, 10000, 0, 2216000, 937390, 429319897, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 16, false, 0, 0, 17825773, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 20357896, 0, 0, 1272368, 0, 1000000000, 0, 145693981696, 2645690, 536712819, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 2, 18, false, 0, 0, 19922923, 1048575, 1979, 100, 8, 6, 171875001, 85937501, 0, 0, 85937500, 85937500, 0, 4774306, 0, 1000000000, 0, 284166666496, 36005484, 337887917, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 4, true, 6, 0, 6291448, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 60090001, 0, 0, 10015001, 1000000000, 0, 21088499950000, 6921938, 775610289, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 4, true, 8, 0, 8388598, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 68400001, 0, 0, 8550001, 1000000000, 0, 5373999997500, 11100015, 509845769, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 4, true, 10, 0, 10485748, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 162165067, 0, 0, 16216507, 1000000000, 0, 210652901376, 9004213, 142643903, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 4, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 197, 0, 0, 16, 10000, 0, 2150000, 1829316, 376912157, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 4, true, 14, 0, 14680048, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 76261112, 0, 0, 5447223, 1000000000, 0, 22044055480000, 56486540, 810904617, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 4, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 112500000, 0, 0, 7031250, 1000000000, 0, 247000000000, 54215075, 374997489, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 4, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 115056819, 0, 0, 6392046, 1000000000, 0, 247818181312, 32147741, 227387870, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 6, 0, 6291448, 1048575, 151, 16, 125, 22, 65658463, 0, 65658463, 0, 0, 92793600, 0, 0, 15465601, 1000000000, 0, 35388400000000, 17314, 217000819, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 6, 0, 151, 16, 103, 8, 100, 12, 0, 0, 0, 0, 0, 59460000, 0, 0, 9910000, 1000000000, 0, 21714600000000, 16664007, 555743972, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 6, 0, 103, 8, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 58830001, 0, 0, 9805000, 1000000000, 0, 21760800000000, 63123913, 967064513, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block2_ok : certsT3_0Block2.all checkT3Entry = true := by decide +kernel

def certsT3_0Block3 : List T3Cert := [
  ⟨4, 4, 5, true, 8, 0, 8388598, 1048575, 1979, 100, 28, 4, 15943878, 3188776, 3188776, 0, 0, 51870748, 0, 0, 6483844, 1000000000, 0, 1711000001408, 2114851, 990210558, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 10, 0, 10485748, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 71714286, 0, 0, 7171429, 1000000000, 0, 5627714280000, 7913889, 417056834, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 197, 0, 0, 16, 10000, 0, 2169200, 147916, 829017473, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 20409847, 0, 0, 1457846, 1000000000, 0, 142042994176, 4228672, 667882615, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 77600000, 0, 0, 4850000, 1000000000, 0, 22992000000000, 46267154, 685341895, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 5, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 79363637, 0, 0, 4409091, 1000000000, 0, 23097818140000, 13408067, 158041943, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 6, true, 7, 0, 7340023, 1048575, 1979, 100, 171, 48, 0, 0, 0, 0, 104943383, 104943383, 159259571, 0, 22751368, 1000000000, 0, 73008454496624, 64067, 492738750, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 6, true, 8, 0, 8388598, 1048575, 1979, 100, 28, 4, 15943878, 3188776, 3188776, 0, 0, 0, 51870748, 0, 6483844, 1000000000, 0, 1711000001408, 556377, 260506916, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 6, true, 10, 0, 10485748, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 71714286, 0, 7171429, 1000000000, 0, 5627714280000, 12223896, 644191963, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 6, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 197, 0, 16, 10000, 0, 2169200, 173050, 969910289, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 6, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 20409847, 0, 1457846, 1000000000, 0, 142042994176, 5256902, 830283397, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 6, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 77600000, 0, 4850001, 1000000000, 0, 22991999920000, 35709725, 528958291, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 6, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 79363637, 0, 4409091, 1000000000, 0, 23097818140000, 57321097, 675648439, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 8, true, 9, 0, 9437173, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 37117852, 37117852, 69507693, 0, 7723077, 1000000000, 0, 5594615380000, 4154029, 363977274, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 8, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 72098215, 0, 7209822, 1000000000, 0, 3611142851200, 15422419, 810557123, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 8, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 197, 0, 16, 10000, 0, 2169200, 173050, 969910289, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 8, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 20409847, 0, 1457846, 1000000000, 0, 142042994176, 5256902, 830283397, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 8, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 77600001, 0, 4850001, 1000000000, 0, 22991999860000, 37456464, 554832169, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 8, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 79363637, 0, 4409091, 1000000000, 0, 23097818140000, 10421545, 122839599, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 10, false, 0, 0, 11534323, 1048575, 1979, 100, 100, 12, 159352203, 39838051, 0, 0, 98050001, 39838051, 98050000, 0, 0, 1000000000, 0, 24114000000000, 2175939, 700926046, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 12, false, 0, 0, 13631473, 1048575, 1979, 100, 100, 12, 161452203, 40363051, 0, 0, 97000000, 40363051, 97000001, 0, 0, 1000000000, 0, 24156000000000, 20921157, 876551863, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 14, false, 0, 0, 15728623, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 23, 0, 23, 0, 0, 1000, 0, 222200, 112600, 482374959, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 16, false, 0, 0, 17825773, 1048575, 1979, 100, 8, 2, 190655752, 47663938, 0, 0, 156250000, 47663938, 156250000, 0, 0, 10000000000, 0, 1480000000000, 3569228, 946561823, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨4, 4, 18, false, 0, 0, 19922923, 1048575, 1979, 100, 8, 6, 343750001, 85937500, 0, 0, 85937500, 85937501, 85937500, 0, 0, 1000000000, 0, 286000000064, 41885957, 357888729, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block3_ok : certsT3_0Block3.all checkT3Entry = true := by decide +kernel

def certsT3_0Block4 : List T3Cert := [
  ⟨6, 2, 2, false, 0, 0, 8388598, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 262259118, 262259118, 0, 0, 0, 1000000000, 0, 191077082240, 19504926, 545480633, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 3, false, 0, 0, 8388598, 1048575, 1979, 100, 100, 12, 79151102, 39575551, 0, 0, 99100000, 0, 39575551, 19820000, 0, 1000000000, 0, 22111000000000, 8810910, 691062953, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 4, true, 8, 0, 8388598, 1048575, 1979, 100, 170, 12, 0, 0, 0, 0, 0, 0, 0, 8901705, 6676279, 1000000000, 0, 60459592524800, 3371986, 596586737, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 4, true, 10, 0, 10485748, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 4713087, 2827853, 1000000000, 0, 138071527680, 1531045, 914447566, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 4, true, 12, 0, 12582898, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 4289711, 2144856, 1000000000, 0, 139469256576, 645746, 90732153, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 4, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 3809419, 1632608, 1000000000, 0, 141108572288, 6505967, 633244200, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 4, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 3472223, 1302084, 1000000000, 0, 142222219776, 10482466, 839036721, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 4, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 3515626, 1171875, 1000000000, 0, 142299999872, 9518477, 780866481, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 5, true, 8, 0, 8388598, 1048575, 1979, 100, 50, 7, 147257143, 29451429, 29451429, 0, 0, 0, 0, 11474286, 10040000, 1000000000, 0, 5584685710000, 2156180, 985417997, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 5, true, 10, 0, 10485748, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 0, 11952381, 8366667, 1000000000, 0, 5627714277500, 6504375, 342776464, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 5, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 32, 19, 10000, 0, 2163600, 1524141, 997199230, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 5, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 3277159, 1638579, 1000000000, 0, 141771522688, 56909, 7638247, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 5, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 12317461, 5388889, 1000000000, 0, 22770285580000, 42505954, 581855365, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 5, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 12471429, 4850000, 1000000000, 0, 22825714260000, 19036917, 207733054, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 6, true, 8, 0, 8388598, 1048575, 1979, 100, 361, 52, 201907985, 40381597, 40381597, 0, 31490569, 0, 0, 15745285, 11808964, 1000000000, 0, 301257880572404, 398142, 443516257, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 6, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 11470171, 9176137, 1000000000, 0, 3609045440000, 11297420, 765065783, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 6, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1000, 0, 216200, 381239, 249433006, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 6, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 3, 2, 2, 2, 2, 2, 2, 2, 4478521, 2559156, 1000000000, 2, 182164618112, 1143245, 800316366, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 6, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 10777778, 5388889, 1000000000, 0, 23078222120000, 10068973, 154068139, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 6, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 10912500, 4850000, 1000000000, 0, 23137500000000, 82500603, 983946818, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 7, true, 8, 0, 8388598, 1048575, 1979, 100, 171, 48, 238745385, 47749077, 47749077, 0, 87767579, 0, 0, 29255860, 21941895, 1000000000, 0, 76142940966100, 1246155, 695741014, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 7, true, 10, 0, 10485748, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 0, 10680852, 9612766, 1000000000, 0, 5641446780000, 6969771, 688323820, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 7, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 9345239, 7008929, 1000000000, 0, 3732523769600, 21178680, 914848559, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 7, true, 14, 0, 14680048, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 23, 15, 10000, 0, 2195500, 2464039, 970057278, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 7, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 2204034, 1239769, 1000000000, 0, 144196457472, 4224735, 606476503, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 7, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 9700000, 4850000, 1000000000, 0, 23380000000000, 52594784, 676163681, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 8, true, 9, 0, 9437173, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 40070793, 1682558, 0, 11811765, 8858824, 1000000000, 0, 5615058810000, 508214, 997077463, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 8, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 10093750, 10093750, 1000000000, 0, 3629600000000, 2404776, 397531193, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 8, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 8410715, 7008929, 1000000000, 0, 3762428537600, 10427980, 564366919, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block4_ok : certsT3_0Block4.all checkT3Entry = true := by decide +kernel

def certsT3_0Block5 : List T3Cert := [
  ⟨6, 2, 8, true, 14, 0, 14680048, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 21, 15, 10000, 0, 2198000, 1826602, 797609617, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 8, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 1984903, 1240564, 1000000000, 0, 144472467712, 1164753, 198763795, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 8, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 8730000, 4850000, 1000000000, 0, 23574000000000, 61414878, 842059913, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 10, true, 11, 0, 11534323, 1048575, 1979, 100, 28, 4, 0, 0, 0, 0, 0, 23433855, 0, 5407054, 6488465, 1000000000, 0, 1788826092144, 1203402, 972455303, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 10, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 7008929, 7008929, 1000000000, 0, 3807285689600, 4526011, 394651654, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 10, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 11438511, 9804438, 1000000000, 0, 256239472384, 68449655, 996056084, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 10, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 3, 2, 2, 2, 2, 2, 2, 2, 2218360, 1663771, 1000000000, 2, 189956818304, 2130855, 655232986, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 10, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 7275000, 4850000, 1000000000, 0, 23865000000000, 62786262, 956246345, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 12, false, 0, 0, 13631473, 1048575, 1979, 100, 100, 12, 80726102, 40363051, 0, 0, 97000000, 40363051, 0, 6928572, 0, 1000000000, 0, 24710285600000, 1100344, 637310283, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 14, false, 0, 0, 15728623, 1048575, 1979, 100, 100, 12, 79676102, 39838051, 0, 0, 97000001, 39838051, 0, 6062500, 0, 1000000000, 0, 24883500000000, 9603678, 530629619, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 16, false, 0, 0, 17825773, 1048575, 1979, 100, 50, 7, 78635704, 39317852, 0, 0, 93800001, 39317852, 0, 5211112, 0, 1000000000, 0, 6332444390000, 17047601, 493363694, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 2, 18, false, 0, 0, 19922923, 1048575, 1979, 100, 8, 2, 31250000, 15625000, 0, 0, 15625000, 15625000, 0, 781250, 0, 1000000000, 0, 149000000000, 1303727, 963282119, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 4, true, 8, 0, 8388598, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 174839412, 0, 0, 21854927, 1000000000, 0, 196671943424, 2146953, 154430690, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 4, true, 10, 0, 10485748, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 162227689, 0, 0, 16222769, 1000000000, 0, 210628052992, 37870124, 601472241, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 4, true, 12, 0, 12582898, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 143989931, 0, 0, 11999161, 1000000000, 0, 224205370112, 105119883, 974155202, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 4, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 122010782, 0, 0, 8715056, 1000000000, 0, 239646006656, 85507769, 640320600, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 4, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 112500001, 0, 0, 7031250, 1000000000, 0, 247000000000, 111879969, 773856875, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 4, true, 18, 0, 18874348, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 115056819, 0, 0, 6392046, 1000000000, 0, 247818181312, 118610501, 838957497, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 5, true, 8, 0, 8388598, 1048575, 1979, 100, 28, 4, 15943878, 3188776, 3188776, 0, 22678409, 51870748, 0, 0, 6483844, 1000000000, 0, 1711000001408, 1280311, 846731130, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 5, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 72098215, 0, 0, 7209822, 1000000000, 0, 3611142851200, 16127317, 847603785, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 5, true, 12, 0, 12582898, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 197, 0, 0, 16, 10000, 0, 2169200, 147916, 829017473, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 5, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 20409847, 0, 0, 1457846, 1000000000, 0, 142042994176, 4228672, 667882615, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 5, true, 16, 0, 16777198, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 77600000, 0, 0, 4850001, 1000000000, 0, 22991999920000, 65510039, 970381786, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 5, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 79363637, 0, 0, 4409091, 1000000000, 0, 23097818140000, 9906049, 116763380, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 6, true, 8, 0, 8388598, 1048575, 17, 2, 52, 10, 138529339, 27705868, 27705868, 0, 28965093, 0, 0, 24562377, 12281188, 1000000000, 0, 6433833360288, 226337, 200000000, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 6, true, 8, 0, 17, 2, 1979, 100, 52, 10, 0, 0, 0, 0, 0, 0, 0, 24562377, 12281189, 1000000000, 0, 6433833325920, 4284101, 963202989, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 6, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 18024554, 7209822, 1000000000, 0, 3668821420800, 9154498, 914109819, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 6, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 18398438, 6132813, 1000000000, 0, 3720374982400, 23889311, 953734267, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 6, true, 14, 0, 14680048, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 46, 13, 10000, 0, 2197400, 1945561, 814009329, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 6, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 4462204, 1115551, 1000000000, 0, 144290244096, 3065928, 463896631, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block5_ok : certsT3_0Block5.all checkT3Entry = true := by decide +kernel

def certsT3_0Block6 : List T3Cert := [
  ⟨6, 4, 6, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 19840910, 4409091, 1000000000, 0, 23494636260000, 44953643, 600036457, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 7, true, 8, 0, 8388598, 1048575, 17, 2, 60, 10, 119791667, 23958333, 23958333, 0, 26397852, 4800630, 0, 21597222, 10798611, 1000000000, 0, 8384500017600, 1446923, 1000000000, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 7, true, 8, 0, 17, 2, 1979, 100, 60, 10, 0, 0, 0, 0, 21597223, 0, 0, 21597223, 10798612, 1000000000, 0, 8384499957600, 143363, 158951154, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 7, true, 10, 0, 10485748, 1048575, 1979, 100, 28, 4, 0, 0, 0, 0, 0, 0, 0, 11115160, 5557580, 1000000000, 0, 1763285720320, 1493955, 694436774, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 7, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 14718750, 6132813, 1000000000, 0, 3755699996800, 4148245, 212418513, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 7, true, 14, 0, 14680048, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 37, 13, 10000, 0, 2202600, 466124, 470787093, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 7, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 0, 0, 35751230, 11172259, 10000000000, 0, 1446188775168, 3690175, 701539407, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 7, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 15872728, 4409091, 1000000000, 0, 23732727160000, 13552891, 196515810, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 9, 0, 9437173, 1048575, 19, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 9, 0, 19, 2, 120753889, 8388600, 80, 14, 0, 0, 0, 0, 0, 0, 0, 16649640, 11099760, 1000000000, 0, 15594423040000, 562029, 354587938, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 9, 0, 120753889, 8388600, 1979, 100, 96, 18, 0, 0, 0, 0, 0, 0, 0, 18154046, 12102698, 1000000000, 0, 22909923247616, 66882185, 791214272, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 12016370, 7209822, 1000000000, 0, 3726499987200, 808937, 807023223, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 12265625, 6132813, 1000000000, 0, 3779249996800, 7735801, 488095462, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 20300469, 8700201, 1000000000, 0, 255341345152, 11301622, 155064335, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 3, 2, 2, 2, 2, 2, 2, 2, 3993047, 1497394, 1000000000, 2, 189900031616, 810137, 233209641, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 8, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 13227273, 4409091, 1000000000, 0, 23891454460000, 59475329, 915037101, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 10, true, 11, 0, 11534323, 1048575, 1979, 100, 8, 5, 0, 0, 0, 0, 5887108, 5887108, 0, 15755208, 11458333, 1000000000, 0, 216483334656, 404431, 498348449, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 10, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 9199219, 6132813, 1000000000, 0, 3808687484800, 2028014, 180278479, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 10, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 0, 15255672, 8717527, 1000000000, 0, 257203144960, 49929559, 769953760, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 10, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 3, 2, 2, 2, 2, 2, 2, 2, 2994786, 1497394, 1000000000, 2, 190283360640, 1207543, 610951915, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 10, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 0, 9920455, 4409091, 1000000000, 0, 24089863540000, 51909009, 864609974, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 12, true, 13, 0, 13631473, 1048575, 1979, 100, 24, 4, 0, 0, 0, 0, 0, 26804431, 0, 6438930, 4953023, 1000000000, 0, 1365452937984, 6655347, 521331008, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 12, true, 14, 0, 14680048, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 0, 7631945, 5451389, 1000000000, 0, 3858622211200, 14202833, 598686794, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 12, true, 16, 0, 16777198, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 0, 17, 11, 10000, 0, 2230200, 915875, 494593866, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 12, true, 18, 0, 18874348, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 0, 7674546, 4263637, 1000000000, 0, 6136790800000, 37379957, 665471724, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 14, false, 0, 0, 15728623, 1048575, 1979, 100, 10, 6, 344943279, 86235820, 0, 0, 130000001, 86235820, 0, 10833334, 0, 1000000000, 0, 421499999200, 29379331, 999045385, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 4, 16, false, 0, 0, 17825773, 1048575, 1979, 100, 10, 6, 254943279, 63735820, 0, 0, 130000000, 63735820, 0, 9285715, 0, 1000000000, 0, 422428571000, 45053829, 587693930, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block6_ok : certsT3_0Block6.all checkT3Entry = true := by decide +kernel

def certsT3_0Block7 : List T3Cert := [
  ⟨6, 4, 18, false, 0, 0, 19922923, 1048575, 1979, 100, 8, 3, 2, 2, 2, 2, 14280803, 2, 2, 892553, 2, 1000000000, 2, 200345488512, 5052689, 766712841, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 6, true, 8, 0, 8388598, 1048575, 1979, 100, 28, 4, 31887755, 6377551, 0, 0, 22678409, 49016035, 0, 0, 5329810, 1000000000, 0, 1716000018640, 450373, 289848443, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 6, true, 10, 0, 10485748, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 141784501, 0, 0, 14178451, 1000000000, 0, 222369592768, 17256409, 965460682, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 6, true, 12, 0, 12582898, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 127902905, 0, 0, 10658576, 1000000000, 0, 235513712640, 765339, 11947393, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 6, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 3, 2, 2, 2, 2, 2, 28662523, 2, 2, 2047325, 1000000000, 2, 182393926528, 460371, 864190712, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 6, true, 16, 0, 16777198, 1048575, 1979, 100, 8, 2, 0, 0, 0, 0, 0, 16226197, 0, 0, 1014137, 1000000000, 0, 144134475264, 425377, 58936509, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 6, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 72750000, 0, 0, 4041667, 1000000000, 0, 23428500000000, 50370812, 657826375, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 7, true, 8, 0, 8388598, 1048575, 89, 10, 160, 13, 29402050, 0, 29402050, 0, 29402050, 39564733, 0, 0, 4945592, 1000000000, 0, 55904857049600, 1077753, 10000000000, ⟨false, 0, 0, 0, 0, 0, 0, 0, 2088124268254092, 197823385912313382⟩⟩,
  ⟨6, 6, 7, true, 8, 0, 89, 10, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 56628572, 0, 0, 7078572, 1000000000, 0, 22677285680000, 135088, 481811935, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 7, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 63085938, 0, 0, 6308594, 1000000000, 0, 3726499996800, 747873, 746092070, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 7, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 65416667, 0, 0, 5451389, 1000000000, 0, 3792333331200, 8413634, 609476111, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 7, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 109684794, 0, 0, 7834629, 1000000000, 0, 256875374080, 64438373, 966477941, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 7, true, 16, 0, 16777198, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 16, 0, 0, 1, 1000, 0, 222400, 628496, 176952553, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 7, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 72750000, 0, 0, 4041667, 1000000000, 0, 24156000000000, 53649575, 918907706, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 8, true, 9, 0, 9437173, 1048575, 19, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 8, true, 9, 0, 19, 2, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 59460000, 0, 6606667, 1000000000, 0, 22903800000000, 873329, 960644310, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 8, true, 10, 0, 10485748, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 63085938, 0, 6308594, 1000000000, 0, 3726499996800, 640951, 639433962, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 8, true, 12, 0, 12582898, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 65416667, 0, 5451389, 1000000000, 0, 3792333331200, 13069966, 946777683, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 8, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 109653663, 0, 7832405, 1000000000, 0, 256887897728, 61548755, 922309062, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 8, true, 16, 0, 16777198, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 16, 0, 1, 1000, 0, 222400, 2180374, 613883239, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 8, true, 18, 0, 18874348, 1048575, 1979, 100, 100, 12, 0, 0, 0, 0, 0, 0, 72750000, 0, 4041667, 1000000000, 0, 24156000000000, 13445590, 230295573, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 10, true, 11, 0, 11534323, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 37287846, 37287846, 63492648, 0, 5772059, 1000000000, 0, 3767705873600, 123468, 18263311, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 10, true, 12, 0, 12582898, 1048575, 1979, 100, 20, 4, 0, 0, 0, 0, 0, 0, 64166667, 0, 5347223, 1000000000, 0, 964333332800, 3330086, 249148909, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 10, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 109653663, 0, 7832405, 1000000000, 0, 256887897728, 55387057, 829975877, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 10, true, 16, 0, 16777198, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 16, 0, 1, 1000, 0, 222400, 2180374, 613883239, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block7_ok : certsT3_0Block7.all checkT3Entry = true := by decide +kernel

def certsT3_0Block8 : List T3Cert := [
  ⟨6, 6, 10, true, 18, 0, 18874348, 1048575, 1979, 100, 50, 7, 0, 0, 0, 0, 0, 0, 72000001, 0, 4000001, 1000000000, 0, 6090999980000, 49340263, 858843266, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 12, true, 13, 0, 13631473, 1048575, 1979, 100, 20, 4, 0, 0, 0, 0, 28313756, 28313756, 65855264, 0, 5065790, 1000000000, 0, 969736839200, 2059660, 103569689, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 12, true, 14, 0, 14680048, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 0, 0, 109653663, 0, 7832405, 1000000000, 0, 256887897728, 65714171, 984727783, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 12, true, 16, 0, 16777198, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 0, 0, 16, 0, 1, 1000, 0, 222400, 2180374, 613883239, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 12, true, 18, 0, 18874348, 1048575, 1979, 100, 40, 6, 0, 0, 0, 0, 0, 0, 71484375, 0, 3971355, 1000000000, 0, 3915000000000, 16677697, 293244273, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 14, false, 0, 0, 15728623, 1048575, 1979, 100, 10, 6, 517414919, 86235820, 0, 0, 130000000, 86235820, 130000000, 0, 0, 1000000000, 0, 428000000000, 11084103, 359221636, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 16, false, 0, 0, 17825773, 1048575, 1979, 100, 10, 3, 1061668, 176947, 2, 2, 55000003, 176947, 55000003, 2, 2, 1000000000, 2, 280999998800, 771705, 474358123, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨6, 6, 18, false, 0, 0, 19922923, 1048575, 1979, 100, 10, 6, 780000000, 130000000, 0, 0, 130000001, 130000001, 130000000, 0, 0, 1000000000, 0, 428000000000, 74897369, 553181525, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨8, 2, 2, false, 0, 0, 10485748, 1048575, 1979, 100, 10, 2, 0, 0, 0, 0, 29, 29, 0, 0, 0, 1000, 0, 210700, 299581, 45970893, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨8, 2, 3, false, 0, 0, 10485748, 1048575, 1979, 100, 8, 6, 0, 0, 0, 0, 227118765, 0, 0, 32445538, 0, 1000000000, 0, 216857596160, 33212605, 859802466, ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
]

theorem certsT3_0Block8_ok : certsT3_0Block8.all checkT3Entry = true := by decide +kernel

def certsT3_0 : List T3Cert := certsT3_0Block0 ++ certsT3_0Block1 ++ certsT3_0Block2 ++ certsT3_0Block3 ++ certsT3_0Block4 ++ certsT3_0Block5 ++ certsT3_0Block6 ++ certsT3_0Block7 ++ certsT3_0Block8

theorem certsT3_0_ok : certsT3_0.all checkT3Entry = true := by
  simp only [certsT3_0, List.all_append, certsT3_0Block0_ok, certsT3_0Block1_ok, certsT3_0Block2_ok, certsT3_0Block3_ok, certsT3_0Block4_ok, certsT3_0Block5_ok, certsT3_0Block6_ok, certsT3_0Block7_ok, certsT3_0Block8_ok, Bool.true_and]


-- Table coverage follows.
end ProximityPrize.SubmissionBinaryLower.B6410CertsT3
end UnitOfBinary6410CertsT3Part0
