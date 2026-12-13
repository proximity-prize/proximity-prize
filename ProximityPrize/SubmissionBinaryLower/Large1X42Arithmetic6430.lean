import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407

/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BLarge1X42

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
  if k = 0 then 986 else if k = 1 then 974 else if k = 2 then 962 else 1184

def sourceWeight (t v : ℕ) : ℕ := 2850290731 + 468 * v - 12 * t

noncomputable def orderCount (k : I → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => k i = j).card

theorem sourceWeight_cast (t v : ℕ) (ht : t ≤ 629145) :
    (sourceWeight t v : ℤ) = 2850290731 - 12 * (t : ℤ) + 468 * (v : ℤ) := by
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
    rankKerD 986 346 = 284920562 ∧ localMoment 986 346 = 222085863526 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank1 :
    rankKerD 974 346 = 277487096 ∧ localMoment 974 346 = 214098359734 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank2 :
    rankKerD 962 346 = 270153422 ∧ localMoment 962 346 = 206305250758 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank3 :
    rankKerD 1184 346 = 421980221 ∧ localMoment 1184 346 = 384077733214 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank0 :
    rankKerD 986 345 = 284228851 ∧ localMoment 986 345 = 221439622310 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank1 :
    rankKerD 973 345 = 276201416 ∧ localMoment 973 345 = 212820250783 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank2 :
    rankKerD 960 345 = 268290760 ∧ localMoment 960 345 = 204428131190 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank3 :
    rankKerD 1181 345 = 418653856 ∧ localMoment 1181 345 = 380065080015 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def localCost (q T H k : ℕ) : ℤ :=
  (rankKerD (depth k) 346 : ℤ) * ((T : ℤ) + 1) - q * localMoment (depth k) 346 -
    ((rankKerD (depth k - k) 345 : ℤ) * ((T : ℤ) - H + 1) -
      q * localMoment (depth k - k) 345)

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
    affineMoments 1048575 346 2715 347 =
      ![60378, 13927192, 0, 14603698387804, 3793310656232089, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_full :
    affineMoments 1048575 346 2715 2715 =
      ![880890, 1269721400, 0, 1331397968297660, 2421185339875188665, 0, 0, 0] := by
  apply extendPairReceipt 1048575 346 2715 347 1184 0 346 0 347 0 0 (by decide) _ _ source_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_moments :
    moments 1048575 346 2715 =
      (880890, 1269721400, 1331397968297660, 2421185339875188665) := by
  rw [moments_eq_affineMoments, source_full]
  rfl

private theorem cofactor_early :
    affineMoments 1048575 345 2710 346 =
      ![60031, 13807130, 0, 14477804436185, 3749751348971915, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_full :
    affineMoments 1048575 345 2710 2710 =
      ![876793, 1261411676, 0, 1322684600570585, 2400885704097450395, 0, 0, 0] := by
  apply extendPairReceipt 1048575 345 2710 346 1182 0 345 0 346 0 0 (by decide) _ _ cofactor_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_moments :
    moments 1048575 345 2710 =
      (876793, 1261411676, 1322684600570585, 2400885704097450395) := by
  rw [moments_eq_affineMoments, cofactor_full]
  rfl

private def sourceDimension (q T : ℕ) (W : ℤ) : ℤ :=
  (W + 1) * (((T : ℤ) + 1) * 880890 - q * 1269721400) -
    (((T : ℤ) + 1) * 1331397968297660 - q * 2421185339875188665)

private def cofactorDimension (q T H : ℕ) (W WF : ℤ) : ℤ :=
  (W - WF + 2) * (((T : ℤ) - H + 1) * 876793 - q * 1261411676) -
    (((T : ℤ) - H + 1) * 1322684600570585 - q * 2400885704097450395)

private def margin (q H : ℕ) (W WF n₀ n₁ v : ℤ) : ℤ :=
  let T := 4768000 * q
  sourceDimension q T W - cofactorDimension q T H W WF - 2 * groupedCost q T H n₀ n₁ v

private theorem endpoint_positive (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ v : ℕ) (lower : 305001 ≤ t) (gap : 304327 + 2 * v ≤ t + 4 * n₀ + 2 * n₁) :
    0 < margin q ((if upper then 41 else 0) * q)
      (2850290731 - 12 * (t : ℤ) + 468 * (v : ℤ)) ((t : ℤ) + 5242874) n₀ n₁ v := by
  have hl : (305001 : ℤ) ≤ (t : ℤ) := by exact_mod_cast lower
  have hg : 304327 + 2 * (v : ℤ) ≤ (t : ℤ) + 4 * (n₀ : ℤ) + 2 * (n₁ : ℤ) := by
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
    (t n₀ n₁ v : ℕ) (ht : t ≤ 629145) (lower : 305001 ≤ t) (gap : 304327 + 2 * v ≤ t + 4 * n₀ + 2 * n₁) :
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

private theorem source_linear (W q T : ℕ) (hW : 1048575 * 2714 ≤ W) (r : q * 2714 ≤ T + 1) :
    (linearDimension 1048575 W 346 q T 2714 1 : ℤ) = sourceDimension q T W := by
  have h := dimension_eq_moments 1048575 W 346 q T 2714 1 (by decide) (by decide) hW r
  dsimp only at h
  rw [source_moments] at h
  dsimp only at h
  zify at h
  unfold sourceDimension
  linear_combination h

private theorem cofactor_linear (W WF q T H : ℕ) (hWF : WF ≤ W) (hT : H ≤ T)
    (hW : 1048575 * 2709 ≤ W - WF) (r : q * 2709 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 345 q (T - H) 2709 2 : ℤ) =
      cofactorDimension q T H W WF := by
  have h := dimension_eq_moments 1048575 (W - WF) 345 q (T - H) 2709 2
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
    (lo : 5242874 ≤ WF) (hl : 5547875 ≤ WF) (hi : WF < 5582875) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (gap : 304327 + 2 * orderCount k 3 ≤ WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1) :
    let W := sourceWeight (WF - 5242874) (orderCount k 3)
    let T := 4768000 * q
    (∑ i, Fintype.card (Seeds (depth (k i)) 346 q T)) +
        Fintype.card (TotalSlots wY (W - WF) 345 q (T - H) 2709) <
      Fintype.card (TotalSlots wY W 346 q T 2714) +
        ∑ i, Fintype.card (Seeds (depth (k i) - k i) 345 q (T - H)) := by
  dsimp only
  let W := sourceWeight (WF - 5242874) (orderCount k 3)
  let T := 4768000 * q
  change (∑ i, Fintype.card (Seeds (depth (k i)) 346 q T)) +
      Fintype.card (TotalSlots wY (W - WF) 345 q (T - H) 2709) <
    Fintype.card (TotalSlots wY W 346 q T 2714) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 345 q (T - H))
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hsW : 1048575 * 2714 ≤ W := by dsimp [W, sourceWeight]; omega
  have hcW : 1048575 * 2709 ≤ W - WF := by dsimp [W, sourceWeight]; omega
  have hWF : WF ≤ W := by omega
  have hsT : q * 2714 ≤ T + 1 := by unfold T; rcases hq with rfl | rfl <;> decide
  have hcT : q * 2709 ≤ T - H + 1 := by unfold T; rcases hq with rfl | rfl <;> omega
  have hloc (i : I) :
      localCost q T H (k i) =
        (Fintype.card (Seeds (depth (k i)) 346 q T) : ℤ) -
          Fintype.card (Seeds (depth (k i) - k i) 345 q (T - H)) := by
    have hd : depth (k i) ≤ 1184 := by unfold depth; split_ifs <;> decide
    have hc := Nat.sub_le (depth (k i)) (k i)
    have hrs : q * (346 + 2 * depth (k i)) ≤ T + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have hrc : q * (345 + 2 * (depth (k i) - k i)) ≤ T - H + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have a := seeds_exact _ _ _ _ hrs
    have b := seeds_exact _ _ _ _ hrc
    unfold localCost
    zify [hT] at a b
    linarith only [a, b]
  have low := (linearDimension_bounds 1048575 W 346 q T 2714 (by decide) hsW).1
  have high := (linearDimension_bounds 1048575 (W - WF) 345 q (T - H) 2709 (by decide) hcW).2
  have hp := margin_positive q H hq height (WF - 5242874) (orderCount k 0) (orderCount k 1)
    (orderCount k 3) (by omega) (by omega) gap
  rw [Nat.sub_add_cancel lo] at hp
  change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
  have hlin : (linearDimension 1048575 (W - WF) 345 q (T - H) 2709 2 : ℤ) +
      2 * (∑ i, localCost q T H (k i)) < (linearDimension 1048575 W 346 q T 2714 1 : ℤ) := by
    rw [source_linear W q T hsW hsT, cofactor_linear W WF q T H hWF hT hcW hcT,
      grouped_cost q T H k cap]
    unfold margin at hp
    dsimp only [T]
    linarith only [hp]
  simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
  change (∑ i, Fintype.card (Seeds (depth (k i)) 346 q T)) +
      Fintype.card (TotalSlots 1048575 (W - WF) 345 q (T - H) 2709) <
    Fintype.card (TotalSlots 1048575 W 346 q T 2714) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 345 q (T - H))
  omega

end Low35

end ProximityPrize.SubmissionBinaryLower.BLarge1X42
