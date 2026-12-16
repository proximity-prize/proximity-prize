import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularData6430
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407

/-!
# 64.39 quartic gate 2 (`Regular37`) endpoint and arithmetic lemmas
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Regular37

open B6401ContactKerD B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

attribute [local irreducible] rankKerD localMoment

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 750 : ℤ) * (T + 1) - q * localMoment m 750 -
    ((rankKerD (m - k) 749 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 749)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 3016 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 3008 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 3000 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 3080 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 4008 3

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
      -1384292921673863906659 + 4618208179805822 * t + 12519670557750662 * n₀ +
        6240821876697698 * n₁ - 4865142751917668 * n₃ + 5391109760 * nₑ
    else
      -1384272441624612981142 + 4618205873042174 * t + 12519668019272152 * n₀ +
        6240822462994582 * n₁ - 4865032614820198 * n₃ + 9092225680 * nₑ
  else
    if upper = false then
      -2768585841502092323646 + 9236416353453996 * t + 25039341098808366 * n₀ +
        12481643745074272 * n₁ - 9730285497348474 * n₃ + 10782219520 * nₑ
    else
      -2768544881403590472612 + 9236411739926700 * t + 25039336021851346 * n₀ +
        12481644917668040 * n₁ - 9730065223153534 * n₃ + 18184451360 * nₑ

private theorem gate2_exact_endpoint_1_false (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 1 (6000 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 0 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 1 false t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    g2_loc_4192_1550.1, g2_loc_4192_1550.2, g2_loc_4192_1549.1, g2_loc_4192_1549.2,
    g2_loc_3596_1550.1, g2_loc_3596_1550.2, g2_loc_3595_1549.1, g2_loc_3595_1549.2,
    g2_loc_3060_1550.1, g2_loc_3060_1550.2, g2_loc_3058_1549.1, g2_loc_3058_1549.2,
    g2_loc_3000_1550.1, g2_loc_3000_1550.2, g2_loc_2998_1549.1, g2_loc_2998_1549.2,
    g2_loc_3850_1550.1, g2_loc_3850_1550.2, g2_loc_3847_1549.1, g2_loc_3847_1549.2, part]
  ring

private theorem gate2_exact_endpoint_1_true (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 1 (6000 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 41 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 1 true t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    g2_loc_4192_1550.1, g2_loc_4192_1550.2, g2_loc_4192_1549.1, g2_loc_4192_1549.2,
    g2_loc_3596_1550.1, g2_loc_3596_1550.2, g2_loc_3595_1549.1, g2_loc_3595_1549.2,
    g2_loc_3060_1550.1, g2_loc_3060_1550.2, g2_loc_3058_1549.1, g2_loc_3058_1549.2,
    g2_loc_3000_1550.1, g2_loc_3000_1550.2, g2_loc_2998_1549.1, g2_loc_2998_1549.2,
    g2_loc_3850_1550.1, g2_loc_3850_1550.2, g2_loc_3847_1549.1, g2_loc_3847_1549.2, part]
  ring

private theorem gate2_exact_endpoint_2_false (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 2 (6000 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 0 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 2 false t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    g2_loc_4192_1550.1, g2_loc_4192_1550.2, g2_loc_4192_1549.1, g2_loc_4192_1549.2,
    g2_loc_3596_1550.1, g2_loc_3596_1550.2, g2_loc_3595_1549.1, g2_loc_3595_1549.2,
    g2_loc_3060_1550.1, g2_loc_3060_1550.2, g2_loc_3058_1549.1, g2_loc_3058_1549.2,
    g2_loc_3000_1550.1, g2_loc_3000_1550.2, g2_loc_2998_1549.1, g2_loc_2998_1549.2,
    g2_loc_3850_1550.1, g2_loc_3850_1550.2, g2_loc_3847_1549.1, g2_loc_3847_1549.2, part]
  ring

private theorem gate2_exact_endpoint_2_true (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 2 (6000 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 82 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 2 true t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    g2_loc_4192_1550.1, g2_loc_4192_1550.2, g2_loc_4192_1549.1, g2_loc_4192_1549.2,
    g2_loc_3596_1550.1, g2_loc_3596_1550.2, g2_loc_3595_1549.1, g2_loc_3595_1549.2,
    g2_loc_3060_1550.1, g2_loc_3060_1550.2, g2_loc_3058_1549.1, g2_loc_3058_1549.2,
    g2_loc_3000_1550.1, g2_loc_3000_1550.2, g2_loc_2998_1549.1, g2_loc_2998_1549.2,
    g2_loc_3850_1550.1, g2_loc_3850_1550.2, g2_loc_3847_1549.1, g2_loc_3847_1549.2, part]
  ring

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (6000 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) ((if upper then 41 else 0) * q) n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ := by
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper
  · exact gate2_exact_endpoint_1_false t n₀ n₁ n₃ nᵣ nₑ part
  · exact gate2_exact_endpoint_1_true t n₀ n₁ n₃ nᵣ nₑ part
  · exact gate2_exact_endpoint_2_false t n₀ n₁ n₃ nᵣ nₑ part
  · exact gate2_exact_endpoint_2_true t n₀ n₁ n₃ nᵣ nₑ part

theorem gate2_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (hi : H ≤ 41 * q)
    (p0 : 0 < gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
    (p1 : 0 < gate2ExactMargin q W WF (41 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (41 * (q : ℤ)) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((41 * (q : ℤ)) - H) * gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
      (H : ℤ) * gate2ExactMargin q W WF (41 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
    push_cast; ring
  by_contra! hle
  have hL : 41 * (q : ℤ) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ) := Int.natCast_nonneg H
  have h2 : 0 ≤ 41 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) ∨ 0 < 41 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega

def Gate2Pass (q : ℕ) (t n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ∧
  0 < gate2EncodedMargin q true t n₀ n₁ n₃ nₑ

theorem gate2_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ nₑ : ℕ) (_h3 : n₃ ≤ t) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ) :
    1000 * t + 1351 * (n₀ + n₁) ≤ 299746756 + 1054 * n₃ := by
  have result : 1000 * t + 1351 * (n₀ + n₁) ≤ 299746756 + 1054 * n₃ := by
    unfold Gate2Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
    · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  exact result

theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 8719 ≤ W) (r : q * 8719 ≤ T + 1) :
    (linearDimension 1048575 W 750 q T 8719 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 6263110 - q * 28459963490) -
        (((T : ℤ) + 1) * 29842403904651875 - q * 173874038377431607625) := by
  have ss := dimension_eq_moments 1048575 W 750 q T 8719 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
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

theorem gate2_rooms_aux (wf nr n₃ : ℕ) (_hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5604300)
    (hnr : 2097152 - 262000 - 146933 ≤ nr) :
    let W := 6000 * 1479782 + 160 * nr + 8 * 245046 + 2016 * n₃ - 8 * (wf - 5242874) - 1
    1048575 * 8719 ≤ W ∧ 1048575 * 8714 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5604300)
    (hn₃ : n₃ ≤ 48977)
    (hwt : Wq + 160 * nr ≤
      (6000 * 1479782 + 160 * nr + 8 * 245046 + 2016 * n₃ - 8 * (wf - 5242874) - 1) +
        750 * (wf - 1048574)) :
    Wq ≤ 13000000000 := by
  omega

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Regular37
