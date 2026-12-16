import ProximityPrize.SubmissionBinaryLower.StrongFourthGatesData6430
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407

/-!
# 64.39 quartic gate 2 (`StrongFourthGates`) endpoint and arithmetic lemmas
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Gates6439

open B6401ContactKerD B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

attribute [local irreducible] rankKerD localMoment

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1892 : ℤ) * (T + 1) - q * localMoment m 1892 -
    ((rankKerD (m - k) 1891 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1891)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 5280 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 4640 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 4000 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 4074 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 4664 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 19905788 - q * 123220551014) -
    (((T : ℤ) + 1) * 129205971018446080 - q * 995355023390850093125)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 19886758 - q * 123048240632) -
    (((T : ℤ) - H + 1) * 129025290686686516 - q * 993528219434980502579)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 4074 1892 74 11463 : ℤ) * ((T : ℤ) + 1892 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -2213224866175202616700 + 5780655738111406 * t + 25836668110511878 * n₀ +
        9898256880787422 * n₁ - 830290362340328 * n₃ + 11638733024 * nₑ
    else
      -2212948884745165228982 + 5780133094224408 * t + 25835032847442614 * n₀ +
        9897513846840386 * n₁ - 828935455363662 * n₃ + 33376156730 * nₑ
  else
    if upper = false then
      -4426449729399729930146 + 11561311468515254 * t + 51673336186574706 * n₀ +
        19796513748377142 * n₁ - 1660580723573784 * n₃ + 23277466048 * nₑ
    else
      -4425897766539655154710 + 11560266180741258 * t + 51670065660436178 * n₀ +
        19795027680483070 * n₁ - 1657870909620452 * n₃ + 66752313460 * nₑ

private theorem gate2_exact_endpoint_1_false (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 1 (8000 * 1479782 - 1 + 148 * (nᵣ : ℤ) + 640 * (245046 - t) + 2608 * (n₃ : ℤ))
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
    gate2ExactMargin 1 (8000 * 1479782 - 1 + 148 * (nᵣ : ℤ) + 640 * (245046 - t) + 2608 * (n₃ : ℤ))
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
    gate2ExactMargin 2 (8000 * 1479782 - 1 + 148 * (nᵣ : ℤ) + 640 * (245046 - t) + 2608 * (n₃ : ℤ))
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
    gate2ExactMargin 2 (8000 * 1479782 - 1 + 148 * (nᵣ : ℤ) + 640 * (245046 - t) + 2608 * (n₃ : ℤ))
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
    gate2ExactMargin q (8000 * 1479782 - 1 + 148 * (nᵣ : ℤ) + 640 * (245046 - t) + 2608 * (n₃ : ℤ))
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
    (t n₀ n₁ n₃ nₑ : ℕ) (h3 : n₃ ≤ t) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ) :
    t + 2 * (n₀ + n₁) ≤ 447195 := by
  have result : t + 2 * (n₀ + n₁) ≤ 447195 := by
    unfold Gate2Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
    · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  exact result

theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 11463 ≤ W) (r : q * 11463 ≤ T + 1) :
    (linearDimension 1048575 W 1892 q T 11463 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 19905788 - q * 123220551014) -
        (((T : ℤ) + 1) * 129205971018446080 - q * 995355023390850093125) := by
  have ss := dimension_eq_moments 1048575 W 1892 q T 11463 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 11458 ≤ W - WF) (r : q * 11458 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1891 q (T - H) 11458 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 19886758 - q * 123048240632) -
        (((T : ℤ) - H + 1) * 129025290686686516 - q * 993528219434980502579) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1891 q (T - H) 11458 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g2_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

theorem gate2_rooms_aux (wf nr n₃ : ℕ) (_hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5600000)
    (hnr : 2097152 - 230000 - 146933 ≤ nr) :
    let W := 8000 * 1479782 + 148 * nr + 640 * 245046 + 2608 * n₃ - 640 * (wf - 5242874) - 1
    1048575 * 11463 ≤ W ∧ 1048575 * 11458 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5600000)
    (hn₃ : n₃ ≤ 48977)
    (hwt : Wq + 148 * nr ≤
      (8000 * 1479782 + 148 * nr + 640 * 245046 + 2608 * n₃ - 640 * (wf - 5242874) - 1) +
        1892 * (wf - 1048574)) :
    Wq ≤ 21100000000 := by
  omega

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Gates6439
