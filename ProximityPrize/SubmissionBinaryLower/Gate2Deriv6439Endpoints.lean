import ProximityPrize.SubmissionBinaryLower.Gate2Deriv6439Data
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407

namespace ProximityPrize.SubmissionBinaryLower.B6439Gate2Deriv

open B6401ContactKerD B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

attribute [local irreducible] rankKerD localMoment

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 450 : ℤ) * (T + 1) - q * localMoment m 450 -
    ((rankKerD (m - k) 449 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 449)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 3616 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 3608 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 3600 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 3680 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 5000 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 4592059 - q * 24429960522) -
    (((T : ℤ) + 1) * 25616644829908725 - q * 178014254779525795125)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 4579843 - q * 24352391458) -
    (((T : ℤ) - H + 1) * 25535307853609768 - q * 177363496807786106308)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 3680 450 80 10417 : ℤ) * ((T : ℤ) + 450 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      (-1085239818409417525891) + 3361562522643169 * t + 9242328843993542 * n₀ + 4609801319794778 * n₁ - 1827583967656476 * n₃ + 6077200640 * nₑ
    else
      (-1085230618590553858750) + 3361560832681102 * t + 9242325546393472 * n₀ + 4609800344063002 * n₁ - 1827488531238402 * n₃ + 7417366000 * nₑ
  else
    if upper = false then
      (-2170479635371966038948) + 6723125040804223 * t + 18484657675663926 * n₀ + 9219602633443132 * n₁ - 3655167932876198 * n₃ + 12154401280 * nₑ
    else
      (-2170461235734238704666) + 6723121660880089 * t + 18484651080463786 * n₀ + 9219600681979580 * n₁ - 3654977060040050 * n₃ + 14834732000 * nₑ

private theorem gate2_exact_endpoint_1_false (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 1 (7200 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2800 * (n₃ : ℤ))
      (t + 5242874) 0 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 1 false t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

private theorem gate2_exact_endpoint_1_true (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 1 (7200 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2800 * (n₃ : ℤ))
      (t + 5242874) 41 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 1 true t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

private theorem gate2_exact_endpoint_2_false (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 2 (7200 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2800 * (n₃ : ℤ))
      (t + 5242874) 0 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 2 false t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

private theorem gate2_exact_endpoint_2_true (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 2 (7200 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2800 * (n₃ : ℤ))
      (t + 5242874) 82 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 2 true t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (7200 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2800 * (n₃ : ℤ))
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
    1000 * t + 1371 * (n₀ + n₁) ≤ 322837910 + 544 * n₃ := by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  · have h1 := hfail h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega

theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 10417 ≤ W) (r : q * 10417 ≤ T + 1) :
    (linearDimension 1048575 W 450 q T 10417 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 4592059 - q * 24429960522) -
        (((T : ℤ) + 1) * 25616644829908725 - q * 178014254779525795125) := by
  have ss := dimension_eq_moments 1048575 W 450 q T 10417 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 10412 ≤ W - WF) (r : q * 10412 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 449 q (T - H) 10412 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 4579843 - q * 24352391458) -
        (((T : ℤ) - H + 1) * 25535307853609768 - q * 177363496807786106308) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 449 q (T - H) 10412 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g2_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

theorem gate2_rooms_aux (wf nr n₃ : ℕ) (_hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5604300)
    (hnr : 2097152 - 262000 - 146933 ≤ nr) :
    let W := 7200 * 1479782 + 160 * nr + 8 * 245046 + 2800 * n₃ - 8 * (wf - 5242874) - 1
    1048575 * 10417 ≤ W ∧ 1048575 * 10412 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5604300)
    (hn₃ : n₃ ≤ 48977)
    (hwt : Wq + 160 * nr ≤
      (7200 * 1479782 + 160 * nr + 8 * 245046 + 2800 * n₃ - 8 * (wf - 5242874) - 1) +
        450 * (wf - 1048574)) :
    Wq ≤ 13000000000 := by
  omega

end ProximityPrize.SubmissionBinaryLower.B6439Gate2Deriv
