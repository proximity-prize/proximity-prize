import ProximityPrize.SubmissionBinaryLower.Gate2Fourth6439Data
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407

namespace ProximityPrize.SubmissionBinaryLower.B6439Gate2Fourth

open B6401ContactKerD B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

attribute [local irreducible] rankKerD localMoment

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 950 : ℤ) * (T + 1) - q * localMoment m 950 -
    ((rankKerD (m - k) 949 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 949)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 2816 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 2808 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 2800 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 2880 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 3808 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 7304830 - q * 31498256270) -
    (((T : ℤ) + 1) * 33028280671907075 - q * 180405587988901953275)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 7292872 - q * 31426692494) -
    (((T : ℤ) - H + 1) * 32953240694585747 - q * 179884784553675946244)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 2880 950 80 8159 : ℤ) * ((T : ℤ) + 950 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      (-1598402249736010280559) + 5397875153014922 * t + 14484364930545062 * n₀ + 7218069104756498 * n₁ - 6383705420799508 * n₃ + 5418482560 * nₑ
    else
      (-1598375303186678355522) + 5397872461945154 * t + 14484363658326952 * n₀ + 7218071440777582 * n₁ - 6383577247331358 * n₃ + 11350129680 * nₑ
  else
    if upper = false then
      (-3196804497340899835286) + 10795750298832636 * t + 28968729841777566 * n₀ + 14436138199888872 * n₁ - 12767410833087394 * n₃ + 10836965120 * nₑ
    else
      (-3196750604242235985212) + 10795744916693100 * t + 28968727297341346 * n₀ + 14436142871931040 * n₁ - 12767154486151094 * n₃ + 22700259360 * nₑ

private theorem gate2_exact_endpoint_1_false (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 1 (5600 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 0 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 1 false t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

private theorem gate2_exact_endpoint_1_true (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 1 (5600 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 41 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 1 true t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

private theorem gate2_exact_endpoint_2_false (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 2 (5600 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 0 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 2 false t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

private theorem gate2_exact_endpoint_2_true (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ) :
    gate2ExactMargin 2 (5600 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
      (t + 5242874) 82 n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin 2 true t n₀ n₁ n₃ nₑ := by
  norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows,
    loc_0_s.1, loc_0_s.2, loc_0_c.1, loc_0_c.2, loc_1_s.1, loc_1_s.2, loc_1_c.1, loc_1_c.2, loc_r_s.1, loc_r_s.2, loc_r_c.1, loc_r_c.2, loc_e_s.1, loc_e_s.2, loc_e_c.1, loc_e_c.2, loc_3_s.1, loc_3_s.2, loc_3_c.1, loc_3_c.2, part]
  ring

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (5600 * 1479782 - 1 + 160 * (nᵣ : ℤ) + 8 * (245046 - t) + 2016 * (n₃ : ℤ))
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
    1000 * t + 1337 * (n₀ + n₁) ≤ 296116936 + 1183 * n₃ := by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
  · have h1 := hfail h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega

theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 8159 ≤ W) (r : q * 8159 ≤ T + 1) :
    (linearDimension 1048575 W 950 q T 8159 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 7304830 - q * 31498256270) -
        (((T : ℤ) + 1) * 33028280671907075 - q * 180405587988901953275) := by
  have ss := dimension_eq_moments 1048575 W 950 q T 8159 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8154 ≤ W - WF) (r : q * 8154 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 949 q (T - H) 8154 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 7292872 - q * 31426692494) -
        (((T : ℤ) - H + 1) * 32953240694585747 - q * 179884784553675946244) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 949 q (T - H) 8154 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g2_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

theorem gate2_rooms_aux (wf nr n₃ : ℕ) (_hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5604300)
    (hnr : 2097152 - 262000 - 146933 ≤ nr) :
    let W := 5600 * 1479782 + 160 * nr + 8 * 245046 + 2016 * n₃ - 8 * (wf - 5242874) - 1
    1048575 * 8159 ≤ W ∧ 1048575 * 8154 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5604300)
    (hn₃ : n₃ ≤ 48977)
    (hwt : Wq + 160 * nr ≤
      (5600 * 1479782 + 160 * nr + 8 * 245046 + 2016 * n₃ - 8 * (wf - 5242874) - 1) +
        950 * (wf - 1048574)) :
    Wq ≤ 13000000000 := by
  omega

end ProximityPrize.SubmissionBinaryLower.B6439Gate2Fourth
