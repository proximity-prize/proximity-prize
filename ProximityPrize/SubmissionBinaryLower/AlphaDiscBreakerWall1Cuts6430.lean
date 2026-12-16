import ProximityPrize.SubmissionBinaryLower.AlphaWallHeight6436
import ProximityPrize.SubmissionBinaryLower.AlphaWallGlobal6434
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalSmallRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-! ## Section 1: Self-contained Branch III companion row (`Wall1RowLossEven72_6430`) -/

/-- Branch III companion row (from `rationalDerivative root = 0`, i.e., `b % 2 = 0` everywhere):
`40 L - 40 degR + 28 zDen ≤ 12 degK + 50 degU - 15 degY + 72 nLow - 120 nThree`. -/
def Wall1RowLossEven72_6430 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  40 * 524288 - 40 * degR + 28 * zDen ≤
    12 * degK + 50 * degU - 15 * degY + 72 * nLow - 120 * nThree

/-- Local inequality for `Wall1RowLossEven72_6430` (×2 exact integers):
`60*v - 36*δ ≤ 12*K + 25*r - 20*w - 9*e + 6*c`. -/
theorem local_wall1_lossEven72_6430 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b c : ℤ) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    b % 2 = 0 →
    60 * v - 36 * δ ≤ 12 * K + 25 * r - 20 * w - 9 * e + 6 * c := by
  intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
  obtain ⟨hH16, hH16d, hH3, _⟩ := H_properties j hj
  obtain ⟨hc0, hG_cases, hG_2H⟩ := charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr_eq, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, hGpos_δ1⟩ := wall1_basic pr
  have he01 : e = 0 ∨ e = 1 := pr.second_source_simple
  have he_ge0 : 0 ≤ e := by rcases he01 with h' | h' <;> linarith only [h']
  have he_le1 : e ≤ 1 := by rcases he01 with h' | h' <;> linarith only [h']
  have ha0 : 0 ≤ n.leading := pr.leading_nonneg
  have hδ_ge0 : 0 ≤ δ := by rcases hδ01 with h' | h' <;> linarith only [h']
  have hδ_le1 : δ ≤ 1 := by rcases hδ01 with h' | h' <;> linarith only [h']
  have hr_lo : -δ ≤ r := by
    have ho := pr.source_lower; have hC := pr.cross_polynomial_nonneg
    linarith only [hr_eq, ho, hC]
  rcases hG_cases with hG0 | hG_pos_cases
  · -- CASE A: G = 0
    obtain ⟨ho0, hr0, hδ1_e0, hw_le, _, hv1_A⟩ := wall1_caseA_bounds pr hG0
    rcases hv01 with hv0 | hv1'
    · rcases hδ01 with hδ0 | hδ1
      · rcases he01 with he0 | he1'
        · linarith only [hc0, hshift, hw_le, hr0, hv0, hδ0, he0]
        · have hr1 := he1 hδ0 he1'
          have hθ1 : 1 ≤ n.wronskianOrder := by
            have := pr.wronskian; have := pr.first_numerator_nonneg
            have := pr.second_factor; omega
          by_cases h2w : 2 * w > r
          · have hsg := hshift_gt (by linarith only [h2w, hδ0])
            linarith only [hc0, hsg, hw_le, hr1, hθ1, hv0, hδ0, he1']
          · linarith only [hc0, hshift, h2w, hr1, hv0, hδ0, he1']
      · have he0 := hδ1_e0 hδ1
        linarith only [hc0, hshift, hw_le, hr0, hv0, hδ1, he0]
    · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
      obtain ⟨hr2, hwle0, _⟩ := hv1_A hv1'
      linarith only [hc0, h2Kw, hr2, hwle0, hv1', hδ0, he_le1]
  · -- G > 0
    have hGpos : 0 < G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
    have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h' | h' <;> omega
    by_cases hwr : w ≤ r
    · -- CASE B: G > 0, w ≤ r
      rcases hv01 with hv0 | hv1'
      · rcases hδ01 with hδ0 | hδ1
        · rcases he01 with he0 | he1'
          · linarith only [hc0, hshift, hwr, hr_lo, hv0, hδ0, he0]
          · have hr1 := he1 hδ0 he1'
            have hθ1 : 1 ≤ n.wronskianOrder := by
              have := pr.wronskian; have := pr.first_numerator_nonneg
              have := pr.source_lower; have := pr.second_factor; omega
            by_cases h2w : 2 * w > r
            · have hsg := hshift_gt (by linarith only [h2w, hδ0])
              linarith only [hc0, hsg, hwr, hr1, hθ1, hv0, hδ0, he1']
            · linarith only [hc0, hshift, h2w, hr1, hv0, hδ0, he1']
        · linarith only [hc0, hshift, hwr, hr_lo, hv0, hδ1, he_le1]
      · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
        have hr2 : 2 ≤ r := by
          by_cases hC : n.crossPolynomial < G
          · exact (wall1_caseB_lt pr hGpos hC).2.2.2.2 hv1'
          · push Not at hC
            have hr2G := (wall1_caseB_ge pr hGpos hC).2.1
            rcases hG_pos_cases with h' | h' <;> linarith only [hr2G, h', hH16, hδ0]
        have hb_ev_split : 2 ≤ b ∨ b ≤ 0 := by omega
        rcases hb_ev_split with hb2 | hb0
        · have hHb2 : 2 * H ≤ H * b := by nlinarith only [hb2, hH16]
          have hKrw8 : 8 ≤ K - r + w := by linarith only [hHb2, hb_eq, hz0, hH16]
          linarith only [hc0, hKrw8, hwr, hr2, hv1', hδ0, he_le1]
        · have hHb0 : H * b ≤ 0 := by nlinarith only [hb0, hH16]
          have hKrw0 : K - r + w ≤ 0 := by linarith only [hHb0, hb_eq, hz0]
          linarith only [hc0, hKrw0, h2Kw, hr2, hv1', hδ0, he_le1]
    · -- CASE C: G > 0, r < w
      push Not at hwr
      have hG16 : 16 ≤ G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
      obtain ⟨hC, huC, hθr, hr0, hmain_or_corner⟩ := wall1_caseC_dichotomy pr (by omega) hwr
      rcases hmain_or_corner with ⟨hw_eq, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩ |
          ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, _, _⟩
      · rcases hG_pos_cases with hGH | hG2H
        · have hb_split : b ≤ 4 ∨ 6 ≤ b := by omega
          rcases hb_split with hb4 | hb6
          · have h4K_b : 4 * K = H * b + 8 * r - 8 * H - 4 * n.leading := by
              linarith only [hb_eq, hz0, hw_eq, hGH]
            have hHb4 : H * b ≤ 4 * H := by nlinarith only [hb4, hH16]
            have h10r8 : 8 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              linarith only [h4K_b, h2K, hw_eq, hGH, hHb4]
            rcases hv01 with hv0 | hv1'
            · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r8, ha0, hv0, hδ_ge0, hδ_le1, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h2Kw, h10r8, ha1, hv1', hδ0, he_le1]
          · have h4K6 : 6 * H + 4 * r - 4 * w ≤ 4 * K := by
              have hHb6 : 6 * H ≤ H * b := by nlinarith only [hb6, hH16]
              linarith only [hHb6, hb_eq, hz0]
            let t := 3 * r - 2 * H
            have ht_lo : n.leading - δ + 4 * v ≤ t := by
              dsimp only [t]; linarith only [hw_2r, hw_eq, hGH]
            have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
              dsimp only [t]; linarith only [h5w, hw_eq, hGH]
            have ht_ne0 : t % 3 ≠ 0 := sub_mul_three_mod_three_ne_zero r H hH3
            have hLE_t : 23 * t - 32 * n.leading - 9 * e ≤ 12 * K + 25 * r - 20 * w - 9 * e := by
              dsimp only [t]; linarith only [h4K6, hw_eq, hGH]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ht4 : 4 ≤ t
                · linarith only [hc0, hLE_t, h5a, ht4, hv0, hδ0, he_ge0, he_le1]
                · have ht12 : t = 1 ∨ t = 2 := by omega
                  rcases ht12 with ht1 | ht2
                  · rcases he01 with he0 | he1'
                    · have hrev : r % 2 = 0 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : (3 * r - 2 * H) % 2 = 0 := by omega
                      have : t % 2 = 0 := this
                      omega
                    · have ha_z : n.leading = 0 := by omega
                      linarith only [hc0, hLE_t, ht1, ha_z, hv0, hδ0, he1']
                  · have ha_le1 : n.leading ≤ 1 := by omega
                    linarith only [hc0, hLE_t, ht2, ha_le1, hv0, hδ0, he_le1]
              · have he1' := hGpos_δ1 hGpos hδ1
                by_cases ht2 : 2 ≤ t
                · linarith only [hc0, hLE_t, h5a, ht2, hv0, hδ1, he1']
                · have ht_m1_1 : t = -1 ∨ t = 1 := by omega
                  rcases ht_m1_1 with htm1 | ht1
                  · have ha_z : n.leading = 0 := by omega
                    linarith only [hc0, hLE_t, htm1, ha_z, hv0, hδ1, he1']
                  · have ha_le1 : n.leading ≤ 1 := by omega
                    linarith only [hc0, hLE_t, ht1, ha_le1, hv0, hδ1, he1']
            · have ⟨hδ0, ha1, _, _, _⟩ := hv1 hv1'
              linarith only [hc0, hLE_t, ht_lo, ha1, hv1', hδ0, he_le1]
        · have ⟨hc23, _⟩ := hG_2H hG2H
          rcases hv01 with hv0 | hv1'
          · linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2K, hw_2r, h5w, hv0, hδ_ge0, he_ge0, he_le1]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2Kw, hw_2r, h5w, hv1', hδ0, he_ge0, he_le1]
      · -- Corner Case C: δ = 1, v = 0, w = r + 1, K = -1, r ≤ 1, G > 0 => e = 1, r = 1
        have he1' := hGpos_δ1 hGpos hδ1
        have hr1 : r = 1 := by dsimp only [r] at hr0 hr_le1 ⊢; omega
        linarith only [hc0, hδ1, hv0, hw_r1, hK_m1, hr1, he1']

/-- Branch III companion row (from `rationalDerivative root = 0`, i.e., `b % 2 = 0` everywhere):
`40 L - 40 degR + 28 zDen ≤ 12 degK + 50 degU - 9 degY + 66 nLow - 120 nThree`. -/
def Wall1RowLossEven66_6430 (degR zDen degK degU degY nLow nThree : ℚ) : Prop :=
  40 * 524288 - 40 * degR + 28 * zDen ≤
    12 * degK + 50 * degU - 9 * degY + 66 * nLow - 120 * nThree

/-- Local inequality for `Wall1RowLossEven66_6430` (×2 exact integers):
`60*v - 33*δ ≤ 12*K + 25*r - 20*w - 6*e + 6*c`. -/
theorem local_wall1_lossEven66_6430 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b c : ℤ) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    b % 2 = 0 →
    60 * v - 33 * δ ≤ 12 * K + 25 * r - 20 * w - 6 * e + 6 * c := by
  intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
  obtain ⟨hH16, hH16d, hH3, _⟩ := H_properties j hj
  obtain ⟨hc0, hG_cases, hG_2H⟩ := charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr_eq, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, hGpos_δ1⟩ := wall1_basic pr
  have he01 : e = 0 ∨ e = 1 := pr.second_source_simple
  have he_ge0 : 0 ≤ e := by rcases he01 with h' | h' <;> linarith only [h']
  have he_le1 : e ≤ 1 := by rcases he01 with h' | h' <;> linarith only [h']
  have ha0 : 0 ≤ n.leading := pr.leading_nonneg
  have hδ_ge0 : 0 ≤ δ := by rcases hδ01 with h' | h' <;> linarith only [h']
  have hδ_le1 : δ ≤ 1 := by rcases hδ01 with h' | h' <;> linarith only [h']
  have hr_lo : -δ ≤ r := by
    have ho := pr.source_lower; have hC := pr.cross_polynomial_nonneg
    linarith only [hr_eq, ho, hC]
  rcases hG_cases with hG0 | hG_pos_cases
  · -- CASE A: G = 0
    obtain ⟨ho0, hr0, hδ1_e0, hw_le, _, hv1_A⟩ := wall1_caseA_bounds pr hG0
    rcases hv01 with hv0 | hv1'
    · rcases hδ01 with hδ0 | hδ1
      · rcases he01 with he0 | he1'
        · linarith only [hc0, hshift, hw_le, hr0, hv0, hδ0, he0]
        · have hr1 := he1 hδ0 he1'
          have hθ1 : 1 ≤ n.wronskianOrder := by
            have := pr.wronskian; have := pr.first_numerator_nonneg
            have := pr.second_factor; omega
          by_cases h2w : 2 * w > r
          · have hsg := hshift_gt (by linarith only [h2w, hδ0])
            linarith only [hc0, hsg, hw_le, hr1, hθ1, hv0, hδ0, he1']
          · linarith only [hc0, hshift, h2w, hr1, hv0, hδ0, he1']
      · have he0 := hδ1_e0 hδ1
        linarith only [hc0, hshift, hw_le, hr0, hv0, hδ1, he0]
    · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
      obtain ⟨hr2, hwle0, _⟩ := hv1_A hv1'
      linarith only [hc0, h2Kw, hr2, hwle0, hv1', hδ0, he_le1]
  · -- G > 0
    have hGpos : 0 < G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
    have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h' | h' <;> omega
    by_cases hwr : w ≤ r
    · -- CASE B: G > 0, w ≤ r
      rcases hv01 with hv0 | hv1'
      · rcases hδ01 with hδ0 | hδ1
        · rcases he01 with he0 | he1'
          · linarith only [hc0, hshift, hwr, hr_lo, hv0, hδ0, he0]
          · have hr1 := he1 hδ0 he1'
            have hθ1 : 1 ≤ n.wronskianOrder := by
              have := pr.wronskian; have := pr.first_numerator_nonneg
              have := pr.source_lower; have := pr.second_factor; omega
            by_cases h2w : 2 * w > r
            · have hsg := hshift_gt (by linarith only [h2w, hδ0])
              linarith only [hc0, hsg, hwr, hr1, hθ1, hv0, hδ0, he1']
            · linarith only [hc0, hshift, h2w, hr1, hv0, hδ0, he1']
        · linarith only [hc0, hshift, hwr, hr_lo, hv0, hδ1, he_le1]
      · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
        have hr2 : 2 ≤ r := by
          by_cases hC : n.crossPolynomial < G
          · exact (wall1_caseB_lt pr hGpos hC).2.2.2.2 hv1'
          · push Not at hC
            have hr2G := (wall1_caseB_ge pr hGpos hC).2.1
            rcases hG_pos_cases with h' | h' <;> linarith only [hr2G, h', hH16, hδ0]
        have hb_ev_split : 2 ≤ b ∨ b ≤ 0 := by omega
        rcases hb_ev_split with hb2 | hb0
        · have hHb2 : 2 * H ≤ H * b := by nlinarith only [hb2, hH16]
          have hKrw8 : 8 ≤ K - r + w := by linarith only [hHb2, hb_eq, hz0, hH16]
          linarith only [hc0, hKrw8, hwr, hr2, hv1', hδ0, he_le1]
        · have hHb0 : H * b ≤ 0 := by nlinarith only [hb0, hH16]
          have hKrw0 : K - r + w ≤ 0 := by linarith only [hHb0, hb_eq, hz0]
          linarith only [hc0, hKrw0, h2Kw, hr2, hv1', hδ0, he_le1]
    · -- CASE C: G > 0, r < w
      push Not at hwr
      have hG16 : 16 ≤ G := by rcases hG_pos_cases with h' | h' <;> linarith only [h', hH16]
      obtain ⟨hC, huC, hθr, hr0, hmain_or_corner⟩ := wall1_caseC_dichotomy pr (by omega) hwr
      rcases hmain_or_corner with ⟨hw_eq, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩ |
          ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, _, _⟩
      · rcases hG_pos_cases with hGH | hG2H
        · have hb_split : b ≤ 4 ∨ 6 ≤ b := by omega
          rcases hb_split with hb4 | hb6
          · have h4K_b : 4 * K = H * b + 8 * r - 8 * H - 4 * n.leading := by
              linarith only [hb_eq, hz0, hw_eq, hGH]
            have hHb4 : H * b ≤ 4 * H := by nlinarith only [hb4, hH16]
            have h10r8 : 8 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              linarith only [h4K_b, h2K, hw_eq, hGH, hHb4]
            rcases hv01 with hv0 | hv1'
            · linarith only [hGH, hH16, hc0, hw_eq, h2K, h10r8, ha0, hv0, hδ_ge0, hδ_le1, he_le1]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              linarith only [hGH, hH16, hc0, hw_eq, h2Kw, h10r8, ha1, hv1', hδ0, he_le1]
          · have h4K6 : 6 * H + 4 * r - 4 * w ≤ 4 * K := by
              have hHb6 : 6 * H ≤ H * b := by nlinarith only [hb6, hH16]
              linarith only [hHb6, hb_eq, hz0]
            let t := 3 * r - 2 * H
            have ht_lo : n.leading - δ + 4 * v ≤ t := by
              dsimp only [t]; linarith only [hw_2r, hw_eq, hGH]
            have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
              dsimp only [t]; linarith only [h5w, hw_eq, hGH]
            have ht_ne0 : t % 3 ≠ 0 := sub_mul_three_mod_three_ne_zero r H hH3
            have hLE_t : 23 * t - 32 * n.leading - 6 * e ≤ 12 * K + 25 * r - 20 * w - 6 * e := by
              dsimp only [t]; linarith only [h4K6, hw_eq, hGH]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ht4 : 4 ≤ t
                · linarith only [hc0, hLE_t, h5a, ht4, hv0, hδ0, he_ge0, he_le1]
                · have ht12 : t = 1 ∨ t = 2 := by omega
                  rcases ht12 with ht1 | ht2
                  · rcases he01 with he0 | he1'
                    · have hrev : r % 2 = 0 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : (3 * r - 2 * H) % 2 = 0 := by omega
                      have : t % 2 = 0 := this
                      omega
                    · have ha_z : n.leading = 0 := by omega
                      linarith only [hc0, hLE_t, ht1, ha_z, hv0, hδ0, he1']
                  · have ha_le1 : n.leading ≤ 1 := by omega
                    linarith only [hc0, hLE_t, ht2, ha_le1, hv0, hδ0, he_le1]
              · have he1' := hGpos_δ1 hGpos hδ1
                by_cases ht2 : 2 ≤ t
                · linarith only [hc0, hLE_t, h5a, ht2, hv0, hδ1, he1']
                · have ht_m1_1 : t = -1 ∨ t = 1 := by omega
                  rcases ht_m1_1 with htm1 | ht1
                  · have ha_z : n.leading = 0 := by omega
                    linarith only [hc0, hLE_t, htm1, ha_z, hv0, hδ1, he1']
                  · have ha_le1 : n.leading ≤ 1 := by omega
                    linarith only [hc0, hLE_t, ht1, ha_le1, hv0, hδ1, he1']
            · have ⟨hδ0, ha1, _, _, _⟩ := hv1 hv1'
              linarith only [hc0, hLE_t, ht_lo, ha1, hv1', hδ0, he_le1]
        · have ⟨hc23, _⟩ := hG_2H hG2H
          rcases hv01 with hv0 | hv1'
          · linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2K, hw_2r, h5w, hv0, hδ_ge0, he_ge0, he_le1]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            linarith only [hG2H, hH16, hc23, hw_eq, ha0, h2Kw, hw_2r, h5w, hv1', hδ0, he_ge0, he_le1]
      · -- Corner Case C: δ = 1, v = 0, w = r + 1, K = -1, r ≤ 1, G > 0 => e = 1, r = 1
        have he1' := hGpos_δ1 hGpos hδ1
        have hr1 : r = 1 := by dsimp only [r] at hr0 hr_le1 ⊢; omega
        linarith only [hc0, hδ1, hv0, hw_r1, hK_m1, hr1, he1']

section GlobalBridgeCuts

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

private lemma nzK_c (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- Global Branch III companion theorem (`rationalDerivative root = 0`). -/
theorem native_terminal_wall1_lossEven72_global_6430
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (hdr0 : rationalDerivative root = 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree := by
  let H : ℤ := ((2 ^ j : ℕ) : ℤ)
  have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
  have Dn := lift _ data.den_ne
  have Vn := lift _ data.terminalV_ne
  have Sn := lift _ data.S_ne
  have Yn := lift _ (A.terminalY_ne B)
  have zn : (ext (planeMap e)) ^ (2 ^ (j - 2)) ≠ 0 := pow_ne_zero _ (lift _ (nzK_c _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : wall1NormalizedV A B j e C₄ ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
  have rn : root ≠ 0 := fun hz => ratioN (by rw [ratioPow, hz, zero_pow (by positivity)])
  have hb_even_all : ∀ x : L, ord x root % 2 = 0 :=
    (ratModel_root_relations root rn).2.2.2.2.2.1 hdr0
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let kV := ext A.terminalK
  let dV := ext (A.terminalD B)
  let yV := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    (terminalSupport yV ∪ alphaThreeSites D)
  have hsub_g : terminalSupport gV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_r : terminalSupport rV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_k : terminalSupport kV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_d : terminalSupport dV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_y : terminalSupport yV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_th : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hpoint : ∀ x ∈ sites,
      60 * alphaThreeCredit D x - 36 * squarePolarAllowance D x ≤
        12 * ord x kV + 25 * (2 * ord x dV + ord x yV) -
        20 * (ord x gV - ord x rV) - 9 * ord x yV +
        6 * terminalDerivativeCharge j J x := by
    intro x _
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    obtain ⟨_, hδ_eq, hv_eq⟩ := atSite.site_values
    rw [hδ_eq, hv_eq]
    have hpowG := terminal_power_order j J Jn x
    have hpowE := terminal_power_order j e en x
    dsimp only at hpowG hpowE
    rw [← gPow] at hpowG
    rw [← dPow] at hpowE
    have hGdiv : H ∣ (data.pointNumbers x m).secondNumerator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
    have hzdiv : H ∣ (data.pointNumbers x m).secondDenominator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
    have hc_eq : terminalDerivativeCharge j J x =
        (data.pointNumbers x m).secondNumerator - H * ((data.pointNumbers x m).secondNumerator / H % 2) := by
      change terminalDerivativeCharge j J x =
        ord x (ext (planeMap (A.secondG B))) - H * (ord x (ext (planeMap (A.secondG B))) / H % 2)
      have hGdiv' : ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B))) := hGdiv
      dsimp only [H]
      rw [hpowG.2.2.1, mul_sub, Int.mul_ediv_cancel' hGdiv']
    have hb_eq := wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
    exact local_wall1_lossEven72_6430 pr j level (ord x root) (terminalDerivativeCharge j J x)
      hGdiv hzdiv hc_eq hb_eq (hb_even_all x)
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d,
    terminal_sum_degree yV sites hsub_y] at hsum
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hInt :
      40 * 524288 - 40 * spatialDegree R + 28 * (B.den.natDegree : ℤ) ≤
        12 * spatialDegree (nativeDeterminantValue p q r) +
        50 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) -
        15 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) +
        72 * ((D.n0 + D.n1 : ℕ) : ℤ) - 120 * (D.n3 : ℤ) := by
    rw [hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hc_cap, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  unfold Wall1RowLossEven72_6430
  push_cast
  linarith only [hQ]

/-- Global Branch III companion theorem (`rationalDerivative root = 0`). -/
theorem native_terminal_wall1_lossEven66_global_6430
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (hdr0 : rationalDerivative root = 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowLossEven66_6430 degR zDen degK degU degY nLow nThree := by
  let H : ℤ := ((2 ^ j : ℕ) : ℤ)
  have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
  have Dn := lift _ data.den_ne
  have Vn := lift _ data.terminalV_ne
  have Sn := lift _ data.S_ne
  have Yn := lift _ (A.terminalY_ne B)
  have zn : (ext (planeMap e)) ^ (2 ^ (j - 2)) ≠ 0 := pow_ne_zero _ (lift _ (nzK_c _ en))
  have cn : C₄ ≠ 0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [← cPow, z, zero_pow (by decide)])
  have ratioN : wall1NormalizedV A B j e C₄ ≠ 0 := div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
  have rn : root ≠ 0 := fun hz => ratioN (by rw [ratioPow, hz, zero_pow (by positivity)])
  have hb_even_all : ∀ x : L, ord x root % 2 = 0 :=
    (ratModel_root_relations root rn).2.2.2.2.2.1 hdr0
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let kV := ext A.terminalK
  let dV := ext (A.terminalD B)
  let yV := ext (A.terminalY B)
  let sites : Finset L :=
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    (terminalSupport yV ∪ alphaThreeSites D)
  have hsub_g : terminalSupport gV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_r : terminalSupport rV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_k : terminalSupport kV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_d : terminalSupport dV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_y : terminalSupport yV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_th : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hpoint : ∀ x ∈ sites,
      60 * alphaThreeCredit D x - 33 * squarePolarAllowance D x ≤
        12 * ord x kV + 25 * (2 * ord x dV + ord x yV) -
        20 * (ord x gV - ord x rV) - 6 * ord x yV +
        6 * terminalDerivativeCharge j J x := by
    intro x _
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    obtain ⟨_, hδ_eq, hv_eq⟩ := atSite.site_values
    rw [hδ_eq, hv_eq]
    have hpowG := terminal_power_order j J Jn x
    have hpowE := terminal_power_order j e en x
    dsimp only at hpowG hpowE
    rw [← gPow] at hpowG
    rw [← dPow] at hpowE
    have hGdiv : H ∣ (data.pointNumbers x m).secondNumerator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
    have hzdiv : H ∣ (data.pointNumbers x m).secondDenominator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
    have hc_eq : terminalDerivativeCharge j J x =
        (data.pointNumbers x m).secondNumerator - H * ((data.pointNumbers x m).secondNumerator / H % 2) := by
      change terminalDerivativeCharge j J x =
        ord x (ext (planeMap (A.secondG B))) - H * (ord x (ext (planeMap (A.secondG B))) / H % 2)
      have hGdiv' : ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B))) := hGdiv
      dsimp only [H]
      rw [hpowG.2.2.1, mul_sub, Int.mul_ediv_cancel' hGdiv']
    have hb_eq := wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
    exact local_wall1_lossEven66_6430 pr j level (ord x root) (terminalDerivativeCharge j J x)
      hGdiv hzdiv hc_eq hb_eq (hb_even_all x)
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    terminal_sum_degree gV sites hsub_g, terminal_sum_degree rV sites hsub_r,
    terminal_sum_degree kV sites hsub_k, terminal_sum_degree dV sites hsub_d,
    terminal_sum_degree yV sites hsub_y] at hsum
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hInt :
      40 * 524288 - 40 * spatialDegree R + 28 * (B.den.natDegree : ℤ) ≤
        12 * spatialDegree (nativeDeterminantValue p q r) +
        50 * (spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)) -
        9 * ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) +
        66 * ((D.n0 + D.n1 : ℕ) : ℤ) - 120 * (D.n3 : ℤ) := by
    rw [hth_sum, hdG, hdY, hdR] at hsum
    linarith only [hsum, hlow_sum, hc_cap, hdK, hdD]
  have hQ := Int.cast_le (R := ℚ).mpr hInt
  push_cast at hQ
  unfold Wall1RowLossEven66_6430
  push_cast
  linarith only [hQ]

/-- Complete unified `j ≥ 4` Wall 1 theorem (including Branch III companion `Wall1RowLossEven72_6430`). -/
theorem native_terminal_wall1_complete_global_6430
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    Wall1RowI6430 degR zDen degK degU degY nLow nThree ∨
    Wall1RowII6430 degR zDen degK degU degY nLow nThree ∨
    (Wall1RowIII6430 degR zDen degK degU degY nLow nThree ∧
      Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree) := by
  by_cases hdr : rationalDerivative root = 0
  · exact Or.inr (Or.inr ⟨
      native_terminal_wall1_III_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
      native_terminal_wall1_lossEven72_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr⟩)
  · by_cases hR : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom = 0
    · exact Or.inr (Or.inl (native_terminal_wall1_II_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR))
    · exact Or.inl (native_terminal_wall1_I_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR)

theorem native_terminal_wall1_complete_global_6436
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4))) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    (Wall1RowI6434 degR zDen degK degU degY nLow nThree ∧
      WallRows6436 degR zDen degK degU degY nLow ((D.n1 : ℤ) : ℚ) nThree) ∨
    Wall1RowII6434 degR zDen degK degU degY nLow nThree ∨
    (Wall1RowIII6430 degR zDen degK degU degY nLow nThree ∧
      Wall1RowLossEven66_6430 degR zDen degK degU degY nLow nThree ∧
      Wall1RowMass6435 degR zDen degK degU degY nLow nThree) := by
  by_cases hdr : rationalDerivative root = 0
  · exact Or.inr (Or.inr ⟨
      native_terminal_wall1_III_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
      native_terminal_wall1_lossEven66_global_6430 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
      native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow⟩)
  · by_cases hR : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom = 0
    · exact Or.inr (Or.inl (native_terminal_wall1_II_global_6434 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR))
    · exact Or.inl ⟨native_terminal_wall1_I_global_6434 data p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
        native_terminal_wall1_rows_global_6436 data p0 bn qn p2 q2 r2 Tn norm
          width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩

end GlobalBridgeCuts

def Wall1RowI_x34 (x : ℕ → ℚ) : Prop :=
  Wall1RowI6434 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

def Wall1RowMass_x35 (x : ℕ → ℚ) : Prop :=
  Wall1RowMass6435 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

/-- `Wall1RowII6434` expressed on `terminalCoordinates` `x : ℕ → ℚ`. -/
def Wall1RowII_x34 (x : ℕ → ℚ) : Prop :=
  Wall1RowII6434 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

/-! ## Section 2: `terminalCoordinates` LP Bridge & Exact LP-Dual Lower Bounds -/

/-- `Wall1RowI6430` expressed on `terminalCoordinates` `x : ℕ → ℚ`. -/
def Wall1RowI_x (x : ℕ → ℚ) : Prop :=
  Wall1RowI6430 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

/-- `Wall1RowII6430` expressed on `terminalCoordinates` `x : ℕ → ℚ`. -/
def Wall1RowII_x (x : ℕ → ℚ) : Prop :=
  Wall1RowII6430 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

/-- `Wall1RowIII6430` expressed on `terminalCoordinates` `x : ℕ → ℚ`. -/
def Wall1RowIII_x (x : ℕ → ℚ) : Prop :=
  Wall1RowIII6430 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

/-- `Wall1RowLossEven72_6430` expressed on `terminalCoordinates` `x : ℕ → ℚ`. -/
def Wall1RowLossEven72_x (x : ℕ → ℚ) : Prop :=
  Wall1RowLossEven72_6430 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

def Wall1RowLossEven66_x (x : ℕ → ℚ) : Prop :=
  Wall1RowLossEven66_6430 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19) (x 4 + x 5) (x 6)

/-- Reduced terminal LP base (only the clean rows from `BetaKernelTerminalSmallRows` + `LossE`). -/
structure Wall1LPBase (x : ℕ → ℚ) : Prop where
  p0 : terminalSmall.Predicate0 x
  p1 : terminalSmall.Predicate1 x
  p2 : terminalSmall.Predicate2 x
  p3 : terminalSmall.Predicate3 x
  p5 : terminalSmall.Predicate5 x
  p6 : terminalSmall.Predicate6 x
  p8 : terminalSmall.Predicate8 x
  p9 : terminalSmall.Predicate9 x
  p10 : terminalSmall.Predicate10 x
  p11 : terminalSmall.Predicate11 x
  p12 : terminalSmall.Predicate12 x
  p13 : terminalSmall.Predicate13 x
  p14 : terminalSmall.Predicate14 x
  p15 : terminalSmall.Predicate15 x
  p16 : terminalSmall.Predicate16 x
  p17 : terminalSmall.Predicate17 x
  p31 : terminalSmall.Predicate31 x
  lossE : terminalTransportLoss.Predicate26 x
  first : terminalSmall.FirstPlaneUpper x
  shifted : terminalSmall.ShiftedUpper x
  polar : terminalSmall.PolarUpper x

/-- **Branch I LP Lower Bound:** `5533673 ≤ WF + 1.35*(n₀ + n₁) - 1.106*n₃` (exact min `5533673.2076`). -/
theorem wall1_branchI_lower_bound_6430 (x : ℕ → ℚ) (h : Wall1LPBase x) (hI : Wall1RowI_x x) :
    (5533673 : ℚ) ≤ x 2 + (135 / 100 : ℚ) * (x 4 + x 5) - (1106 / 1000 : ℚ) * x 6 := by
  have hp0 := h.p0; have hp1 := h.p1; have hp2 := h.p2
  have hp5 := h.p5; have hp8 := h.p8; have hp9 := h.p9; have hp10 := h.p10
  have hp11 := h.p11; have hp12 := h.p12; have hp13 := h.p13; have hp14 := h.p14
  have hp15 := h.p15; have hp16 := h.p16; have hLE := h.lossE
  unfold terminalSmall.Predicate0 at hp0; unfold terminalSmall.Predicate1 at hp1
  unfold terminalSmall.Predicate2 at hp2; unfold terminalSmall.Predicate5 at hp5
  unfold terminalSmall.Predicate8 at hp8; unfold terminalSmall.Predicate9 at hp9
  unfold terminalSmall.Predicate10 at hp10; unfold terminalSmall.Predicate11 at hp11
  unfold terminalSmall.Predicate12 at hp12; unfold terminalSmall.Predicate13 at hp13
  unfold terminalSmall.Predicate14 at hp14; unfold terminalSmall.Predicate15 at hp15
  unfold terminalSmall.Predicate16 at hp16; unfold terminalTransportLoss.Predicate26 at hLE
  unfold Wall1RowI_x Wall1RowI6430 at hI
  rcases h.shifted with hs | hs
  · unfold terminalSmall.Predicate32 at hs
    linarith only [hp0, hp1, hp2, hp5, hp8, hp9, hp10, hp11, hp13, hp14, hp15, hp16, hLE, hI, hs]
  · unfold terminalSmall.Predicate33 at hs
    linarith only [hp0, hp1, hp2, hp5, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hLE, hI, hs]

/-- **Branch II LP Lower Bound:** `5533855 ≤ WF + 1.35*(n₀ + n₁) - 1.106*n₃` (exact min `2213542329 / 400`). -/
theorem wall1_branchII_lower_bound_6430 (x : ℕ → ℚ) (h : Wall1LPBase x) (hII : Wall1RowII_x x) :
    (5533855 : ℚ) ≤ x 2 + (135 / 100 : ℚ) * (x 4 + x 5) - (1106 / 1000 : ℚ) * x 6 := by
  have hp0 := h.p0; have hp1 := h.p1; have hp2 := h.p2
  have hp5 := h.p5; have hp8 := h.p8; have hp9 := h.p9; have hp10 := h.p10
  have hp11 := h.p11; have hp12 := h.p12; have hp13 := h.p13; have hp14 := h.p14
  have hp15 := h.p15; have hp16 := h.p16; have hp17 := h.p17
  unfold terminalSmall.Predicate0 at hp0; unfold terminalSmall.Predicate1 at hp1
  unfold terminalSmall.Predicate2 at hp2; unfold terminalSmall.Predicate5 at hp5
  unfold terminalSmall.Predicate8 at hp8; unfold terminalSmall.Predicate9 at hp9
  unfold terminalSmall.Predicate10 at hp10; unfold terminalSmall.Predicate11 at hp11
  unfold terminalSmall.Predicate12 at hp12; unfold terminalSmall.Predicate13 at hp13
  unfold terminalSmall.Predicate14 at hp14; unfold terminalSmall.Predicate15 at hp15
  unfold terminalSmall.Predicate16 at hp16; unfold terminalSmall.Predicate17 at hp17
  unfold Wall1RowII_x Wall1RowII6430 at hII
  rcases h.first with hf | hf <;> rcases h.shifted with hs | hs
  · unfold terminalSmall.Predicate20 at hf; unfold terminalSmall.Predicate32 at hs
    linarith only [hp0, hp1, hp2, hp5, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hII, hf, hs]
  · unfold terminalSmall.Predicate20 at hf; unfold terminalSmall.Predicate33 at hs
    rcases h.polar with hp | hp
    · unfold terminalSmall.Predicate34 at hp
      linarith only [hp0, hp1, hp2, hp5, hp9, hp10, hp11, hp13, hp14, hp15, hp16, hp17, hII, hf, hs, hp]
    · unfold terminalSmall.Predicate35 at hp
      linarith only [hp0, hp1, hp2, hp5, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hII, hf, hp]
  · unfold terminalSmall.Predicate24 at hf; unfold terminalSmall.Predicate32 at hs
    linarith only [hp0, hp1, hp2, hp5, hp8, hp9, hp10, hp11, hp13, hp14, hp15, hp16, hII, hf, hs]
  · unfold terminalSmall.Predicate24 at hf; unfold terminalSmall.Predicate33 at hs
    rcases h.polar with hp | hp
    · unfold terminalSmall.Predicate34 at hp
      linarith only [hp0, hp1, hp2, hp5, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hII, hf, hs, hp]
    · unfold terminalSmall.Predicate35 at hp
      linarith only [hp0, hp1, hp2, hp5, hp9, hp10, hp11, hp13, hp14, hp15, hp16, hp17, hII, hf, hs, hp]

/-- **Branch III LP Lower Bound:** `5534863 ≤ WF + 1.35*(n₀ + n₁) - 1.106*n₃` (exact min `5534863.8674`). -/
theorem wall1_branchIII_lower_bound_6430 (x : ℕ → ℚ) (h : Wall1LPBase x)
    (hIII : Wall1RowIII_x x) (hEv : Wall1RowLossEven72_x x) :
    (5534863 : ℚ) ≤ x 2 + (135 / 100 : ℚ) * (x 4 + x 5) - (1106 / 1000 : ℚ) * x 6 := by
  have hp1 := h.p1; have hp2 := h.p2
  have hp5 := h.p5; have hp8 := h.p8; have hp9 := h.p9; have hp10 := h.p10
  have hp11 := h.p11; have hp12 := h.p12; have hp13 := h.p13
  have hp15 := h.p15; have hp16 := h.p16; have hp17 := h.p17; have hLE := h.lossE
  unfold terminalSmall.Predicate1 at hp1; unfold terminalSmall.Predicate2 at hp2
  unfold terminalSmall.Predicate5 at hp5; unfold terminalSmall.Predicate8 at hp8
  unfold terminalSmall.Predicate9 at hp9; unfold terminalSmall.Predicate10 at hp10
  unfold terminalSmall.Predicate11 at hp11; unfold terminalSmall.Predicate12 at hp12
  unfold terminalSmall.Predicate13 at hp13; unfold terminalSmall.Predicate15 at hp15
  unfold terminalSmall.Predicate16 at hp16; unfold terminalSmall.Predicate17 at hp17
  unfold terminalTransportLoss.Predicate26 at hLE
  unfold Wall1RowIII_x Wall1RowIII6430 at hIII
  unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at hEv
  rcases h.first with hf | hf <;> rcases h.shifted with hs | hs
  · unfold terminalSmall.Predicate20 at hf; unfold terminalSmall.Predicate32 at hs
    linarith only [hp1, hp2, hp5, hp8, hp9, hp10, hp11, hp12, hp13, hp15, hp16, hLE, hIII, hEv, hf, hs]
  · unfold terminalSmall.Predicate20 at hf; unfold terminalSmall.Predicate33 at hs
    rcases h.polar with hp | hp
    · unfold terminalSmall.Predicate34 at hp
      linarith only [hp1, hp2, hp5, hp9, hp10, hp11, hp12, hp15, hp16, hp17, hLE, hIII, hEv, hf, hs, hp]
    · unfold terminalSmall.Predicate35 at hp
      linarith only [hp1, hp2, hp5, hp8, hp9, hp12, hp13, hp16, hp17, hLE, hIII, hEv, hf, hs, hp]
  · unfold terminalSmall.Predicate24 at hf; unfold terminalSmall.Predicate32 at hs
    linarith only [hp1, hp2, hp5, hp8, hp9, hp10, hp11, hp13, hp15, hp16, hLE, hIII, hEv, hf, hs]
  · unfold terminalSmall.Predicate24 at hf; unfold terminalSmall.Predicate33 at hs
    rcases h.polar with hp | hp
    · unfold terminalSmall.Predicate34 at hp
      linarith only [hp1, hp2, hp5, hp9, hp10, hp11, hp13, hp15, hp16, hp17, hLE, hIII, hEv, hf, hs, hp]
    · unfold terminalSmall.Predicate35 at hp
      linarith only [hp1, hp2, hp5, hp9, hp10, hp11, hp12, hp13, hp15, hp16, hp17, hLE, hIII, hEv, hf, hs, hp]

/-- **Universal Wall 1 LP Lower Bound (all 3 branches I, II, III):**
`5533673 ≤ WF + 1.35*(n₀ + n₁) - 1.106*n₃`. -/
theorem wall1_universal_wf_lower_bound_6430 (x : ℕ → ℚ) (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x)) :
    (5533673 : ℚ) ≤ x 2 + (135 / 100 : ℚ) * (x 4 + x 5) - (1106 / 1000 : ℚ) * x 6 := by
  rcases hw with hI | hII | ⟨hIII, hEv⟩
  · exact wall1_branchI_lower_bound_6430 x h hI
  · have := wall1_branchII_lower_bound_6430 x h hII; linarith only [this]
  · have := wall1_branchIII_lower_bound_6430 x h hIII hEv; linarith only [this]

/-! ## Section 3: Direct Exclusion of All 8 Shifted `H16Joint` and `H16Extended` Endpoints Through `64.30` -/

/-- Shifted `H16Joint` endpoint margin at agreement parameter `A` (baseline `A = 1481466` from
`H16JointEligible6412.encodedMargin`, shifted by exact `2 * 13606 * (A - 1481466) * (P - d)`). -/
def shiftedJointMargin (A : ℚ) (q : ℕ) (upper : Bool) (x : ℕ → ℚ) : ℚ :=
  if q = 1 then
    if upper then
      (-536542127460153679202354 + 1013649784092510460 * (A - 1481466)) +
        97160836916965296 * x 2 + 262347545735797630 * x 4 +
        131169187826908310 * x 5 - 107357212767131644 * x 6 + 1194538885620 * x 7
    else
      (-536549129823517680177068 + 1013258220852626836 * (A - 1481466)) +
        97160851306324398 * x 2 + 262346811194516478 * x 4 +
        131168433858500570 * x 5 - 107384800280258166 * x 6 + 421144886290 * x 7
  else if upper then
    (-1073084254133564455876042 + 2027299566699272932 * (A - 1481466)) +
      194321673691461690 * x 2 + 524695091086914882 * x 4 +
      262338375461484030 * x 5 - 214714425376804696 * x 6 + 2389077771240 * x 7
  else
    (-1073098258860292457825470 + 2026516440219505684 * (A - 1481466)) +
      194321702470179894 * x 2 + 524693622004352578 * x 4 +
      262336867524668550 * x 5 - 214769600403057740 * x 6 + 842289772580 * x 7

/-- Shifted `H16Extended` endpoint margin at agreement parameter `A` (baseline `A = 1481466` from
`H16ExtendedEligible6412.encodedMargin`, shifted by exact `2 * 16000 * (A - 1481466) * (P - d)`). -/
def shiftedExtendedMargin (A : ℚ) (q : ℕ) (upper : Bool) (x : ℕ → ℚ) : ℚ :=
  if q = 1 then
    if upper then
      (-982412198537564758411498 + 1969663843670560000 * (A - 1481466)) +
        177898567021214546 * x 2 + 482752056481741874 * x 4 +
        241368735608200274 * x 5 - 192267887665847912 * x 6 + 1533442233680 * x 7
    else
      (-982422297385808099218762 + 1969078917596896000 * (A - 1481466)) +
        177898585300154348 * x 2 + 482751154800452556 * x 4 +
        241367809125138856 * x 5 - 192309215935519136 * x 6 + 582159056360 * x 7
  else if upper then
    (-1964824396075703261621342 + 3939327685337952000 * (A - 1481466)) +
      355797133861449490 * x 2 + 965504112472375946 * x 4 +
      482737470970854846 * x 5 - 384535775136058120 * x 6 + 3066884467360 * x 7
  else
    (-1964844593772189943235870 + 3938157833190624000 * (A - 1481466)) +
      355797170419329094 * x 2 + 965502309109797310 * x 4 +
      482735618004732010 * x 5 - 384618431675400568 * x 6 + 1164318112720 * x 7

/-- **Parametric `H16Joint` Wall 1 Exclusion (`A ≥ 1480504`, covering `64.19` through `64.30`):**
No shifted `H16Joint` endpoint can fail under Wall 1 (`I ∨ II ∨ III`). -/
theorem exclude_shifted_joint_wall1_6430 (A : ℚ) (hA : (1480504 : ℚ) ≤ A)
    (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedJointMargin A q upper x ≤ 0) : False := by
  have hwf := wall1_universal_wf_lower_bound_6430 x h hw
  have hp0 := h.p0; have hp1 := h.p1; have hp2 := h.p2; have hp3 := h.p3
  unfold terminalSmall.Predicate0 at hp0; unfold terminalSmall.Predicate1 at hp1
  unfold terminalSmall.Predicate2 at hp2; unfold terminalSmall.Predicate3 at hp3
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [shiftedJointMargin, ite_true, ite_false, Bool.false_eq_true, show (2 : ℕ) ≠ 1 by decide] at hfail <;>
    linarith only [hA, hwf, hp0, hp1, hp2, hp3, hfail]

/-- **Parametric `H16Extended` Wall 1 Exclusion (`A ≥ 1480504`, covering `64.19` through `64.30`):**
No shifted `H16Extended` endpoint can fail under Wall 1 (`I ∨ II ∨ III`). -/
theorem exclude_shifted_extended_wall1_6430 (A : ℚ) (hA : (1480504 : ℚ) ≤ A)
    (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedExtendedMargin A q upper x ≤ 0) : False := by
  have hwf := wall1_universal_wf_lower_bound_6430 x h hw
  have hp0 := h.p0; have hp1 := h.p1; have hp2 := h.p2; have hp3 := h.p3
  unfold terminalSmall.Predicate0 at hp0; unfold terminalSmall.Predicate1 at hp1
  unfold terminalSmall.Predicate2 at hp2; unfold terminalSmall.Predicate3 at hp3
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [shiftedExtendedMargin, ite_true, ite_false, Bool.false_eq_true, show (2 : ℕ) ≠ 1 by decide] at hfail <;>
    linarith only [hA, hwf, hp0, hp1, hp2, hp3, hfail]

/-- Direct `64.20` (`A = 1481306`) Wall 1 `H16Joint` exclusion. -/
theorem exclude_joint_wall1_6420 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedJointMargin 1481306 q upper x ≤ 0) : False :=
  exclude_shifted_joint_wall1_6430 1481306 (by norm_num) q hq upper x h hw hfail

/-- Direct `64.20` (`A = 1481306`) Wall 1 `H16Extended` exclusion. -/
theorem exclude_extended_wall1_6420 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedExtendedMargin 1481306 q upper x ≤ 0) : False :=
  exclude_shifted_extended_wall1_6430 1481306 (by norm_num) q hq upper x h hw hfail

/-- Direct `64.21` (`A = 1481226`) Wall 1 `H16Joint` exclusion. -/
theorem exclude_joint_wall1_6421 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedJointMargin 1481226 q upper x ≤ 0) : False :=
  exclude_shifted_joint_wall1_6430 1481226 (by norm_num) q hq upper x h hw hfail

/-- Direct `64.21` (`A = 1481226`) Wall 1 `H16Extended` exclusion. -/
theorem exclude_extended_wall1_6421 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedExtendedMargin 1481226 q upper x ≤ 0) : False :=
  exclude_shifted_extended_wall1_6430 1481226 (by norm_num) q hq upper x h hw hfail

/-- Direct `64.30` (`A = 1480504`) Wall 1 `H16Joint` exclusion. -/
theorem exclude_joint_wall1_6430 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedJointMargin 1480504 q upper x ≤ 0) : False :=
  exclude_shifted_joint_wall1_6430 1480504 (by norm_num) q hq upper x h hw hfail

/-- Direct `64.30` (`A = 1480504`) Wall 1 `H16Extended` exclusion. -/
theorem exclude_extended_wall1_6430 (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool) (x : ℕ → ℚ)
    (h : Wall1LPBase x)
    (hw : Wall1RowI_x x ∨ Wall1RowII_x x ∨ (Wall1RowIII_x x ∧ Wall1RowLossEven72_x x))
    (hfail : shiftedExtendedMargin 1480504 q upper x ≤ 0) : False :=
  exclude_shifted_extended_wall1_6430 1480504 (by norm_num) q hq upper x h hw hfail

end ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
