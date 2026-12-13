import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerWall1R6430
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

theorem local_wall1_III_6438 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b c a1 : ℤ)
    (b0 : 0 ≤ a1) (bi : a1 ≤ kind.lowAllowance)
    (slo : 4*kind.threeCredit-3*kind.lowAllowance+a1 ≤ 2*n.determinantRoot-
      (n.secondNumerator-n.firstDirection)) :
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
    44 * v - 50 * δ + 4 * a1 ≤ 20 * K + 15 * r - 20 * w - 5 * e + 5 * c := by
  intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
  change 4*v-3*δ+a1 ≤ 2*K-w at slo
  change a1 ≤ δ at bi
  obtain ⟨hH16, hH16d, hH3, _⟩ := H_properties j hj
  obtain ⟨hc0, hG_cases, hG_2H⟩ := charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
  obtain ⟨hr_eq, hθ0, hK_lo, hshift, hshift_gt, he1, hδ01, hv01, hv1, hGpos_δ1⟩ := wall1_basic pr
  have he01 : e = 0 ∨ e = 1 := pr.second_source_simple
  have he_ge0 : 0 ≤ e := by rcases he01 with h' | h' <;> linarith only [b0,bi,h']
  have he_le1 : e ≤ 1 := by rcases he01 with h' | h' <;> linarith only [b0,bi,h']
  have ha0 : 0 ≤ n.leading := pr.leading_nonneg
  have hδ_ge0 : 0 ≤ δ := by rcases hδ01 with h' | h' <;> linarith only [b0,bi,h']
  rcases hG_cases with hG0 | hG_pos_cases
  · -- CASE A: G = 0
    obtain ⟨ho0, hr0, hδ1_e0, hw_le, _, hv1_A⟩ := wall1_caseA_bounds pr hG0
    rcases hv01 with hv0 | hv1'
    · rcases hδ01 with hδ0 | hδ1
      · rcases he01 with he0 | he1'
        · linarith only [b0,bi,hc0, hshift, hw_le, hr0, hv0, hδ0, he0]
        · have hr1 := he1 hδ0 he1'
          have hθ1 : 1 ≤ n.wronskianOrder := by
            have := pr.wronskian; have := pr.first_numerator_nonneg
            have := pr.second_factor; omega
          by_cases h2w : 2 * w > r
          · have hsg := hshift_gt (by linarith only [b0,bi,h2w, hδ0])
            linarith only [b0,bi,hc0, hsg, hw_le, hr1, hθ1, hv0, hδ0, he1']
          · linarith only [b0,bi,hc0, hshift, h2w, hr1, hv0, hδ0, he1']
      · have he0 := hδ1_e0 hδ1
        linarith only [b0,bi,hc0, hshift, hw_le, hr0, hv0, hδ1, he0]
    · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
      obtain ⟨hr2, hwle0, _⟩ := hv1_A hv1'
      linarith only [b0,bi,hc0, h2Kw, hr2, hwle0, hv1', hδ0, he_le1]
  · -- G > 0
    have hGpos : 0 < G := by rcases hG_pos_cases with h' | h' <;> linarith only [b0,bi,h', hH16]
    have hz0 : n.secondDenominator = 0 := by rcases pr.coprime_second with h' | h' <;> omega
    by_cases hwr : w ≤ r
    · -- CASE B: G > 0, w ≤ r
      rcases hv01 with hv0 | hv1'
      · rcases hδ01 with hδ0 | hδ1
        · rcases he01 with he0 | he1'
          · linarith only [b0,bi,hc0, hshift, hwr, hv0, hδ0, he0]
          · have hr1 := he1 hδ0 he1'
            have hθ1 : 1 ≤ n.wronskianOrder := by
              have := pr.wronskian; have := pr.first_numerator_nonneg
              have := pr.source_lower; have := pr.second_factor; omega
            by_cases h2w : 2 * w > r
            · have hsg := hshift_gt (by linarith only [b0,bi,h2w, hδ0])
              linarith only [b0,bi,hc0, hsg, hwr, hr1, hθ1, hv0, hδ0, he1']
            · linarith only [b0,bi,hc0, hshift, h2w, hr1, hv0, hδ0, he1']
        · linarith only [b0,bi,hc0, hshift, hwr, hv0, hδ1, he_le1]
      · obtain ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
        have hr2 : 2 ≤ r := by
          by_cases hC : n.crossPolynomial < G
          · exact (wall1_caseB_lt pr hGpos hC).2.2.2.2 hv1'
          · push Not at hC
            have hr2G := (wall1_caseB_ge pr hGpos hC).2.1
            rcases hG_pos_cases with h' | h' <;> linarith only [b0,bi,hr2G, h', hH16, hδ0]
        linarith only [b0,bi,hc0, h2Kw, hwr, hr2, hv1', hδ0, he_le1]
    · -- CASE C: G > 0, r < w
      push Not at hwr
      have hG16 : 16 ≤ G := by rcases hG_pos_cases with h' | h' <;> linarith only [b0,bi,h', hH16]
      obtain ⟨hC, huC, hθr, hr0, hmain_or_corner⟩ := wall1_caseC_dichotomy pr (by omega) hwr
      rcases hmain_or_corner with ⟨hw_eq, hm_eq, hw_2r, h2K, h5w, h2K_odd⟩ |
          ⟨hδ1, hv0, hw_r1, hK_m1, hr_le1, _, _⟩
      · rcases hG_pos_cases with hGH | hG2H
        · -- G = H, b is EVEN => b ≤ 4 or b ≥ 6
          have hb_split : b ≤ 4 ∨ 6 ≤ b := by omega
          rcases hb_split with hb4 | hb6
          · have h4K_b : 4 * K = H * b + 8 * r - 8 * H - 4 * n.leading := by
              linarith only [b0,bi,hb_eq, hz0, hw_eq, hGH]
            have hHb4 : H * b ≤ 4 * H := by nlinarith only [hb4, hH16]
            have h10r8 : 8 * H + 6 * n.leading - 6 * δ ≤ 10 * r := by
              linarith only [b0,bi,h4K_b, h2K, hw_eq, hGH, hHb4]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ha_pos : 1 ≤ n.leading
                · linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2K, h10r8, ha_pos, hv0, hδ0, he_le1]
                · have ha_z : n.leading = 0 := by omega
                  rcases he01 with he0 | he1'
                  · linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2K, h10r8, ha_z, hv0, hδ0, he0]
                  · have hw_odd : w % 2 = 1 := by
                      have hrodd : r % 2 = 1 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : w = 2 * H - r := by linarith only [b0,bi,hw_eq, hGH, ha_z]
                      omega
                    have h2Ko := h2K_odd hδ0 hw_odd
                    have h10r8' : 8 * H + 2 ≤ 10 * r := by
                      linarith only [b0,bi,h4K_b, h2Ko, hw_eq, hGH, ha_z, hHb4]
                    linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2Ko, h10r8', ha_z, hv0, hδ0, he1']
              · linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2K, h10r8, ha0, hv0, hδ1, he_le1, slo, h4K_b,hHb4]
            · have ⟨hδ0, ha1, h2Kw, _, _⟩ := hv1 hv1'
              have h10r8' : 8 * H + 14 ≤ 10 * r := by
                linarith only [h4K_b, h2Kw, hw_eq, hGH, ha1, hHb4]
              linarith only [b0,bi,hGH, hH16, hc0, hw_eq, h2Kw, h10r8', ha1, hv1', hδ0, he_le1]
          · have h4K6 : 6 * H + 4 * r - 4 * w ≤ 4 * K := by
              have hHb6 : 6 * H ≤ H * b := by nlinarith only [hb6, hH16]
              linarith only [b0,bi,hHb6, hb_eq, hz0]
            let t := 3 * r - 2 * H
            have ht_lo : n.leading - δ + 4 * v ≤ t := by
              dsimp only [t]; linarith only [b0,bi,hw_2r, hw_eq, hGH]
            have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
              dsimp only [t]; linarith only [b0,bi,h5w, hw_eq, hGH]
            have ht_ne0 : t % 3 ≠ 0 := sub_mul_three_mod_three_ne_zero r H hH3
            have hIII_t : 25 * t - 40 * n.leading - 5 * e ≤ 20 * K + 15 * r - 20 * w - 5 * e := by
              dsimp only [t]; linarith only [b0,bi,h4K6, hw_eq, hGH]
            rcases hv01 with hv0 | hv1'
            · rcases hδ01 with hδ0 | hδ1
              · by_cases ht16 : 16 ≤ t
                · linarith only [b0,bi,hc0, hIII_t, h5a, ht16, hv0, hδ0, he_ge0, he_le1]
                · rcases he01 with he0 | he1'
                  · have htev : t % 2 = 0 := by
                      have hrev : r % 2 = 0 := by dsimp only [r]; omega
                      have hHev : H % 2 = 0 := by obtain ⟨q, hq⟩ := hH16d; omega
                      have : (3 * r - 2 * H) % 2 = 0 := by omega
                      exact this
                    have ht_cases : t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 10 ∨ t = 14 := by omega
                    rcases ht_cases with h' | h' | h' | h' | h'
                    · have ha_cap : n.leading ≤ 1 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 2 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 5 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 6 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                    · have ha_cap : n.leading ≤ 8 := by omega
                      linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he0]
                  · by_cases ht5 : 5 ≤ t
                    · linarith only [b0,bi,hc0, hIII_t, h5a, ht5, hv0, hδ0, he1']
                    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 4 := by omega
                      rcases ht_cases with h' | h' | h'
                      · have ha_cap : n.leading ≤ 0 := by omega
                        linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
                      · have ha_cap : n.leading ≤ 1 := by omega
                        linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
                      · have ha_cap : n.leading ≤ 2 := by omega
                        linarith only [b0,bi,hc0, hIII_t, h', ha_cap, hv0, hδ0, he1']
              · have he1' := hGpos_δ1 hGpos hδ1
                linarith only [b0,bi,hc0, hIII_t, ht_lo, h5a, ha0, hv0, hδ1, he1']
            · have ⟨hδ0, ha1, _, _, _⟩ := hv1 hv1'
              linarith only [b0,bi,hc0, hIII_t, ht_lo, h5a, ha1, hv1', hδ0, he_le1]
        · have ⟨hc23, _⟩ := hG_2H hG2H
          let t := 3 * r - 2 * G
          have ht_lo : n.leading - δ + 4 * v ≤ t := by
            dsimp [t]; linarith only [b0,bi,hw_2r,hw_eq]
          have h5a : 5 * n.leading ≤ 3 * t - 2 * e + 5 * δ + 2 := by
            dsimp [t]; linarith only [b0,bi,h5w,hw_eq]
          have par : (t-e)%2=0 := by
            dsimp [t,r,e]
            omega
          rcases hv01 with hv0 | hv1'
          · have cut : -12*δ ≤ 5*t-6*n.leading-3*e := by
              clear * - ht_lo h5a par he01 hδ01 ha0 hv0
              clear_value t
              have cases : t≤1 ∨ 2≤t := by omega
              rcases cases with ht|ht <;> rcases hδ01 with h|h <;> rcases he01 with x|x <;> omega
            dsimp [t] at cut
            linarith only [b0,bi,cut,hc23,hw_eq,h2K,hv0,slo]
          · have ⟨hδ0, _, h2Kw, _, _⟩ := hv1 hv1'
            dsimp [t] at ht_lo h5a
            linarith only [b0,bi,hc23,hw_eq,ha0,h2Kw,ht_lo,h5a,hv1',hδ0,he_le1]
      · linarith only [b0,bi,hc0,hδ1,hv0,hw_r1,hK_m1,hr_le1,he_le1,slo]


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
