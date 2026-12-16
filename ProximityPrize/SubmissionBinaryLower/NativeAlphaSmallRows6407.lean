import Mathlib.Tactic
set_option Elab.async false

-- merged module NativeAlphaSmallLocal6407
section Merged_NativeAlphaSmallLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.AlphaSmallLocal
set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

theorem high_1 (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : (g1 ≥ 0))
    (h10 : (o = ((2 * e2) + zz)))
    (h11 : ((zd > 0) → (zz = 0)))
    (h12 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h14 : (zz = (if (g1 > 0) then 1 else 0)))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h20 : ((m > 0) → (((a + 4) - (4 * m)) ≥ (min 3 (min ((3 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h21 : ((g1 % 1) = 0))
    (h22 : (charge ≥ 0))
    (h23 : (charge ≥ (g1 - 1)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 0)) := by
  by_cases branch0 : (zd > 0)
  · have premise0 := h11 branch0
    clear h11
    by_cases branch1 : (ep > (th - m))
    · have premise1 := h13 branch1
      clear h13
      by_cases branch2 : (m > 0)
      · have premise2 := h20 branch2
        clear h20
        by_cases branch3 : (g1 > 0)
        · rw [ite_eq_left branch3] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch3] at h14
          by_cases branch4 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch4] at h8
            by_cases branch5 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch5] at h12
              by_cases branch6 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch6] at h19
                by_cases branch7 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch7] at premise2
                  by_cases branch8 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch8] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch8)] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch7)] at premise2
                  clear * - branch7 branch3 premise1 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
              · rw [min_eq_right (le_of_not_ge branch6)] at h19
                by_cases branch9 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch9] at premise2
                  by_cases branch10 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch10] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch10)] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch9)] at premise2
                  clear * - branch9 branch3 premise1 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h12
              by_cases branch11 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch11] at h19
                by_cases branch12 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch12] at premise2
                  by_cases branch13 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch13] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch13)] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch12)] at premise2
                  by_cases branch14 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch14] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch14)] at premise2
                    clear * - branch3 premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch11)] at h19
                by_cases branch15 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch15] at premise2
                  by_cases branch16 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch16] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch16)] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch15)] at premise2
                  by_cases branch17 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch17] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch17)] at premise2
                    clear * - branch3 premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h8
            clear * - branch2 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        clear * - branch2 branch1 h6 h5
        omega
    · clear h13
      by_cases branch18 : (m > 0)
      · have premise18 := h20 branch18
        clear h20
        by_cases branch19 : (g1 > 0)
        · rw [ite_eq_left branch19] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch19] at h14
          by_cases branch20 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch20] at h8
            clear * - branch18 branch1 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch20)] at h8
            clear * - branch18 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        by_cases branch21 : (g1 > 0)
        · rw [ite_eq_left branch21] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch21] at h14
          by_cases branch22 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch22] at h8
            clear * - branch18 h22 h16 h15 h14 h10 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch22)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega
  · clear h11
    by_cases branch23 : (ep > (th - m))
    · have premise23 := h13 branch23
      clear h13
      by_cases branch24 : (m > 0)
      · have premise24 := h20 branch24
        clear h20
        by_cases branch25 : (g1 > 0)
        · rw [ite_eq_left branch25] at h14
          by_cases branch26 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch26] at h8
            by_cases branch27 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch27] at h12
              by_cases branch28 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch28] at h19
                by_cases branch29 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch29] at premise24
                  by_cases branch30 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch30] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch30)] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch29)] at premise24
                  by_cases branch31 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch31] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch31)] at premise24
                    by_contra! negGoal
                    let signedDiv0 : ℤ := ((m + 1) / 2)
                    let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                    let signedDiv2 : ℤ := (g1 / 1)
                    have terminalCut0 : (-1:ℤ)*a ≤ (0:ℤ) := by
                      clear * - h0
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut2 : (-1:ℤ)*h ≤ (0:ℤ) := by
                      clear * - h2
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut6 : (1:ℤ)*m + (-2:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h5
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      clear * - h6
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                      clear * - h7
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h8
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut12 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut13 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut14 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                      clear * - h12
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut16 : (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut17 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut19 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut20 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut21 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                      clear * - h17
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut23 : (-1:ℤ)*g + (1:ℤ)*wp + (-1:ℤ)*zd ≤ (0:ℤ) := by
                      clear * - h19
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut26 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                      clear * - h22
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut27 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (1:ℤ) := by
                      clear * - h23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut28 : (1:ℤ)*zd ≤ (0:ℤ) := by
                      clear * - branch0
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut30 : (-2:ℤ)*R + (-1:ℤ)*a + (-1:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - premise23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut31 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - premise23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut32 : (-1:ℤ)*m ≤ (-1:ℤ) := by
                      clear * - branch24
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut33 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - premise24
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut40 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                      clear * - negGoal
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut42 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut43 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut45 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (1:ℤ) := by
                      clear * - terminalCut12 terminalCut16
                      omega
                    have terminalCut46 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (-1:ℤ) := by
                      clear * - terminalCut13 terminalCut17
                      omega
                    have terminalCut47 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                      clear * - terminalCut33 terminalCut17
                      omega
                    have terminalCut50 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                      clear * - terminalCut21 terminalCut14
                      omega
                    have terminalCut51 : (-1:ℤ)*k + (2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      clear * - terminalCut9 terminalCut8
                      omega
                    have terminalCut54 : (1:ℤ)*h + (1:ℤ)*signedDiv0 + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                      clear * - terminalCut43 terminalCut8
                      omega
                    have terminalCut57 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (1:ℤ) := by
                      clear * - terminalCut3 terminalCut45
                      omega
                    have terminalCut58 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (-1:ℤ) := by
                      clear * - terminalCut4 terminalCut46
                      omega
                    have terminalCut59 : (-1:ℤ)*R + (-1:ℤ)*e2 + (1:ℤ)*g + (-1:ℤ)*signedDiv1 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut50 terminalCut19
                      omega
                    have terminalCut60 : (1:ℤ)*charge + (2:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut40 terminalCut20
                      omega
                    have terminalCut61 : (-4:ℤ)*e2 + (-4:ℤ)*g + (1:ℤ)*m ≤ (2:ℤ) := by
                      clear * - terminalCut6 terminalCut57
                      omega
                    have terminalCut62 : (2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*loss + (-2:ℤ)*m ≤ (-1:ℤ) := by
                      clear * - terminalCut10 terminalCut58
                      omega
                    have terminalCut64 : (-2:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*m ≤ (-1:ℤ) := by
                      clear * - terminalCut30 terminalCut58
                      omega
                    have terminalCut65 : (2:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*m ≤ (1:ℤ) := by
                      clear * - terminalCut31 terminalCut57
                      omega
                    have terminalCut68 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*h + (1:ℤ)*signedDiv0 + (2:ℤ)*signedDiv1 ≤ (2:ℤ) := by
                      clear * - terminalCut54 terminalCut57
                      omega
                    have terminalCut70 : (2:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g ≤ (0:ℤ) := by
                      clear * - terminalCut32 terminalCut65
                      omega
                    have terminalCut71 : (-2:ℤ)*R + (-1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g ≤ (1:ℤ) := by
                      clear * - terminalCut61 terminalCut64
                      omega
                    have terminalCut72 : (4:ℤ)*R + (2:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*loss ≤ (1:ℤ) := by
                      clear * - terminalCut62 terminalCut65
                      omega
                    have terminalCut74 : (-1:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*g1 ≤ (-1:ℤ) := by
                      clear * - terminalCut47 terminalCut64
                      omega
                    have terminalCut78 : (-2:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*e2 + (2:ℤ)*g + (-2:ℤ)*signedDiv0 ≤ (-1:ℤ) := by
                      clear * - terminalCut42 terminalCut64
                      omega
                    have terminalCut79 : (-1:ℤ)*signedDiv0 ≤ (-1:ℤ) := by
                      clear * - terminalCut78 terminalCut70
                      omega
                    have terminalCut84 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut60 terminalCut26
                      omega
                    have terminalCut86 : (-1:ℤ)*g + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut28 terminalCut23
                      omega
                    have terminalCut87 : (2:ℤ)*e2 + (1:ℤ)*g1 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut60 terminalCut27
                      omega
                    have terminalCut88 : (1:ℤ)*e2 + (-1:ℤ)*loss + (2:ℤ)*signedDiv0 + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut84 terminalCut51
                      omega
                    have terminalCut89 : (2:ℤ)*e2 + (1:ℤ)*g1 + (-2:ℤ)*loss + (4:ℤ)*signedDiv0 + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut87 terminalCut51
                      omega
                    have terminalCut90 : (4:ℤ)*R + (2:ℤ)*a + (-1:ℤ)*e2 + (-2:ℤ)*g + (2:ℤ)*signedDiv0 + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut72 terminalCut88
                      omega
                    have terminalCut91 : (8:ℤ)*R + (4:ℤ)*a + (-2:ℤ)*e2 + (-4:ℤ)*g + (1:ℤ)*g1 + (4:ℤ)*signedDiv0 + (2:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut72 terminalCut89
                      omega
                    have terminalCut92 : (7:ℤ)*R + (3:ℤ)*a + (-2:ℤ)*g + (4:ℤ)*signedDiv0 + (2:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut91 terminalCut74
                      omega
                    have terminalCut98 : (-2:ℤ)*R + (-4:ℤ)*e2 + (1:ℤ)*h + (1:ℤ)*signedDiv0 + (-4:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut68 terminalCut59
                      omega
                    have terminalCut99 : (-2:ℤ)*R + (-1:ℤ)*a + (-1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      clear * - terminalCut78 terminalCut71
                      omega
                    have terminalCut103 : (-2:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*e2 + (-2:ℤ)*signedDiv0 + (2:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut78 terminalCut86
                      omega
                    have terminalCut104 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*e2 + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut78 terminalCut90
                      omega
                    have terminalCut105 : (5:ℤ)*R + (2:ℤ)*a + (2:ℤ)*e2 + (2:ℤ)*signedDiv0 + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut78 terminalCut92
                      omega
                    have terminalCut111 : (-2:ℤ)*R + (-4:ℤ)*e2 + (1:ℤ)*signedDiv0 + (-4:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut98 terminalCut2
                      omega
                    have terminalCut115 : (5:ℤ)*R + (2:ℤ)*a + (2:ℤ)*e2 + (2:ℤ)*wp ≤ (-2:ℤ) := by
                      clear * - terminalCut105 terminalCut79
                      omega
                    have terminalCut116 : (1:ℤ)*R + (2:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut105 terminalCut99
                      omega
                    have terminalCut122 : (-1:ℤ)*R + (-2:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut111 terminalCut79
                      omega
                    have terminalCut126 : (-6:ℤ)*R + (-1:ℤ)*a + (-6:ℤ)*e2 + (-6:ℤ)*wp ≤ (3:ℤ) := by
                      clear * - terminalCut111 terminalCut103
                      omega
                    have terminalCut141 : (1:ℤ)*a + (-3:ℤ)*e2 + (-3:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut104 terminalCut122
                      omega
                    have terminalCut150 : (1:ℤ)*a + (-4:ℤ)*e2 + (-4:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut115 terminalCut122
                      omega
                    have terminalCut154 : (-1:ℤ)*a + (6:ℤ)*e2 + (6:ℤ)*wp ≤ (3:ℤ) := by
                      clear * - terminalCut116 terminalCut126
                      omega
                    have terminalCut221 : (-1:ℤ)*e2 + (-1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut150 terminalCut0
                      omega
                    have terminalCut223 : (1:ℤ)*e2 + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut141 terminalCut154
                      omega
                    have terminalCut225 : (0:ℤ) ≤ (-1:ℤ) := by
                      clear * - terminalCut223 terminalCut221
                      omega
                    clear * - terminalCut225
                    omega
              · rw [min_eq_right (le_of_not_ge branch28)] at h19
                by_cases branch32 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch32] at premise24
                  by_cases branch33 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch33] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h2 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch33)] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h1
                    omega
                · rw [min_eq_right (le_of_not_ge branch32)] at premise24
                  by_cases branch34 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch34] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h2 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch34)] at premise24
                    clear * - premise24 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h2 h1
                    omega
            · rw [max_eq_left (le_of_not_ge branch27)] at h12
              by_cases branch35 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch35] at h19
                by_cases branch36 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch36] at premise24
                  by_cases branch37 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch37] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch37)] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch36)] at premise24
                  by_cases branch38 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch38] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch38)] at premise24
                    clear * - premise24 premise23 branch0 h23 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch35)] at h19
                by_cases branch39 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch39] at premise24
                  by_cases branch40 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch40] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch40)] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h1
                    omega
                · rw [min_eq_right (le_of_not_ge branch39)] at premise24
                  by_cases branch41 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch41] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch41)] at premise24
                    clear * - premise24 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h1
                    omega
          · rw [max_eq_left (le_of_not_ge branch26)] at h8
            clear * - branch24 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
        · rw [ite_eq_right branch25] at h14
          by_cases branch42 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch42] at h8
            by_cases branch43 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch43] at h12
              by_cases branch44 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch44] at h19
                by_cases branch45 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch45] at premise24
                  by_cases branch46 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch46] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch46)] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch45)] at premise24
                  clear * - branch45 branch25 premise23 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
              · rw [min_eq_right (le_of_not_ge branch44)] at h19
                by_cases branch47 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch47] at premise24
                  by_cases branch48 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch48] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch48)] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch47)] at premise24
                  clear * - branch47 branch25 premise23 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
            · rw [max_eq_left (le_of_not_ge branch43)] at h12
              by_cases branch49 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch49] at h19
                by_cases branch50 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch50] at premise24
                  by_cases branch51 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch51] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch51)] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch50)] at premise24
                  by_cases branch52 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch52] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch52)] at premise24
                    clear * - branch25 premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch49)] at h19
                by_cases branch53 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch53] at premise24
                  by_cases branch54 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch54] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch54)] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch53)] at premise24
                  by_cases branch55 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch55] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch55)] at premise24
                    clear * - branch25 premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
          · rw [max_eq_left (le_of_not_ge branch42)] at h8
            clear * - branch24 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        clear * - branch24 branch23 h6 h5
        omega
    · clear h13
      by_cases branch56 : (m > 0)
      · have premise56 := h20 branch56
        clear h20
        by_cases branch57 : (g1 > 0)
        · rw [ite_eq_left branch57] at h14
          by_cases branch58 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch58] at h8
            clear * - branch56 branch23 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch58)] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
        · rw [ite_eq_right branch57] at h14
          by_cases branch59 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch59] at h8
            clear * - branch56 branch23 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch59)] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        by_cases branch60 : (g1 > 0)
        · rw [ite_eq_left branch60] at h14
          by_cases branch61 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch61] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch61)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega
        · rw [ite_eq_right branch60] at h14
          by_cases branch62 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch62] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch62)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega

theorem high_2 (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : (g1 ≥ 0))
    (h10 : (o = ((2 * e2) + zz)))
    (h11 : ((zd > 0) → (zz = 0)))
    (h12 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h14 : (zz = (if (g1 > 0) then 1 else 0)))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h20 : ((m > 0) → (((a + 4) - (4 * m)) ≥ (min 3 (min ((3 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h21 : ((g1 % 2) = 0))
    (h22 : (charge ≥ 0))
    (h23 : (charge ≥ (g1 - 2)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 0)) := by
  by_cases branch0 : (zd > 0)
  · have premise0 := h11 branch0
    clear h11
    by_cases branch1 : (ep > (th - m))
    · have premise1 := h13 branch1
      clear h13
      by_cases branch2 : (m > 0)
      · have premise2 := h20 branch2
        clear h20
        by_cases branch3 : (g1 > 0)
        · rw [ite_eq_left branch3] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch3] at h14
          by_cases branch4 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch4] at h8
            by_cases branch5 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch5] at h12
              by_cases branch6 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch6] at h19
                by_cases branch7 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch7] at premise2
                  by_cases branch8 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch8] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch8)] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch7)] at premise2
                  clear * - branch7 branch3 premise1 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
              · rw [min_eq_right (le_of_not_ge branch6)] at h19
                by_cases branch9 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch9] at premise2
                  by_cases branch10 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch10] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch10)] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch9)] at premise2
                  clear * - branch9 branch3 premise1 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h12
              by_cases branch11 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch11] at h19
                by_cases branch12 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch12] at premise2
                  by_cases branch13 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch13] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch13)] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch12)] at premise2
                  by_cases branch14 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch14] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch14)] at premise2
                    clear * - branch3 premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch11)] at h19
                by_cases branch15 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch15] at premise2
                  by_cases branch16 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch16] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch16)] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch15)] at premise2
                  by_cases branch17 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch17] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch17)] at premise2
                    clear * - branch3 premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h8
            clear * - branch2 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        clear * - branch2 branch1 h6 h5
        omega
    · clear h13
      by_cases branch18 : (m > 0)
      · have premise18 := h20 branch18
        clear h20
        by_cases branch19 : (g1 > 0)
        · rw [ite_eq_left branch19] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch19] at h14
          by_cases branch20 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch20] at h8
            clear * - branch18 branch1 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch20)] at h8
            clear * - branch18 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        by_cases branch21 : (g1 > 0)
        · rw [ite_eq_left branch21] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch21] at h14
          by_cases branch22 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch22] at h8
            clear * - branch18 h22 h16 h15 h14 h10 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch22)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega
  · clear h11
    by_cases branch23 : (ep > (th - m))
    · have premise23 := h13 branch23
      clear h13
      by_cases branch24 : (m > 0)
      · have premise24 := h20 branch24
        clear h20
        by_cases branch25 : (g1 > 0)
        · rw [ite_eq_left branch25] at h14
          by_cases branch26 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch26] at h8
            by_cases branch27 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch27] at h12
              by_cases branch28 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch28] at h19
                by_cases branch29 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch29] at premise24
                  by_cases branch30 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch30] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch30)] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch29)] at premise24
                  by_cases branch31 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch31] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch31)] at premise24
                    by_contra! negGoal
                    let signedDiv0 : ℤ := ((m + 1) / 2)
                    let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                    let signedDiv2 : ℤ := (g1 / 2)
                    have terminalCut0 : (-1:ℤ)*a ≤ (0:ℤ) := by
                      clear * - h0
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut2 : (-1:ℤ)*h ≤ (0:ℤ) := by
                      clear * - h2
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut6 : (1:ℤ)*m + (-2:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h5
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      clear * - h6
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                      clear * - h7
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h8
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut12 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut13 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut14 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                      clear * - h12
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut16 : (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut17 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut19 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut20 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut21 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                      clear * - h17
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut24 : (1:ℤ)*g1 + (-2:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - h21
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut25 : (-1:ℤ)*g1 + (2:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - h21
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut26 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                      clear * - h22
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut27 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (2:ℤ) := by
                      clear * - h23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut31 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - premise23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut33 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - premise24
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut40 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                      clear * - negGoal
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut42 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut43 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut45 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (1:ℤ) := by
                      clear * - terminalCut12 terminalCut16
                      omega
                    have terminalCut46 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (-1:ℤ) := by
                      clear * - terminalCut13 terminalCut17
                      omega
                    have terminalCut47 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                      clear * - terminalCut33 terminalCut17
                      omega
                    have terminalCut50 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*pb + (-1:ℤ)*th ≤ (1:ℤ) := by
                      clear * - terminalCut43 terminalCut14
                      omega
                    have terminalCut52 : (-1:ℤ)*k + (2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      clear * - terminalCut9 terminalCut8
                      omega
                    have terminalCut55 : (1:ℤ)*h + (2:ℤ)*pb + (1:ℤ)*signedDiv0 + (-1:ℤ)*th ≤ (1:ℤ) := by
                      clear * - terminalCut50 terminalCut8
                      omega
                    have terminalCut58 : (-1:ℤ)*charge + (2:ℤ)*signedDiv2 ≤ (2:ℤ) := by
                      clear * - terminalCut27 terminalCut25
                      omega
                    have terminalCut59 : (1:ℤ)*R + (1:ℤ)*m + (-2:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - terminalCut47 terminalCut24
                      omega
                    have terminalCut64 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (1:ℤ) := by
                      clear * - terminalCut3 terminalCut45
                      omega
                    have terminalCut65 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (-1:ℤ) := by
                      clear * - terminalCut4 terminalCut46
                      omega
                    have terminalCut66 : (-1:ℤ)*R + (-1:ℤ)*e2 + (1:ℤ)*g + (-1:ℤ)*pb + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut21 terminalCut19
                      omega
                    have terminalCut67 : (1:ℤ)*charge + (2:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut40 terminalCut20
                      omega
                    have terminalCut68 : (-4:ℤ)*e2 + (-4:ℤ)*g + (1:ℤ)*m ≤ (2:ℤ) := by
                      clear * - terminalCut6 terminalCut64
                      omega
                    have terminalCut69 : (2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*loss + (-2:ℤ)*m ≤ (-1:ℤ) := by
                      clear * - terminalCut10 terminalCut65
                      omega
                    have terminalCut72 : (2:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*m ≤ (1:ℤ) := by
                      clear * - terminalCut31 terminalCut64
                      omega
                    have terminalCut75 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*h + (2:ℤ)*pb + (1:ℤ)*signedDiv0 ≤ (2:ℤ) := by
                      clear * - terminalCut55 terminalCut64
                      omega
                    have terminalCut77 : (2:ℤ)*R + (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*m ≤ (1:ℤ) := by
                      clear * - terminalCut0 terminalCut72
                      omega
                    have terminalCut84 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut67 terminalCut26
                      omega
                    have terminalCut86 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (1:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut67 terminalCut58
                      omega
                    have terminalCut88 : (1:ℤ)*e2 + (-1:ℤ)*loss + (2:ℤ)*signedDiv0 + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut84 terminalCut52
                      omega
                    have terminalCut89 : (1:ℤ)*e2 + (-1:ℤ)*loss + (2:ℤ)*signedDiv0 + (1:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut86 terminalCut52
                      omega
                    have terminalCut90 : (3:ℤ)*e2 + (2:ℤ)*g + (-2:ℤ)*m + (2:ℤ)*signedDiv0 + (1:ℤ)*wp ≤ (-2:ℤ) := by
                      clear * - terminalCut69 terminalCut88
                      omega
                    have terminalCut91 : (3:ℤ)*e2 + (2:ℤ)*g + (-2:ℤ)*m + (2:ℤ)*signedDiv0 + (1:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut69 terminalCut89
                      omega
                    have terminalCut92 : (-4:ℤ)*e2 + (1:ℤ)*m + (-2:ℤ)*pb + (-4:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut77 terminalCut66
                      omega
                    have terminalCut93 : (-1:ℤ)*e2 + (1:ℤ)*g + (1:ℤ)*m + (-1:ℤ)*pb + (-2:ℤ)*signedDiv2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut59 terminalCut66
                      omega
                    have terminalCut101 : (-2:ℤ)*e2 + (-2:ℤ)*g + (2:ℤ)*pb + (1:ℤ)*signedDiv0 ≤ (2:ℤ) := by
                      clear * - terminalCut75 terminalCut2
                      omega
                    have terminalCut113 : (8:ℤ)*e2 + (8:ℤ)*g + (-7:ℤ)*m + (-2:ℤ)*pb + (8:ℤ)*signedDiv0 ≤ (-7:ℤ) := by
                      clear * - terminalCut90 terminalCut92
                      omega
                    have terminalCut123 : (5:ℤ)*e2 + (5:ℤ)*g + (-3:ℤ)*m + (-1:ℤ)*pb + (4:ℤ)*signedDiv0 ≤ (-2:ℤ) := by
                      clear * - terminalCut91 terminalCut93
                      omega
                    have terminalCut169 : (-4:ℤ)*e2 + (-4:ℤ)*g + (1:ℤ)*m + (4:ℤ)*pb ≤ (4:ℤ) := by
                      clear * - terminalCut101 terminalCut42
                      omega
                    have terminalCut175 : (8:ℤ)*e2 + (8:ℤ)*g + (-3:ℤ)*m + (-2:ℤ)*pb ≤ (-7:ℤ) := by
                      clear * - terminalCut113 terminalCut42
                      omega
                    have terminalCut178 : (5:ℤ)*e2 + (5:ℤ)*g + (-1:ℤ)*m + (-1:ℤ)*pb ≤ (-2:ℤ) := by
                      clear * - terminalCut123 terminalCut42
                      omega
                    have terminalCut298 : (-2:ℤ)*e2 + (-2:ℤ)*g + (-1:ℤ)*pb ≤ (-1:ℤ) := by
                      clear * - terminalCut68 terminalCut175
                      omega
                    have terminalCut301 : (1:ℤ)*e2 + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                      clear * - terminalCut68 terminalCut178
                      omega
                    have terminalCut489 : (-2:ℤ)*e2 + (-2:ℤ)*g + (5:ℤ)*pb ≤ (2:ℤ) := by
                      clear * - terminalCut169 terminalCut175
                      omega
                    have terminalCut605 : (-1:ℤ)*pb ≤ (-1:ℤ) := by
                      clear * - terminalCut301 terminalCut298
                      omega
                    have terminalCut754 : (1:ℤ)*pb ≤ (0:ℤ) := by
                      clear * - terminalCut301 terminalCut489
                      omega
                    have terminalCut2167 : (0:ℤ) ≤ (-1:ℤ) := by
                      clear * - terminalCut754 terminalCut605
                      omega
                    clear * - terminalCut2167
                    omega
              · rw [min_eq_right (le_of_not_ge branch28)] at h19
                by_cases branch32 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch32] at premise24
                  by_cases branch33 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch33] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h2 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch33)] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h1
                    omega
                · rw [min_eq_right (le_of_not_ge branch32)] at premise24
                  by_cases branch34 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch34] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h2 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch34)] at premise24
                    clear * - premise24 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h2 h1
                    omega
            · rw [max_eq_left (le_of_not_ge branch27)] at h12
              by_cases branch35 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch35] at h19
                by_cases branch36 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch36] at premise24
                  by_cases branch37 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch37] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch37)] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch36)] at premise24
                  by_cases branch38 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch38] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch38)] at premise24
                    clear * - premise24 premise23 branch0 h23 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch35)] at h19
                by_cases branch39 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch39] at premise24
                  by_cases branch40 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch40] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch40)] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h1
                    omega
                · rw [min_eq_right (le_of_not_ge branch39)] at premise24
                  by_cases branch41 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch41] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch41)] at premise24
                    clear * - premise24 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h1
                    omega
          · rw [max_eq_left (le_of_not_ge branch26)] at h8
            clear * - branch24 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
        · rw [ite_eq_right branch25] at h14
          by_cases branch42 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch42] at h8
            by_cases branch43 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch43] at h12
              by_cases branch44 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch44] at h19
                by_cases branch45 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch45] at premise24
                  by_cases branch46 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch46] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch46)] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch45)] at premise24
                  clear * - branch45 branch25 premise23 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
              · rw [min_eq_right (le_of_not_ge branch44)] at h19
                by_cases branch47 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch47] at premise24
                  by_cases branch48 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch48] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch48)] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch47)] at premise24
                  clear * - branch47 branch25 premise23 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
            · rw [max_eq_left (le_of_not_ge branch43)] at h12
              by_cases branch49 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch49] at h19
                by_cases branch50 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch50] at premise24
                  by_cases branch51 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch51] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch51)] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch50)] at premise24
                  by_cases branch52 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch52] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch52)] at premise24
                    clear * - branch25 premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch49)] at h19
                by_cases branch53 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch53] at premise24
                  by_cases branch54 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch54] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch54)] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch53)] at premise24
                  by_cases branch55 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch55] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch55)] at premise24
                    clear * - branch25 premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
          · rw [max_eq_left (le_of_not_ge branch42)] at h8
            clear * - branch24 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        clear * - branch24 branch23 h6 h5
        omega
    · clear h13
      by_cases branch56 : (m > 0)
      · have premise56 := h20 branch56
        clear h20
        by_cases branch57 : (g1 > 0)
        · rw [ite_eq_left branch57] at h14
          by_cases branch58 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch58] at h8
            clear * - branch56 branch23 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch58)] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
        · rw [ite_eq_right branch57] at h14
          by_cases branch59 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch59] at h8
            clear * - branch56 branch23 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch59)] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        by_cases branch60 : (g1 > 0)
        · rw [ite_eq_left branch60] at h14
          by_cases branch61 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch61] at h8
            clear * - branch61 branch56 h14 h10 h5 h3
            omega
          · rw [max_eq_left (le_of_not_ge branch61)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega
        · rw [ite_eq_right branch60] at h14
          by_cases branch62 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch62] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch62)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega

theorem high_4 (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : (g1 ≥ 0))
    (h10 : (o = ((2 * e2) + zz)))
    (h11 : ((zd > 0) → (zz = 0)))
    (h12 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h14 : (zz = (if (g1 > 0) then 1 else 0)))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h20 : ((m > 0) → (((a + 4) - (4 * m)) ≥ (min 3 (min ((3 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h21 : ((g1 % 4) = 0))
    (h22 : (charge ≥ 0))
    (h23 : (charge ≥ (g1 - 4)))
    (aSourceLo : 2*o≤ a+h)
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 0)) := by
  by_cases branch0 : (zd > 0)
  · have premise0 := h11 branch0
    clear h11
    by_cases branch1 : (ep > (th - m))
    · have premise1 := h13 branch1
      clear h13
      by_cases branch2 : (m > 0)
      · have premise2 := h20 branch2
        clear h20
        by_cases branch3 : (g1 > 0)
        · rw [ite_eq_left branch3] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch3] at h14
          by_cases branch4 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch4] at h8
            by_cases branch5 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch5] at h12
              by_cases branch6 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch6] at h19
                by_cases branch7 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch7] at premise2
                  by_cases branch8 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch8] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch8)] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch7)] at premise2
                  clear * - branch7 branch3 premise1 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
              · rw [min_eq_right (le_of_not_ge branch6)] at h19
                by_cases branch9 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch9] at premise2
                  by_cases branch10 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch10] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch10)] at premise2
                    clear * - premise2 branch2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch9)] at premise2
                  clear * - branch9 branch3 premise1 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h12
              by_cases branch11 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch11] at h19
                by_cases branch12 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch12] at premise2
                  by_cases branch13 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch13] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch13)] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch12)] at premise2
                  by_cases branch14 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch14] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch14)] at premise2
                    clear * - branch3 premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch11)] at h19
                by_cases branch15 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch15] at premise2
                  by_cases branch16 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch16] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch16)] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch15)] at premise2
                  by_cases branch17 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch17] at premise2
                    clear * - premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch17)] at premise2
                    clear * - branch3 premise2 premise1 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h8
            clear * - branch2 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        clear * - branch2 branch1 h6 h5
        omega
    · clear h13
      by_cases branch18 : (m > 0)
      · have premise18 := h20 branch18
        clear h20
        by_cases branch19 : (g1 > 0)
        · rw [ite_eq_left branch19] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch19] at h14
          by_cases branch20 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch20] at h8
            clear * - branch18 branch1 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch20)] at h8
            clear * - branch18 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        by_cases branch21 : (g1 > 0)
        · rw [ite_eq_left branch21] at h14
          clear * - premise0 h14
          omega
        · rw [ite_eq_right branch21] at h14
          by_cases branch22 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch22] at h8
            clear * - branch18 h22 h16 h15 h14 h10 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch22)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega
  · clear h11
    by_cases branch23 : (ep > (th - m))
    · have premise23 := h13 branch23
      clear h13
      by_cases branch24 : (m > 0)
      · have premise24 := h20 branch24
        clear h20
        by_cases branch25 : (g1 > 0)
        · rw [ite_eq_left branch25] at h14
          by_cases branch26 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch26] at h8
            by_cases branch27 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch27] at h12
              by_cases branch28 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch28] at h19
                by_cases branch29 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch29] at premise24
                  by_cases branch30 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch30] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch30)] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch29)] at premise24
                  by_cases branch31 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch31] at premise24
                    clear * - premise24 branch24 premise23 branch0 h22 h19 h17 h16 h12 h8 h7 h6 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch31)] at premise24
                    by_contra! negGoal
                    let signedDiv0 : ℤ := ((m + 1) / 2)
                    let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                    let signedDiv2 : ℤ := (g1 / 4)
                    have terminalCut1 : (-1:ℤ)*o ≤ (0:ℤ) := by
                      clear * - h1
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut2 : (-1:ℤ)*h ≤ (0:ℤ) := by
                      clear * - h2
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      clear * - h6
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                      clear * - h7
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h8
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut12 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut13 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut14 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                      clear * - h12
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut16 : (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut17 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut19 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut20 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut21 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                      clear * - h17
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut23 : (-1:ℤ)*g + (1:ℤ)*wp + (-1:ℤ)*zd ≤ (0:ℤ) := by
                      clear * - h19
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut24 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - h21
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut25 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - h21
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut26 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                      clear * - h22
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut27 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                      clear * - h23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut28 : (1:ℤ)*zd ≤ (0:ℤ) := by
                      clear * - branch0
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut30 : (-2:ℤ)*R + (-1:ℤ)*a + (-1:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - premise23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut31 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - premise23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut33 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - premise24
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut40 : (-1:ℤ)*a + (-1:ℤ)*h + (2:ℤ)*o ≤ (0:ℤ) := by
                      clear * - aSourceLo
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut44 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                      clear * - negGoal
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut46 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut47 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut49 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (1:ℤ) := by
                      clear * - terminalCut12 terminalCut16
                      omega
                    have terminalCut50 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (-1:ℤ) := by
                      clear * - terminalCut13 terminalCut17
                      omega
                    have terminalCut51 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                      clear * - terminalCut33 terminalCut17
                      omega
                    have terminalCut54 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                      clear * - terminalCut21 terminalCut14
                      omega
                    have terminalCut56 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                      clear * - terminalCut27 terminalCut25
                      omega
                    have terminalCut57 : (1:ℤ)*R + (1:ℤ)*m + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - terminalCut51 terminalCut24
                      omega
                    have terminalCut62 : (-2:ℤ)*ep + (1:ℤ)*m ≤ (0:ℤ) := by
                      clear * - terminalCut46 terminalCut8
                      omega
                    have terminalCut63 : (-1:ℤ)*e2 ≤ (0:ℤ) := by
                      clear * - terminalCut1 terminalCut49
                      omega
                    have terminalCut64 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (1:ℤ) := by
                      clear * - terminalCut3 terminalCut49
                      omega
                    have terminalCut65 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (-1:ℤ) := by
                      clear * - terminalCut4 terminalCut50
                      omega
                    have terminalCut66 : (-1:ℤ)*a + (4:ℤ)*e2 + (-1:ℤ)*h ≤ (-2:ℤ) := by
                      clear * - terminalCut40 terminalCut50
                      omega
                    have terminalCut69 : (2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*loss + (-2:ℤ)*m ≤ (-1:ℤ) := by
                      clear * - terminalCut10 terminalCut65
                      omega
                    have terminalCut71 : (-2:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*m ≤ (-1:ℤ) := by
                      clear * - terminalCut30 terminalCut65
                      omega
                    have terminalCut72 : (2:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*m ≤ (1:ℤ) := by
                      clear * - terminalCut31 terminalCut64
                      omega
                    have terminalCut75 : (-2:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*g + (1:ℤ)*h + (2:ℤ)*signedDiv1 ≤ (2:ℤ) := by
                      clear * - terminalCut47 terminalCut64
                      omega
                    have terminalCut77 : (-1:ℤ)*P + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut63 terminalCut20
                      omega
                    have terminalCut79 : (2:ℤ)*P + (2:ℤ)*g + (1:ℤ)*loss + (-2:ℤ)*m + (-4:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut69 terminalCut19
                      omega
                    have terminalCut81 : (2:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*g + (-1:ℤ)*m + (-4:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut71 terminalCut19
                      omega
                    have terminalCut82 : (-2:ℤ)*P + (2:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*g + (1:ℤ)*m + (4:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut72 terminalCut20
                      omega
                    have terminalCut85 : (4:ℤ)*P + (-1:ℤ)*a + (-1:ℤ)*h + (-8:ℤ)*wp ≤ (-2:ℤ) := by
                      clear * - terminalCut66 terminalCut19
                      omega
                    have terminalCut87 : (2:ℤ)*P + (1:ℤ)*charge + (2:ℤ)*k + (-2:ℤ)*loss + (-2:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut44 terminalCut19
                      omega
                    have terminalCut88 : (-2:ℤ)*P + (1:ℤ)*ep + (-2:ℤ)*g + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (4:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut75 terminalCut20
                      omega
                    have terminalCut92 : (-2:ℤ)*P + (4:ℤ)*R + (2:ℤ)*a + (-2:ℤ)*g + (1:ℤ)*loss + (4:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut79 terminalCut82
                      omega
                    have terminalCut94 : (2:ℤ)*P + (-1:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*g + (-4:ℤ)*signedDiv2 + (-4:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut57 terminalCut81
                      omega
                    have terminalCut98 : (2:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*a + (-2:ℤ)*ep + (2:ℤ)*g + (-4:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut62 terminalCut81
                      omega
                    have terminalCut103 : (1:ℤ)*P + (1:ℤ)*k + (-1:ℤ)*loss + (-1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut87 terminalCut26
                      omega
                    have terminalCut105 : (1:ℤ)*P + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (-1:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut87 terminalCut56
                      omega
                    have terminalCut108 : (1:ℤ)*P + (2:ℤ)*ep + (-1:ℤ)*loss + (-1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut103 terminalCut9
                      omega
                    have terminalCut109 : (1:ℤ)*P + (2:ℤ)*ep + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (-1:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut105 terminalCut9
                      omega
                    have terminalCut110 : (-4:ℤ)*P + (-2:ℤ)*R + (1:ℤ)*ep + (1:ℤ)*h + (4:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut88 terminalCut54
                      omega
                    have terminalCut111 : (-1:ℤ)*g + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut28 terminalCut23
                      omega
                    have terminalCut112 : (-1:ℤ)*P + (4:ℤ)*R + (2:ℤ)*a + (2:ℤ)*ep + (-2:ℤ)*g + (3:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut92 terminalCut108
                      omega
                    have terminalCut113 : (-1:ℤ)*P + (4:ℤ)*R + (2:ℤ)*a + (2:ℤ)*ep + (-2:ℤ)*g + (2:ℤ)*signedDiv2 + (3:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut92 terminalCut109
                      omega
                    have terminalCut117 : (-4:ℤ)*P + (-2:ℤ)*R + (1:ℤ)*ep + (4:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut110 terminalCut2
                      omega
                    have terminalCut119 : (-2:ℤ)*R + (-1:ℤ)*a + (1:ℤ)*ep + (-4:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut110 terminalCut85
                      omega
                    have terminalCut120 : (7:ℤ)*R + (3:ℤ)*a + (4:ℤ)*ep + (-2:ℤ)*g + (2:ℤ)*wp ≤ (3:ℤ) := by
                      clear * - terminalCut113 terminalCut94
                      omega
                    have terminalCut132 : (2:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*a + (-2:ℤ)*ep + (-2:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut98 terminalCut111
                      omega
                    have terminalCut133 : (1:ℤ)*P + (2:ℤ)*R + (1:ℤ)*a + (-1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut98 terminalCut112
                      omega
                    have terminalCut135 : (2:ℤ)*P + (5:ℤ)*R + (2:ℤ)*a + (2:ℤ)*ep + (-2:ℤ)*wp ≤ (2:ℤ) := by
                      clear * - terminalCut98 terminalCut120
                      omega
                    have terminalCut143 : (-2:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*a + (1:ℤ)*ep ≤ (0:ℤ) := by
                      clear * - terminalCut77 terminalCut119
                      omega
                    have terminalCut144 : (1:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*a + (-2:ℤ)*ep ≤ (-1:ℤ) := by
                      clear * - terminalCut77 terminalCut132
                      omega
                    have terminalCut145 : (1:ℤ)*P + (4:ℤ)*R + (2:ℤ)*a ≤ (-2:ℤ) := by
                      clear * - terminalCut77 terminalCut133
                      omega
                    have terminalCut169 : (8:ℤ)*R + (4:ℤ)*a + (5:ℤ)*ep ≤ (6:ℤ) := by
                      clear * - terminalCut117 terminalCut135
                      omega
                    have terminalCut181 : (-2:ℤ)*R + (-1:ℤ)*a + (-1:ℤ)*ep ≤ (-1:ℤ) := by
                      clear * - terminalCut144 terminalCut143
                      omega
                    have terminalCut188 : (6:ℤ)*R + (3:ℤ)*a + (1:ℤ)*ep ≤ (-4:ℤ) := by
                      clear * - terminalCut145 terminalCut143
                      omega
                    have terminalCut281 : (1:ℤ)*ep ≤ (2:ℤ) := by
                      clear * - terminalCut169 terminalCut181
                      omega
                    have terminalCut380 : (-1:ℤ)*ep ≤ (-4:ℤ) := by
                      clear * - terminalCut188 terminalCut181
                      omega
                    have terminalCut723 : (0:ℤ) ≤ (-2:ℤ) := by
                      clear * - terminalCut281 terminalCut380
                      omega
                    clear * - terminalCut723
                    omega
              · rw [min_eq_right (le_of_not_ge branch28)] at h19
                by_cases branch32 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch32] at premise24
                  by_cases branch33 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch33] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h2 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch33)] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h1
                    omega
                · rw [min_eq_right (le_of_not_ge branch32)] at premise24
                  by_cases branch34 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch34] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h2 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch34)] at premise24
                    clear * - premise24 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h2 h1
                    omega
            · rw [max_eq_left (le_of_not_ge branch27)] at h12
              by_cases branch35 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch35] at h19
                by_cases branch36 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch36] at premise24
                  by_cases branch37 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch37] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch37)] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch36)] at premise24
                  by_cases branch38 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch38] at premise24
                    clear * - premise24 premise23 branch0 h22 h19 h17 h16 h14 h12 h10 h8 h7 h6 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch38)] at premise24
                    by_contra! negGoal
                    let signedDiv0 : ℤ := ((m + 1) / 2)
                    let signedDiv1 : ℤ := ((0 + 1) / 2)
                    let signedDiv2 : ℤ := (g1 / 4)
                    have terminalCut0 : (-1:ℤ)*a ≤ (0:ℤ) := by
                      clear * - h0
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h3
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      clear * - h6
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                      clear * - h7
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - h8
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut12 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut13 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                      clear * - h10
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut14 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                      clear * - h12
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut16 : (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut17 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                      clear * - h14
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut19 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut20 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - h16
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut21 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                      clear * - h17
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut23 : (-1:ℤ)*g + (1:ℤ)*wp + (-1:ℤ)*zd ≤ (0:ℤ) := by
                      clear * - h19
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut24 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - h21
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut25 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - h21
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut26 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                      clear * - h22
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut27 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                      clear * - h23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut28 : (1:ℤ)*zd ≤ (0:ℤ) := by
                      clear * - branch0
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut31 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (0:ℤ) := by
                      clear * - premise23
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut33 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (1:ℤ) := by
                      clear * - premise24
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut40 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                      clear * - negGoal
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut42 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut43 : (1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                      try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                      omega
                    have terminalCut45 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (1:ℤ) := by
                      clear * - terminalCut12 terminalCut16
                      omega
                    have terminalCut46 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (-1:ℤ) := by
                      clear * - terminalCut13 terminalCut17
                      omega
                    have terminalCut47 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                      clear * - terminalCut33 terminalCut17
                      omega
                    have terminalCut50 : (1:ℤ)*pb ≤ (0:ℤ) := by
                      clear * - terminalCut14 terminalCut43
                      omega
                    have terminalCut52 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g ≤ (0:ℤ) := by
                      clear * - terminalCut21 terminalCut50
                      omega
                    have terminalCut54 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                      clear * - terminalCut27 terminalCut25
                      omega
                    have terminalCut55 : (1:ℤ)*R + (1:ℤ)*m + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                      clear * - terminalCut47 terminalCut24
                      omega
                    have terminalCut60 : (-2:ℤ)*ep + (1:ℤ)*m ≤ (0:ℤ) := by
                      clear * - terminalCut42 terminalCut8
                      omega
                    have terminalCut62 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (1:ℤ) := by
                      clear * - terminalCut3 terminalCut45
                      omega
                    have terminalCut63 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (-1:ℤ) := by
                      clear * - terminalCut4 terminalCut46
                      omega
                    have terminalCut65 : (2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*loss + (-2:ℤ)*m ≤ (-1:ℤ) := by
                      clear * - terminalCut10 terminalCut63
                      omega
                    have terminalCut68 : (2:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*m ≤ (1:ℤ) := by
                      clear * - terminalCut31 terminalCut62
                      omega
                    have terminalCut71 : (-1:ℤ)*R + (-1:ℤ)*e2 + (1:ℤ)*g + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut52 terminalCut19
                      omega
                    have terminalCut72 : (1:ℤ)*charge + (2:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut40 terminalCut20
                      omega
                    have terminalCut73 : (2:ℤ)*R + (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*m ≤ (1:ℤ) := by
                      clear * - terminalCut0 terminalCut68
                      omega
                    have terminalCut80 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut72 terminalCut26
                      omega
                    have terminalCut82 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut72 terminalCut54
                      omega
                    have terminalCut84 : (-1:ℤ)*g + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut28 terminalCut23
                      omega
                    have terminalCut86 : (1:ℤ)*e2 + (2:ℤ)*ep + (-1:ℤ)*loss + (1:ℤ)*wp ≤ (-1:ℤ) := by
                      clear * - terminalCut80 terminalCut9
                      omega
                    have terminalCut87 : (1:ℤ)*e2 + (2:ℤ)*ep + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut82 terminalCut9
                      omega
                    have terminalCut88 : (-4:ℤ)*e2 + (1:ℤ)*m + (-4:ℤ)*wp ≤ (1:ℤ) := by
                      clear * - terminalCut73 terminalCut71
                      omega
                    have terminalCut89 : (-1:ℤ)*e2 + (1:ℤ)*g + (1:ℤ)*m + (-4:ℤ)*signedDiv2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut55 terminalCut71
                      omega
                    have terminalCut94 : (3:ℤ)*e2 + (2:ℤ)*ep + (2:ℤ)*g + (-2:ℤ)*m + (1:ℤ)*wp ≤ (-2:ℤ) := by
                      clear * - terminalCut65 terminalCut86
                      omega
                    have terminalCut95 : (3:ℤ)*e2 + (2:ℤ)*ep + (2:ℤ)*g + (-2:ℤ)*m + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (0:ℤ) := by
                      clear * - terminalCut65 terminalCut87
                      omega
                    have terminalCut97 : (-4:ℤ)*e2 + (-4:ℤ)*g + (1:ℤ)*m ≤ (1:ℤ) := by
                      clear * - terminalCut84 terminalCut88
                      omega
                    have terminalCut103 : (8:ℤ)*e2 + (8:ℤ)*ep + (8:ℤ)*g + (-7:ℤ)*m ≤ (-7:ℤ) := by
                      clear * - terminalCut94 terminalCut88
                      omega
                    have terminalCut104 : (5:ℤ)*e2 + (4:ℤ)*ep + (5:ℤ)*g + (-3:ℤ)*m + (-4:ℤ)*signedDiv2 ≤ (-4:ℤ) := by
                      clear * - terminalCut94 terminalCut89
                      omega
                    have terminalCut110 : (8:ℤ)*e2 + (8:ℤ)*ep + (8:ℤ)*g + (-7:ℤ)*m + (8:ℤ)*signedDiv2 ≤ (1:ℤ) := by
                      clear * - terminalCut95 terminalCut88
                      omega
                    have terminalCut111 : (5:ℤ)*e2 + (4:ℤ)*ep + (5:ℤ)*g + (-3:ℤ)*m ≤ (0:ℤ) := by
                      clear * - terminalCut95 terminalCut89
                      omega
                    have terminalCut132 : (18:ℤ)*e2 + (16:ℤ)*ep + (18:ℤ)*g + (-13:ℤ)*m ≤ (-7:ℤ) := by
                      clear * - terminalCut110 terminalCut104
                      omega
                    have terminalCut141 : (-5:ℤ)*e2 + (2:ℤ)*ep + (-5:ℤ)*g ≤ (0:ℤ) := by
                      clear * - terminalCut97 terminalCut103
                      omega
                    have terminalCut142 : (-7:ℤ)*e2 + (4:ℤ)*ep + (-7:ℤ)*g ≤ (3:ℤ) := by
                      clear * - terminalCut97 terminalCut111
                      omega
                    have terminalCut163 : (4:ℤ)*e2 + (-3:ℤ)*ep + (4:ℤ)*g ≤ (-4:ℤ) := by
                      clear * - terminalCut60 terminalCut103
                      omega
                    have terminalCut178 : (9:ℤ)*e2 + (-5:ℤ)*ep + (9:ℤ)*g ≤ (-4:ℤ) := by
                      clear * - terminalCut60 terminalCut132
                      omega
                    have terminalCut216 : (-1:ℤ)*e2 + (-1:ℤ)*g ≤ (-2:ℤ) := by
                      clear * - terminalCut141 terminalCut163
                      omega
                    have terminalCut229 : (1:ℤ)*e2 + (1:ℤ)*g ≤ (-1:ℤ) := by
                      clear * - terminalCut142 terminalCut178
                      omega
                    have terminalCut403 : (0:ℤ) ≤ (-3:ℤ) := by
                      clear * - terminalCut229 terminalCut216
                      omega
                    clear * - terminalCut403
                    omega
              · rw [min_eq_right (le_of_not_ge branch35)] at h19
                by_cases branch39 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch39] at premise24
                  by_cases branch40 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch40] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch40)] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h1
                    omega
                · rw [min_eq_right (le_of_not_ge branch39)] at premise24
                  by_cases branch41 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch41] at premise24
                    clear * - branch25 premise24 premise23 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h3 h1 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch41)] at premise24
                    clear * - premise24 branch0 h22 h19 h18 h17 h14 h12 h10 h8 h7 h6 h5 h1
                    omega
          · rw [max_eq_left (le_of_not_ge branch26)] at h8
            clear * - branch24 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
        · rw [ite_eq_right branch25] at h14
          by_cases branch42 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch42] at h8
            by_cases branch43 : (0 ≤ (th - ep - h - 0))
            · rw [max_eq_right branch43] at h12
              by_cases branch44 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch44] at h19
                by_cases branch45 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch45] at premise24
                  by_cases branch46 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch46] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch46)] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch45)] at premise24
                  clear * - branch45 branch25 premise23 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
              · rw [min_eq_right (le_of_not_ge branch44)] at h19
                by_cases branch47 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch47] at premise24
                  by_cases branch48 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch48] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [min_eq_right (le_of_not_ge branch48)] at premise24
                    clear * - premise24 branch24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2
                    omega
                · rw [min_eq_right (le_of_not_ge branch47)] at premise24
                  clear * - branch47 branch25 premise23 h22 h17 h12 h10 h8 h7 h6 h5 h3
                  omega
            · rw [max_eq_left (le_of_not_ge branch43)] at h12
              by_cases branch49 : (wp ≤ (g1 + yd))
              · rw [min_eq_left branch49] at h19
                by_cases branch50 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch50] at premise24
                  by_cases branch51 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch51] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch51)] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch50)] at premise24
                  by_cases branch52 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch52] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch52)] at premise24
                    clear * - branch25 premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
              · rw [min_eq_right (le_of_not_ge branch49)] at h19
                by_cases branch53 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                · rw [min_eq_left branch53] at premise24
                  by_cases branch54 : (3 ≤ ((3 + h) - (2 * m)))
                  · rw [min_eq_left branch54] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch54)] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h2 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch53)] at premise24
                  by_cases branch55 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch55] at premise24
                    clear * - premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch55)] at premise24
                    clear * - branch25 premise24 premise23 h22 h17 h14 h12 h10 h8 h7 h6 h5 h3 h0
                    omega
          · rw [max_eq_left (le_of_not_ge branch42)] at h8
            clear * - branch24 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        clear * - branch24 branch23 h6 h5
        omega
    · clear h13
      by_cases branch56 : (m > 0)
      · have premise56 := h20 branch56
        clear h20
        by_cases branch57 : (g1 > 0)
        · rw [ite_eq_left branch57] at h14
          by_cases branch58 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch58] at h8
            clear * - branch56 branch23 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch58)] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
        · rw [ite_eq_right branch57] at h14
          by_cases branch59 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch59] at h8
            clear * - branch56 branch23 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch59)] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h1
            omega
      · clear h20
        by_cases branch60 : (g1 > 0)
        · rw [ite_eq_left branch60] at h14
          by_cases branch61 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch61] at h8
            clear * - branch61 branch56 h14 h10 h5 h3
            omega
          · rw [max_eq_left (le_of_not_ge branch61)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega
        · rw [ite_eq_right branch60] at h14
          by_cases branch62 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch62] at h8
            clear * - branch56 h22 h16 h15 h14 h10 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch62)] at h8
            clear * - h22 h16 h15 h14 h10 h8 h7 h6 h4 h1
            omega

theorem low_1 (o g a h yy m k P loss R th ep pb g1 zz e2 wp charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : (g1 ≥ 0))
    (h11 : (o = ((2 * e2) + zz)))
    (h12 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h14 : (yy = (if (g > 0) then 1 else 0)))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 1 - R - pb)))
    (h18 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((1 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h19 : ((g1 % 1) = 0))
    (h20 : (charge ≥ 0))
    (h21 : (charge ≥ (g1 - 1)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 10)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (m > 0)
    · have premise1 := h18 branch1
      clear h18
      by_cases branch2 : (g > 0)
      · rw [ite_eq_left branch2] at h14
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h8
          by_cases branch4 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch4] at h12
            by_cases branch5 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch5] at premise1
              by_cases branch6 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch6] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch6)] at premise1
                clear * - branch2 premise1 premise0 branch0 h20 h17 h14 h12 h11 h9 h8 h7 h6 h3 h2 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch5)] at premise1
              by_cases branch7 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch7] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch7)] at premise1
                clear * - branch2 premise1 h21 h17 h14 h12 h11 h9 h8 h7 h6 h5 h2 h1 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h12
            by_cases branch8 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch8] at premise1
              by_cases branch9 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch9] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch9)] at premise1
                clear * - branch4 branch2 premise1 branch0 h14 h6 h3 h2 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch8)] at premise1
              by_cases branch10 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch10] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch10)] at premise1
                clear * - branch2 premise1 h21 h17 h14 h12 h11 h9 h8 h7 h6 h5 h2 h1 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h8
          clear * - branch3 branch1 branch0 h6
          omega
      · rw [ite_eq_right branch2] at h14
        by_cases branch11 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch11] at h8
          by_cases branch12 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch12] at h12
            clear * - branch2 premise0 h20 h17 h14 h12 h11 h9 h8 h7 h6 h5 h3 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch12)] at h12
            by_cases branch13 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch13] at premise1
              by_cases branch14 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch14] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3
                omega
              · rw [min_eq_right (le_of_not_ge branch14)] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch13)] at premise1
              by_cases branch15 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch15] at premise1
                clear * - premise1 branch1 premise0 h21 h17 h12 h11 h10 h9 h8 h7 h6 h5 h3
                omega
              · rw [min_eq_right (le_of_not_ge branch15)] at premise1
                clear * - premise1 branch1 h21 h17 h12 h11 h9 h8 h7 h6 h5 h3
                omega
        · rw [max_eq_left (le_of_not_ge branch11)] at h8
          clear * - branch11 branch1 branch0 h6
          omega
    · clear h18
      clear * - branch1 branch0 h6 h5
      omega
  · clear h13
    by_cases branch16 : (m > 0)
    · have premise16 := h18 branch16
      clear h18
      by_cases branch17 : (g > 0)
      · rw [ite_eq_left branch17] at h14
        by_cases branch18 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch18] at h8
          clear * - branch16 branch0 h20 h16 h15 h14 h11 h9 h8 h7 h6 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch18)] at h8
          clear * - branch16 h20 h16 h15 h14 h11 h9 h8 h7 h6 h2 h1 h0
          omega
      · rw [ite_eq_right branch17] at h14
        by_cases branch19 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch19] at h8
          clear * - branch17 branch16 branch0 h20 h16 h15 h11 h9 h8 h7 h6 h3
          omega
        · rw [max_eq_left (le_of_not_ge branch19)] at h8
          clear * - branch19 branch17 branch16 h20 h16 h15 h11 h9 h8 h7 h6 h3
          omega
    · clear h18
      by_cases branch20 : (g > 0)
      · rw [ite_eq_left branch20] at h14
        by_cases branch21 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch21] at h8
          clear * - branch21 branch20 branch16 h14 h3 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch21)] at h8
          clear * - h20 h16 h15 h14 h11 h9 h8 h7 h6 h4 h2 h1 h0
          omega
      · rw [ite_eq_right branch20] at h14
        by_cases branch22 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch22] at h8
          clear * - branch16 h20 h16 h15 h14 h11 h9 h8 h7 h6 h5 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch22)] at h8
          clear * - branch22 branch20 h20 h16 h15 h11 h9 h8 h7 h6 h4 h3
          omega

theorem low_2 (o g a h yy m k P loss R th ep pb g1 zz e2 wp charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : (g1 ≥ 0))
    (h11 : (o = ((2 * e2) + zz)))
    (h12 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h14 : (yy = (if (g > 0) then 1 else 0)))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 1 - R - pb)))
    (h18 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((1 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h19 : ((g1 % 2) = 0))
    (h20 : (charge ≥ 0))
    (h21 : (charge ≥ (g1 - 2)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 10)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (m > 0)
    · have premise1 := h18 branch1
      clear h18
      by_cases branch2 : (g > 0)
      · rw [ite_eq_left branch2] at h14
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h8
          by_cases branch4 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch4] at h12
            by_cases branch5 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch5] at premise1
              by_cases branch6 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch6] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch6)] at premise1
                clear * - branch2 premise1 premise0 branch0 h20 h17 h14 h12 h11 h9 h8 h7 h6 h3 h2 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch5)] at premise1
              by_cases branch7 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch7] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch7)] at premise1
                clear * - branch2 premise1 h21 h17 h14 h12 h11 h9 h8 h7 h6 h5 h2 h1 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h12
            by_cases branch8 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch8] at premise1
              by_cases branch9 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch9] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch9)] at premise1
                clear * - branch4 branch2 premise1 branch0 h14 h6 h3 h2 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch8)] at premise1
              by_cases branch10 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch10] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch10)] at premise1
                clear * - branch4 branch2 premise1 h21 h17 h14 h12 h11 h9 h8 h7 h6 h5 h2 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h8
          clear * - branch3 branch1 branch0 h6
          omega
      · rw [ite_eq_right branch2] at h14
        by_cases branch11 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch11] at h8
          by_cases branch12 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch12] at h12
            clear * - branch2 premise0 h20 h17 h14 h12 h11 h9 h8 h7 h6 h5 h3 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch12)] at h12
            by_cases branch13 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch13] at premise1
              by_cases branch14 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch14] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3
                omega
              · rw [min_eq_right (le_of_not_ge branch14)] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch13)] at premise1
              by_cases branch15 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch15] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3
                omega
              · rw [min_eq_right (le_of_not_ge branch15)] at premise1
                clear * - premise1 premise0 h21 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch11)] at h8
          clear * - branch11 branch1 branch0 h6
          omega
    · clear h18
      clear * - branch1 branch0 h6 h5
      omega
  · clear h13
    by_cases branch16 : (m > 0)
    · have premise16 := h18 branch16
      clear h18
      by_cases branch17 : (g > 0)
      · rw [ite_eq_left branch17] at h14
        by_cases branch18 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch18] at h8
          clear * - branch16 branch0 h20 h16 h15 h14 h11 h9 h8 h7 h6 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch18)] at h8
          clear * - branch16 h20 h16 h15 h14 h11 h9 h8 h7 h6 h2 h1 h0
          omega
      · rw [ite_eq_right branch17] at h14
        by_cases branch19 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch19] at h8
          clear * - branch17 branch16 branch0 h20 h16 h15 h11 h9 h8 h7 h6 h3
          omega
        · rw [max_eq_left (le_of_not_ge branch19)] at h8
          clear * - branch19 branch17 branch16 h20 h16 h15 h11 h9 h8 h7 h6 h3
          omega
    · clear h18
      by_cases branch20 : (g > 0)
      · rw [ite_eq_left branch20] at h14
        by_cases branch21 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch21] at h8
          clear * - branch21 branch20 branch16 h14 h3 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch21)] at h8
          clear * - h20 h16 h15 h14 h11 h9 h8 h7 h6 h4 h2 h1 h0
          omega
      · rw [ite_eq_right branch20] at h14
        by_cases branch22 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch22] at h8
          clear * - branch16 h20 h16 h15 h14 h11 h9 h8 h7 h6 h5 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch22)] at h8
          clear * - branch22 branch20 h20 h16 h15 h11 h9 h8 h7 h6 h4 h3
          omega

theorem low_4 (o g a h yy m k P loss R th ep pb g1 zz e2 wp charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : (g1 ≥ 0))
    (h11 : (o = ((2 * e2) + zz)))
    (h12 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h14 : (yy = (if (g > 0) then 1 else 0)))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 1 - R - pb)))
    (h18 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((1 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h19 : ((g1 % 4) = 0))
    (h20 : (charge ≥ 0))
    (h21 : (charge ≥ (g1 - 4)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 10)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (m > 0)
    · have premise1 := h18 branch1
      clear h18
      by_cases branch2 : (g > 0)
      · rw [ite_eq_left branch2] at h14
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h8
          by_cases branch4 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch4] at h12
            by_cases branch5 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch5] at premise1
              by_cases branch6 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch6] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch6)] at premise1
                clear * - branch2 premise1 premise0 branch0 h20 h17 h14 h12 h11 h9 h8 h7 h6 h3 h2 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch5)] at premise1
              by_cases branch7 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch7] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch7)] at premise1
                rcases h9 with h9 | h9
                · by_contra! negGoal
                  let signedDiv0 : ℤ := ((m + 1) / 2)
                  let signedDiv1 : ℤ := (((th - ep - h - 1) + 1) / 2)
                  let signedDiv2 : ℤ := (g1 / 4)
                  have terminalCut1 : (-1:ℤ)*h ≤ (1:ℤ) := by
                    clear * - h1
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut2 : (1:ℤ)*a + (1:ℤ)*h + (-2:ℤ)*o + (-1:ℤ)*yy ≤ (0:ℤ) := by
                    clear * - h2
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut3 : (-1:ℤ)*a + (-1:ℤ)*h + (2:ℤ)*o + (1:ℤ)*yy ≤ (0:ℤ) := by
                    clear * - h2
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut4 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - h3
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut5 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - h3
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut7 : (1:ℤ)*m + (-2:ℤ)*th ≤ (0:ℤ) := by
                    clear * - h5
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut9 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                    clear * - h6
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut10 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (2:ℤ) := by
                    clear * - h7
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut11 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (2:ℤ) := by
                    clear * - h8
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut12 : (1:ℤ)*zz ≤ (0:ℤ) := by
                    clear * - h9
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut13 : (-1:ℤ)*zz ≤ (0:ℤ) := by
                    clear * - h9
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut15 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                    clear * - h11
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut16 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                    clear * - h11
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut17 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                    clear * - h12
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut19 : (1:ℤ)*yy ≤ (1:ℤ) := by
                    clear * - h14
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut20 : (-1:ℤ)*yy ≤ (-1:ℤ) := by
                    clear * - h14
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut22 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - h16
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut23 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - h16
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut24 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (1:ℤ) := by
                    clear * - h17
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut25 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                    clear * - h19
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut26 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                    clear * - h19
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut28 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                    clear * - h21
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut29 : (-1:ℤ)*ep + (-1:ℤ)*m + (1:ℤ)*th ≤ (-1:ℤ) := by
                    clear * - branch0
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut30 : (-2:ℤ)*R + (-1:ℤ)*a + (-1:ℤ)*m + (1:ℤ)*th ≤ (1:ℤ) := by
                    clear * - premise0
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut31 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (-1:ℤ) := by
                    clear * - premise0
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut33 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (-3:ℤ) := by
                    clear * - premise1
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut36 : (1:ℤ)*ep + (1:ℤ)*h + (-1:ℤ)*th ≤ (-1:ℤ) := by
                    clear * - branch4
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut39 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-11:ℤ) := by
                    clear * - negGoal
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut41 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut42 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (0:ℤ) := by
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut44 : (1:ℤ)*a + (1:ℤ)*h + (-2:ℤ)*o ≤ (1:ℤ) := by
                    clear * - terminalCut2 terminalCut19
                    omega
                  have terminalCut45 : (-1:ℤ)*a + (-1:ℤ)*h + (2:ℤ)*o ≤ (-1:ℤ) := by
                    clear * - terminalCut3 terminalCut20
                    omega
                  have terminalCut46 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (0:ℤ) := by
                    clear * - terminalCut15 terminalCut12
                    omega
                  have terminalCut47 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (0:ℤ) := by
                    clear * - terminalCut16 terminalCut13
                    omega
                  have terminalCut48 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (-1:ℤ) := by
                    clear * - terminalCut33 terminalCut13
                    omega
                  have terminalCut51 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*signedDiv1 ≤ (1:ℤ) := by
                    clear * - terminalCut24 terminalCut17
                    omega
                  have terminalCut53 : (-2:ℤ)*ep + (1:ℤ)*m ≤ (0:ℤ) := by
                    clear * - terminalCut41 terminalCut9
                    omega
                  have terminalCut55 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                    clear * - terminalCut28 terminalCut26
                    omega
                  have terminalCut56 : (1:ℤ)*R + (1:ℤ)*m + (-4:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                    clear * - terminalCut48 terminalCut25
                    omega
                  have terminalCut59 : (1:ℤ)*a + (-4:ℤ)*e2 + (1:ℤ)*h ≤ (1:ℤ) := by
                    clear * - terminalCut44 terminalCut46
                    omega
                  have terminalCut60 : (-1:ℤ)*a + (4:ℤ)*e2 + (-1:ℤ)*h ≤ (-1:ℤ) := by
                    clear * - terminalCut45 terminalCut47
                    omega
                  have terminalCut61 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - terminalCut4 terminalCut46
                    omega
                  have terminalCut62 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - terminalCut5 terminalCut47
                    omega
                  have terminalCut63 : (-1:ℤ)*R + (-1:ℤ)*e2 + (1:ℤ)*g + (-1:ℤ)*signedDiv1 + (-2:ℤ)*wp ≤ (1:ℤ) := by
                    clear * - terminalCut51 terminalCut22
                    omega
                  have terminalCut64 : (1:ℤ)*charge + (2:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (-11:ℤ) := by
                    clear * - terminalCut39 terminalCut23
                    omega
                  have terminalCut66 : (-2:ℤ)*R + (-4:ℤ)*e2 + (1:ℤ)*h + (-1:ℤ)*m + (1:ℤ)*th ≤ (2:ℤ) := by
                    clear * - terminalCut30 terminalCut59
                    omega
                  have terminalCut67 : (2:ℤ)*R + (4:ℤ)*e2 + (-1:ℤ)*h + (1:ℤ)*m + (-1:ℤ)*th ≤ (-2:ℤ) := by
                    clear * - terminalCut31 terminalCut60
                    omega
                  have terminalCut70 : (-4:ℤ)*e2 + (-4:ℤ)*g + (1:ℤ)*m ≤ (0:ℤ) := by
                    clear * - terminalCut7 terminalCut61
                    omega
                  have terminalCut71 : (2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*loss + (-2:ℤ)*m ≤ (2:ℤ) := by
                    clear * - terminalCut11 terminalCut62
                    omega
                  have terminalCut72 : (2:ℤ)*e2 + (-1:ℤ)*ep + (2:ℤ)*g + (-1:ℤ)*m ≤ (-1:ℤ) := by
                    clear * - terminalCut29 terminalCut62
                    omega
                  have terminalCut73 : (-2:ℤ)*R + (-2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*h + (-1:ℤ)*m ≤ (2:ℤ) := by
                    clear * - terminalCut66 terminalCut62
                    omega
                  have terminalCut74 : (2:ℤ)*R + (2:ℤ)*e2 + (-2:ℤ)*g + (-1:ℤ)*h + (1:ℤ)*m ≤ (-2:ℤ) := by
                    clear * - terminalCut67 terminalCut61
                    omega
                  have terminalCut76 : (-2:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*g + (1:ℤ)*h ≤ (-1:ℤ) := by
                    clear * - terminalCut36 terminalCut61
                    omega
                  have terminalCut77 : (-2:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*g + (1:ℤ)*h + (2:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                    clear * - terminalCut42 terminalCut61
                    omega
                  have terminalCut80 : (-2:ℤ)*R + (-2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*m ≤ (3:ℤ) := by
                    clear * - terminalCut1 terminalCut73
                    omega
                  have terminalCut81 : (2:ℤ)*R + (1:ℤ)*ep + (-4:ℤ)*g + (1:ℤ)*m ≤ (-3:ℤ) := by
                    clear * - terminalCut76 terminalCut74
                    omega
                  have terminalCut84 : (2:ℤ)*R + (1:ℤ)*ep + (-4:ℤ)*g + (1:ℤ)*m + (2:ℤ)*signedDiv1 ≤ (-2:ℤ) := by
                    clear * - terminalCut77 terminalCut74
                    omega
                  have terminalCut91 : (-1:ℤ)*R + (-3:ℤ)*e2 + (-1:ℤ)*g ≤ (1:ℤ) := by
                    clear * - terminalCut70 terminalCut80
                    omega
                  have terminalCut92 : (1:ℤ)*R + (1:ℤ)*e2 + (-1:ℤ)*g + (1:ℤ)*signedDiv1 ≤ (-2:ℤ) := by
                    clear * - terminalCut84 terminalCut72
                    omega
                  have terminalCut95 : (-1:ℤ)*R + (-1:ℤ)*e2 + (-1:ℤ)*ep + (1:ℤ)*g ≤ (1:ℤ) := by
                    clear * - terminalCut53 terminalCut80
                    omega
                  have terminalCut97 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (-4:ℤ) := by
                    clear * - terminalCut64 terminalCut55
                    omega
                  have terminalCut98 : (-1:ℤ)*wp ≤ (-1:ℤ) := by
                    clear * - terminalCut92 terminalCut63
                    omega
                  have terminalCut102 : (-2:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*g + (1:ℤ)*m + (-4:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - terminalCut84 terminalCut63
                    omega
                  have terminalCut105 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 ≤ (-5:ℤ) := by
                    clear * - terminalCut97 terminalCut98
                    omega
                  have terminalCut106 : (2:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*g + (4:ℤ)*k + (-4:ℤ)*loss + (1:ℤ)*m + (8:ℤ)*signedDiv2 ≤ (-16:ℤ) := by
                    clear * - terminalCut97 terminalCut102
                    omega
                  have terminalCut109 : (3:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*k + (-2:ℤ)*m + (2:ℤ)*signedDiv2 ≤ (-3:ℤ) := by
                    clear * - terminalCut71 terminalCut105
                    omega
                  have terminalCut110 : (10:ℤ)*e2 + (1:ℤ)*ep + (6:ℤ)*g + (4:ℤ)*k + (-7:ℤ)*m + (8:ℤ)*signedDiv2 ≤ (-8:ℤ) := by
                    clear * - terminalCut71 terminalCut106
                    omega
                  have terminalCut113 : (3:ℤ)*e2 + (2:ℤ)*ep + (2:ℤ)*g + (-2:ℤ)*m + (2:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                    clear * - terminalCut109 terminalCut10
                    omega
                  have terminalCut114 : (10:ℤ)*e2 + (9:ℤ)*ep + (6:ℤ)*g + (-7:ℤ)*m + (8:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                    clear * - terminalCut110 terminalCut10
                    omega
                  have terminalCut115 : (1:ℤ)*R + (6:ℤ)*e2 + (4:ℤ)*ep + (4:ℤ)*g + (-3:ℤ)*m ≤ (-3:ℤ) := by
                    clear * - terminalCut113 terminalCut56
                    omega
                  have terminalCut123 : (2:ℤ)*R + (10:ℤ)*e2 + (9:ℤ)*ep + (6:ℤ)*g + (-5:ℤ)*m ≤ (-2:ℤ) := by
                    clear * - terminalCut114 terminalCut56
                    omega
                  have terminalCut134 : (-2:ℤ)*e2 + (-1:ℤ)*ep + (-2:ℤ)*g + (1:ℤ)*m ≤ (-1:ℤ) := by
                    clear * - terminalCut81 terminalCut95
                    omega
                  have terminalCut136 : (3:ℤ)*e2 + (4:ℤ)*ep + (3:ℤ)*g + (-3:ℤ)*m ≤ (-2:ℤ) := by
                    clear * - terminalCut115 terminalCut91
                    omega
                  have terminalCut143 : (4:ℤ)*e2 + (9:ℤ)*ep + (4:ℤ)*g + (-5:ℤ)*m ≤ (0:ℤ) := by
                    clear * - terminalCut123 terminalCut91
                    omega
                  have terminalCut179 : (3:ℤ)*e2 + (-2:ℤ)*ep + (3:ℤ)*g ≤ (-2:ℤ) := by
                    clear * - terminalCut53 terminalCut136
                    omega
                  have terminalCut283 : (-3:ℤ)*e2 + (2:ℤ)*ep + (-3:ℤ)*g ≤ (-3:ℤ) := by
                    clear * - terminalCut134 terminalCut143
                    omega
                  have terminalCut1408 : (0:ℤ) ≤ (-5:ℤ) := by
                    clear * - terminalCut179 terminalCut283
                    omega
                  clear * - terminalCut1408
                  omega
                · by_contra! negGoal
                  let signedDiv0 : ℤ := ((m + 1) / 2)
                  let signedDiv1 : ℤ := (((th - ep - h - 1) + 1) / 2)
                  let signedDiv2 : ℤ := (g1 / 4)
                  have terminalCut0 : (-1:ℤ)*a ≤ (0:ℤ) := by
                    clear * - h0
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut1 : (-1:ℤ)*h ≤ (1:ℤ) := by
                    clear * - h1
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut2 : (1:ℤ)*a + (1:ℤ)*h + (-2:ℤ)*o + (-1:ℤ)*yy ≤ (0:ℤ) := by
                    clear * - h2
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut3 : (-1:ℤ)*a + (-1:ℤ)*h + (2:ℤ)*o + (1:ℤ)*yy ≤ (0:ℤ) := by
                    clear * - h2
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut4 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - h3
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut5 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - h3
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut7 : (1:ℤ)*m + (-2:ℤ)*th ≤ (0:ℤ) := by
                    clear * - h5
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut8 : (1:ℤ)*ep + (-1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                    clear * - h6
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut9 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                    clear * - h6
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut10 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (2:ℤ) := by
                    clear * - h7
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut11 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (2:ℤ) := by
                    clear * - h8
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut12 : (1:ℤ)*zz ≤ (1:ℤ) := by
                    clear * - h9
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut13 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                    clear * - h9
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut15 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                    clear * - h11
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut16 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                    clear * - h11
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut17 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                    clear * - h12
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut19 : (1:ℤ)*yy ≤ (1:ℤ) := by
                    clear * - h14
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut20 : (-1:ℤ)*yy ≤ (-1:ℤ) := by
                    clear * - h14
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut22 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - h16
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut23 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - h16
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut24 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (1:ℤ) := by
                    clear * - h17
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut25 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                    clear * - h19
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut26 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                    clear * - h19
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut27 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                    clear * - h20
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut28 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                    clear * - h21
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut29 : (-1:ℤ)*ep + (-1:ℤ)*m + (1:ℤ)*th ≤ (-1:ℤ) := by
                    clear * - branch0
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut30 : (-2:ℤ)*R + (-1:ℤ)*a + (-1:ℤ)*m + (1:ℤ)*th ≤ (1:ℤ) := by
                    clear * - premise0
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut31 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (-1:ℤ) := by
                    clear * - premise0
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut33 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (-3:ℤ) := by
                    clear * - premise1
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut37 : (4:ℤ)*R + (1:ℤ)*a + (-4:ℤ)*g1 + (-1:ℤ)*h + (2:ℤ)*m + (1:ℤ)*zz ≤ (-3:ℤ) := by
                    clear * - branch5
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut39 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-11:ℤ) := by
                    clear * - negGoal
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut41 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut42 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (0:ℤ) := by
                    try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                    omega
                  have terminalCut44 : (1:ℤ)*a + (1:ℤ)*h + (-2:ℤ)*o ≤ (1:ℤ) := by
                    clear * - terminalCut2 terminalCut19
                    omega
                  have terminalCut45 : (-1:ℤ)*a + (-1:ℤ)*h + (2:ℤ)*o ≤ (-1:ℤ) := by
                    clear * - terminalCut3 terminalCut20
                    omega
                  have terminalCut46 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (1:ℤ) := by
                    clear * - terminalCut15 terminalCut12
                    omega
                  have terminalCut47 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (-1:ℤ) := by
                    clear * - terminalCut16 terminalCut13
                    omega
                  have terminalCut48 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (-1:ℤ) := by
                    clear * - terminalCut33 terminalCut13
                    omega
                  have terminalCut49 : (4:ℤ)*R + (1:ℤ)*a + (-4:ℤ)*g1 + (-1:ℤ)*h + (2:ℤ)*m ≤ (-4:ℤ) := by
                    clear * - terminalCut37 terminalCut13
                    omega
                  have terminalCut51 : (1:ℤ)*a + (-4:ℤ)*e2 + (1:ℤ)*h ≤ (3:ℤ) := by
                    clear * - terminalCut44 terminalCut46
                    omega
                  have terminalCut52 : (-1:ℤ)*a + (4:ℤ)*e2 + (-1:ℤ)*h ≤ (-3:ℤ) := by
                    clear * - terminalCut45 terminalCut47
                    omega
                  have terminalCut53 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (1:ℤ) := by
                    clear * - terminalCut4 terminalCut46
                    omega
                  have terminalCut54 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (-1:ℤ) := by
                    clear * - terminalCut5 terminalCut47
                    omega
                  have terminalCut55 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*pb + (-1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - terminalCut42 terminalCut17
                    omega
                  have terminalCut57 : (-1:ℤ)*k + (2:ℤ)*signedDiv0 ≤ (2:ℤ) := by
                    clear * - terminalCut10 terminalCut9
                    omega
                  have terminalCut58 : (-1:ℤ)*m + (-1:ℤ)*signedDiv0 + (1:ℤ)*th ≤ (-1:ℤ) := by
                    clear * - terminalCut29 terminalCut8
                    omega
                  have terminalCut60 : (1:ℤ)*h + (2:ℤ)*pb + (1:ℤ)*signedDiv0 + (-1:ℤ)*th ≤ (0:ℤ) := by
                    clear * - terminalCut55 terminalCut9
                    omega
                  have terminalCut63 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                    clear * - terminalCut28 terminalCut26
                    omega
                  have terminalCut64 : (1:ℤ)*R + (1:ℤ)*m + (-4:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                    clear * - terminalCut48 terminalCut25
                    omega
                  have terminalCut65 : (4:ℤ)*R + (1:ℤ)*a + (-1:ℤ)*h + (2:ℤ)*m + (-16:ℤ)*signedDiv2 ≤ (-4:ℤ) := by
                    clear * - terminalCut49 terminalCut25
                    omega
                  have terminalCut67 : (-4:ℤ)*P + (1:ℤ)*a + (1:ℤ)*h + (8:ℤ)*wp ≤ (3:ℤ) := by
                    clear * - terminalCut51 terminalCut23
                    omega
                  have terminalCut68 : (4:ℤ)*P + (-1:ℤ)*a + (-1:ℤ)*h + (-8:ℤ)*wp ≤ (-3:ℤ) := by
                    clear * - terminalCut52 terminalCut22
                    omega
                  have terminalCut69 : (-2:ℤ)*P + (-2:ℤ)*g + (1:ℤ)*th + (4:ℤ)*wp ≤ (1:ℤ) := by
                    clear * - terminalCut53 terminalCut23
                    omega
                  have terminalCut70 : (2:ℤ)*P + (2:ℤ)*g + (-1:ℤ)*th + (-4:ℤ)*wp ≤ (-1:ℤ) := by
                    clear * - terminalCut54 terminalCut22
                    omega
                  have terminalCut71 : (2:ℤ)*P + (1:ℤ)*charge + (2:ℤ)*k + (-2:ℤ)*loss + (-2:ℤ)*wp ≤ (-11:ℤ) := by
                    clear * - terminalCut39 terminalCut22
                    omega
                  have terminalCut72 : (-4:ℤ)*P + (-4:ℤ)*g + (1:ℤ)*m + (8:ℤ)*wp ≤ (2:ℤ) := by
                    clear * - terminalCut7 terminalCut69
                    omega
                  have terminalCut73 : (2:ℤ)*P + (2:ℤ)*g + (1:ℤ)*loss + (-2:ℤ)*m + (-4:ℤ)*wp ≤ (1:ℤ) := by
                    clear * - terminalCut11 terminalCut70
                    omega
                  have terminalCut74 : (2:ℤ)*P + (2:ℤ)*g + (-1:ℤ)*m + (-1:ℤ)*signedDiv0 + (-4:ℤ)*wp ≤ (-2:ℤ) := by
                    clear * - terminalCut58 terminalCut70
                    omega
                  have terminalCut75 : (2:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*a + (2:ℤ)*g + (-1:ℤ)*m + (-4:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - terminalCut30 terminalCut70
                    omega
                  have terminalCut76 : (-2:ℤ)*P + (2:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*g + (1:ℤ)*m + (4:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - terminalCut31 terminalCut69
                    omega
                  have terminalCut79 : (-2:ℤ)*P + (-2:ℤ)*g + (1:ℤ)*h + (2:ℤ)*pb + (1:ℤ)*signedDiv0 + (4:ℤ)*wp ≤ (1:ℤ) := by
                    clear * - terminalCut60 terminalCut69
                    omega
                  have terminalCut81 : (-4:ℤ)*P + (1:ℤ)*h + (8:ℤ)*wp ≤ (3:ℤ) := by
                    clear * - terminalCut0 terminalCut67
                    omega
                  have terminalCut82 : (-2:ℤ)*P + (-2:ℤ)*R + (2:ℤ)*g + (1:ℤ)*h + (-1:ℤ)*m + (4:ℤ)*wp ≤ (3:ℤ) := by
                    clear * - terminalCut75 terminalCut67
                    omega
                  have terminalCut83 : (2:ℤ)*P + (2:ℤ)*R + (-2:ℤ)*g + (-1:ℤ)*h + (1:ℤ)*m + (-4:ℤ)*wp ≤ (-3:ℤ) := by
                    clear * - terminalCut76 terminalCut68
                    omega
                  have terminalCut84 : (2:ℤ)*P + (2:ℤ)*R + (-1:ℤ)*h + (1:ℤ)*m + (-8:ℤ)*signedDiv2 + (-4:ℤ)*wp ≤ (-4:ℤ) := by
                    clear * - terminalCut65 terminalCut68
                    omega
                  have terminalCut87 : (-6:ℤ)*P + (-2:ℤ)*R + (-2:ℤ)*g + (1:ℤ)*h + (12:ℤ)*wp ≤ (5:ℤ) := by
                    clear * - terminalCut72 terminalCut82
                    omega
                  have terminalCut88 : (6:ℤ)*P + (4:ℤ)*R + (-2:ℤ)*g + (-2:ℤ)*h + (1:ℤ)*loss + (-12:ℤ)*wp ≤ (-5:ℤ) := by
                    clear * - terminalCut73 terminalCut83
                    omega
                  have terminalCut89 : (4:ℤ)*P + (2:ℤ)*R + (-1:ℤ)*h + (-1:ℤ)*signedDiv0 + (-8:ℤ)*wp ≤ (-5:ℤ) := by
                    clear * - terminalCut74 terminalCut83
                    omega
                  have terminalCut90 : (-2:ℤ)*P + (-1:ℤ)*R + (2:ℤ)*g + (1:ℤ)*h + (-4:ℤ)*signedDiv2 + (4:ℤ)*wp ≤ (2:ℤ) := by
                    clear * - terminalCut64 terminalCut82
                    omega
                  have terminalCut92 : (1:ℤ)*g + (-4:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                    clear * - terminalCut84 terminalCut82
                    omega
                  have terminalCut94 : (-2:ℤ)*P + (-2:ℤ)*R + (2:ℤ)*g + (1:ℤ)*h + (-2:ℤ)*signedDiv0 + (4:ℤ)*wp ≤ (3:ℤ) := by
                    clear * - terminalCut41 terminalCut82
                    omega
                  have terminalCut95 : (2:ℤ)*P + (1:ℤ)*charge + (-2:ℤ)*loss + (4:ℤ)*signedDiv0 + (-2:ℤ)*wp ≤ (-7:ℤ) := by
                    clear * - terminalCut71 terminalCut57
                    omega
                  have terminalCut96 : (14:ℤ)*P + (8:ℤ)*R + (1:ℤ)*charge + (-4:ℤ)*g + (-4:ℤ)*h + (4:ℤ)*signedDiv0 + (-26:ℤ)*wp ≤ (-17:ℤ) := by
                    clear * - terminalCut88 terminalCut95
                    omega
                  have terminalCut97 : (7:ℤ)*P + (4:ℤ)*R + (-2:ℤ)*g + (-2:ℤ)*h + (2:ℤ)*signedDiv0 + (-13:ℤ)*wp ≤ (-9:ℤ) := by
                    clear * - terminalCut96 terminalCut27
                    omega
                  have terminalCut98 : (7:ℤ)*P + (4:ℤ)*R + (-2:ℤ)*g + (-2:ℤ)*h + (2:ℤ)*signedDiv0 + (2:ℤ)*signedDiv2 + (-13:ℤ)*wp ≤ (-7:ℤ) := by
                    clear * - terminalCut96 terminalCut63
                    omega
                  have terminalCut99 : (12:ℤ)*P + (7:ℤ)*R + (-2:ℤ)*g + (-3:ℤ)*h + (4:ℤ)*signedDiv0 + (-22:ℤ)*wp ≤ (-12:ℤ) := by
                    clear * - terminalCut98 terminalCut90
                    omega
                  have terminalCut100 : (14:ℤ)*P + (8:ℤ)*R + (-3:ℤ)*g + (-4:ℤ)*h + (4:ℤ)*signedDiv0 + (-26:ℤ)*wp ≤ (-15:ℤ) := by
                    clear * - terminalCut98 terminalCut92
                    omega
                  have terminalCut102 : (-4:ℤ)*P + (-2:ℤ)*R + (1:ℤ)*h + (1:ℤ)*signedDiv0 + (4:ℤ)*wp ≤ (3:ℤ) := by
                    clear * - terminalCut79 terminalCut24
                    omega
                  have terminalCut107 : (2:ℤ)*P + (2:ℤ)*g + (-3:ℤ)*signedDiv0 + (-4:ℤ)*wp ≤ (-2:ℤ) := by
                    clear * - terminalCut89 terminalCut94
                    omega
                  have terminalCut113 : (-5:ℤ)*P + (-6:ℤ)*g + (2:ℤ)*signedDiv0 + (11:ℤ)*wp ≤ (1:ℤ) := by
                    clear * - terminalCut97 terminalCut87
                    omega
                  have terminalCut114 : (3:ℤ)*P + (2:ℤ)*g + (-2:ℤ)*signedDiv0 + (-5:ℤ)*wp ≤ (-3:ℤ) := by
                    clear * - terminalCut97 terminalCut94
                    omega
                  have terminalCut117 : (10:ℤ)*P + (10:ℤ)*g + (1:ℤ)*h + (-6:ℤ)*signedDiv0 + (-16:ℤ)*wp ≤ (-3:ℤ) := by
                    clear * - terminalCut99 terminalCut94
                    omega
                  have terminalCut118 : (-4:ℤ)*P + (-4:ℤ)*g + (1:ℤ)*h + (15:ℤ)*signedDiv0 + (-16:ℤ)*wp ≤ (-3:ℤ) := by
                    clear * - terminalCut99 terminalCut102
                    omega
                  have terminalCut120 : (6:ℤ)*P + (5:ℤ)*g + (-4:ℤ)*signedDiv0 + (-10:ℤ)*wp ≤ (-3:ℤ) := by
                    clear * - terminalCut100 terminalCut94
                    omega
                  have terminalCut125 : (-1:ℤ)*P + (2:ℤ)*wp ≤ (1:ℤ) := by
                    clear * - terminalCut81 terminalCut1
                    omega
                  have terminalCut127 : (5:ℤ)*P + (5:ℤ)*g + (-3:ℤ)*signedDiv0 + (-8:ℤ)*wp ≤ (-1:ℤ) := by
                    clear * - terminalCut117 terminalCut1
                    omega
                  have terminalCut128 : (-4:ℤ)*P + (-4:ℤ)*g + (15:ℤ)*signedDiv0 + (-16:ℤ)*wp ≤ (-2:ℤ) := by
                    clear * - terminalCut118 terminalCut1
                    omega
                  have terminalCut138 : (2:ℤ)*g + (-3:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                    clear * - terminalCut107 terminalCut125
                    omega
                  have terminalCut163 : (2:ℤ)*g + (-2:ℤ)*signedDiv0 + (1:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - terminalCut114 terminalCut125
                    omega
                  have terminalCut179 : (-2:ℤ)*g + (37:ℤ)*signedDiv0 + (-68:ℤ)*wp ≤ (-12:ℤ) := by
                    clear * - terminalCut120 terminalCut128
                    omega
                  have terminalCut188 : (-1:ℤ)*g + (-1:ℤ)*signedDiv0 + (3:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - terminalCut127 terminalCut113
                    omega
                  have terminalCut192 : (5:ℤ)*g + (-3:ℤ)*signedDiv0 + (2:ℤ)*wp ≤ (4:ℤ) := by
                    clear * - terminalCut127 terminalCut125
                    omega
                  have terminalCut193 : (9:ℤ)*signedDiv0 + (-16:ℤ)*wp ≤ (-2:ℤ) := by
                    clear * - terminalCut127 terminalCut128
                    omega
                  have terminalCut243 : (1:ℤ)*signedDiv0 + (-2:ℤ)*wp ≤ (-1:ℤ) := by
                    clear * - terminalCut138 terminalCut179
                    omega
                  have terminalCut328 : (-4:ℤ)*signedDiv0 + (7:ℤ)*wp ≤ (0:ℤ) := by
                    clear * - terminalCut163 terminalCut188
                    omega
                  have terminalCut422 : (-8:ℤ)*signedDiv0 + (17:ℤ)*wp ≤ (4:ℤ) := by
                    clear * - terminalCut192 terminalCut188
                    omega
                  have terminalCut482 : (-1:ℤ)*wp ≤ (-8:ℤ) := by
                    clear * - terminalCut193 terminalCut328
                    omega
                  have terminalCut484 : (1:ℤ)*wp ≤ (-4:ℤ) := by
                    clear * - terminalCut243 terminalCut422
                    omega
                  have terminalCut485 : (0:ℤ) ≤ (-12:ℤ) := by
                    clear * - terminalCut484 terminalCut482
                    omega
                  clear * - terminalCut485
                  omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h12
            by_cases branch8 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch8] at premise1
              by_cases branch9 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch9] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch9)] at premise1
                clear * - branch4 branch2 premise1 branch0 h14 h6 h3 h2 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch8)] at premise1
              by_cases branch10 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch10] at premise1
                clear * - branch2 premise1 branch1 branch0 h14 h6 h3 h2 h1
                omega
              · rw [min_eq_right (le_of_not_ge branch10)] at premise1
                clear * - premise1 premise0 h21 h20 h19 h17 h16 h12 h11 h9 h8 h7 h6 h5 h3 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h8
          clear * - branch3 branch1 branch0 h6
          omega
      · rw [ite_eq_right branch2] at h14
        by_cases branch11 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch11] at h8
          by_cases branch12 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch12] at h12
            clear * - branch2 premise0 h20 h17 h14 h12 h11 h9 h8 h7 h6 h5 h3 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch12)] at h12
            by_cases branch13 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch13] at premise1
              by_cases branch14 : (0 ≤ ((1 + h) - (2 * m)))
              · rw [min_eq_left branch14] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3
                omega
              · rw [min_eq_right (le_of_not_ge branch14)] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3 h1
                omega
            · rw [min_eq_right (le_of_not_ge branch13)] at premise1
              by_cases branch15 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
              · rw [min_eq_left branch15] at premise1
                clear * - premise1 branch1 premise0 h20 h17 h12 h11 h9 h8 h7 h6 h5 h3
                omega
              · rw [min_eq_right (le_of_not_ge branch15)] at premise1
                clear * - premise1 premise0 h21 h20 h19 h17 h16 h12 h11 h9 h8 h7 h6 h5 h3 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch11)] at h8
          clear * - branch11 branch1 branch0 h6
          omega
    · clear h18
      clear * - branch1 branch0 h6 h5
      omega
  · clear h13
    by_cases branch16 : (m > 0)
    · have premise16 := h18 branch16
      clear h18
      by_cases branch17 : (g > 0)
      · rw [ite_eq_left branch17] at h14
        by_cases branch18 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch18] at h8
          clear * - branch16 branch0 h20 h16 h15 h14 h11 h9 h8 h7 h6 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch18)] at h8
          clear * - branch16 h20 h16 h15 h14 h11 h9 h8 h7 h6 h2 h1 h0
          omega
      · rw [ite_eq_right branch17] at h14
        by_cases branch19 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch19] at h8
          clear * - branch17 branch16 branch0 h20 h16 h15 h11 h9 h8 h7 h6 h3
          omega
        · rw [max_eq_left (le_of_not_ge branch19)] at h8
          clear * - branch19 branch17 branch16 h20 h16 h15 h11 h9 h8 h7 h6 h3
          omega
    · clear h18
      by_cases branch20 : (g > 0)
      · rw [ite_eq_left branch20] at h14
        by_cases branch21 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch21] at h8
          clear * - branch21 branch20 branch16 h14 h3 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch21)] at h8
          clear * - h20 h16 h15 h14 h11 h9 h8 h7 h6 h4 h2 h1 h0
          omega
      · rw [ite_eq_right branch20] at h14
        by_cases branch22 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch22] at h8
          clear * - branch16 h20 h16 h15 h14 h11 h9 h8 h7 h6 h5 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch22)] at h8
          clear * - branch22 branch20 h20 h16 h15 h11 h9 h8 h7 h6 h4 h3
          omega

theorem exterior_1 (o g a h m k P loss R T th ep pb g1 zz e2 wp Pi zd yd charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : (g1 ≥ 0))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : (o = ((2 * e2) + zz)))
    (h13 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h14 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h20 : (Pi = (max a (max (4 * m) (((2 * m) + a) - h)))))
    (h21 : (((4 * R) ≠ (0 + (4 * T))) → (((4 * R) ≥ (-Pi)) ∧ ((0 + (4 * T)) ≥ (-Pi)))))
    (h22 : ((zd + R) = (g1 + T)))
    (h23 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((0 + h) - (2 * m)) (a + 0 + zz + (4 * (R - g1))))))))
    (h24 : ((g1 % 1) = 0))
    (h25 : (charge ≥ 0))
    (h26 : (charge ≥ (g1 - 1)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h14 branch0
    clear h14
    by_cases branch1 : ((4 * R) ≠ (0 + (4 * T)))
    · obtain ⟨premise1_0,premise1_1⟩ := h21 branch1
      clear h21
      by_cases branch2 : (m > 0)
      · have premise2 := h23 branch2
        clear h23
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h8
          by_cases branch4 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch4] at h13
            by_cases branch5 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch5] at h19
              by_cases branch6 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch6] at h20
                clear * - branch6 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h20
                by_cases branch7 : (a ≤ (4 * m))
                · rw [max_eq_right branch7] at h20
                  by_cases branch8 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch8] at premise2
                    by_cases branch9 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch9] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch9)] at premise2
                      clear * - branch6 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch8)] at premise2
                    by_cases branch10 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch10] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch10)] at premise2
                      clear * - premise2 premise1_1 premise1_0 premise0 h26 h25 h22 h20 h17 h13 h12 h11 h8 h7 h6 h5 h3 h2 h0
                      omega
                · rw [max_eq_left (le_of_not_ge branch7)] at h20
                  clear * - branch7 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
            · rw [min_eq_right (le_of_not_ge branch5)] at h19
              by_cases branch11 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch11] at h20
                clear * - branch11 branch5 premise0 h25 h18 h17 h16 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2 h1
                omega
              · rw [max_eq_left (le_of_not_ge branch11)] at h20
                by_cases branch12 : (a ≤ (4 * m))
                · rw [max_eq_right branch12] at h20
                  by_cases branch13 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch13] at premise2
                    by_cases branch14 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch14] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch14)] at premise2
                      clear * - branch11 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch13)] at premise2
                    by_cases branch15 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch15] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch15)] at premise2
                      clear * - branch5 premise2 premise1_1 premise1_0 h25 h22 h20 h19 h18 h17 h16 h13 h12 h11 h8 h7 h6 h5 h3 h2 h1
                      omega
                · rw [max_eq_left (le_of_not_ge branch12)] at h20
                  clear * - branch12 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h13
            by_cases branch16 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch16] at h19
              by_cases branch17 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch17] at h20
                clear * - branch17 branch4 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch17)] at h20
                by_cases branch18 : (a ≤ (4 * m))
                · rw [max_eq_right branch18] at h20
                  by_cases branch19 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch19] at premise2
                    by_cases branch20 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch20] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch20)] at premise2
                      clear * - branch17 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch19)] at premise2
                    by_cases branch21 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch21] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch21)] at premise2
                      clear * - premise2 premise1_0 premise0 h26 h25 h20 h19 h17 h16 h13 h12 h11 h8 h7 h6 h5 h3 h0
                      omega
                · rw [max_eq_left (le_of_not_ge branch18)] at h20
                  clear * - branch18 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
            · rw [min_eq_right (le_of_not_ge branch16)] at h19
              by_cases branch22 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch22] at h20
                clear * - branch22 branch4 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch22)] at h20
                by_cases branch23 : (a ≤ (4 * m))
                · rw [max_eq_right branch23] at h20
                  by_cases branch24 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch24] at premise2
                    by_cases branch25 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch25] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch25)] at premise2
                      clear * - branch22 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch24)] at premise2
                    by_cases branch26 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch26] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch26)] at premise2
                      clear * - premise2 branch2 premise1_1 premise1_0 h25 h22 h20 h19 h18 h17 h13 h12 h11 h8 h7 h6 h5 h3 h1
                      omega
                · rw [max_eq_left (le_of_not_ge branch23)] at h20
                  clear * - branch23 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h8
          clear * - branch3 branch2 branch0 h6
          omega
      · clear h23
        clear * - branch2 branch0 h6 h5
        omega
    · clear h21
      by_cases branch27 : (m > 0)
      · have premise27 := h23 branch27
        clear h23
        by_cases branch28 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch28] at h8
          by_cases branch29 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch29] at h13
            by_cases branch30 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch30] at h19
              by_cases branch31 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch31] at h20
                clear * - branch31 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch31)] at h20
                by_cases branch32 : (a ≤ (4 * m))
                · rw [max_eq_right branch32] at h20
                  by_cases branch33 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch33] at premise27
                    by_cases branch34 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch34] at premise27
                      clear * - branch31 branch29 premise27 branch27 branch0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch34)] at premise27
                      clear * - branch31 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch33)] at premise27
                    clear * - branch33 branch1 premise0 h25 h22 h17 h13 h12 h11 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch32)] at h20
                  clear * - branch32 branch31 branch29 branch27 branch0
                  omega
            · rw [min_eq_right (le_of_not_ge branch30)] at h19
              by_cases branch35 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch35] at h20
                clear * - branch35 branch30 premise0 h25 h18 h17 h16 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2 h1
                omega
              · rw [max_eq_left (le_of_not_ge branch35)] at h20
                by_cases branch36 : (a ≤ (4 * m))
                · rw [max_eq_right branch36] at h20
                  by_cases branch37 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch37] at premise27
                    by_cases branch38 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch38] at premise27
                      clear * - branch35 branch29 premise27 branch27 branch0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch38)] at premise27
                      clear * - branch35 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch37)] at premise27
                    clear * - branch37 branch1 premise0 h25 h22 h17 h13 h12 h11 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch36)] at h20
                  clear * - branch36 branch35 branch29 branch27 branch0
                  omega
          · rw [max_eq_left (le_of_not_ge branch29)] at h13
            by_cases branch39 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch39] at h19
              by_cases branch40 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch40] at h20
                clear * - branch40 branch29 branch27 branch1 premise0 h26 h22 h19 h17 h16 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch40)] at h20
                by_cases branch41 : (a ≤ (4 * m))
                · rw [max_eq_right branch41] at h20
                  by_cases branch42 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch42] at premise27
                    by_cases branch43 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch43] at premise27
                      clear * - branch42 branch40 premise27 branch27 branch1 premise0 branch0 h22 h19 h17 h16 h13 h12 h6 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch43)] at premise27
                      clear * - branch40 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch42)] at premise27
                    by_cases branch44 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch44] at premise27
                      clear * - branch44 premise27 branch27 branch1 premise0 branch0 h22 h19 h17 h16 h13 h12 h6 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch44)] at premise27
                      clear * - premise27 branch27 branch1 h25 h22 h19 h17 h16 h13 h12 h11 h8 h7 h6 h5 h3
                      omega
                · rw [max_eq_left (le_of_not_ge branch41)] at h20
                  clear * - branch41 branch27 branch1 premise0 h26 h22 h19 h17 h16 h13 h12 h9 h8 h7 h6 h5 h3
                  omega
            · rw [min_eq_right (le_of_not_ge branch39)] at h19
              by_cases branch45 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch45] at h20
                clear * - branch45 branch29 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch45)] at h20
                by_cases branch46 : (a ≤ (4 * m))
                · rw [max_eq_right branch46] at h20
                  by_cases branch47 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch47] at premise27
                    by_cases branch48 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch48] at premise27
                      clear * - branch47 branch45 premise27 branch27 premise0 branch0 h10 h9 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch48)] at premise27
                      clear * - branch45 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch47)] at premise27
                    by_cases branch49 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch49] at premise27
                      clear * - premise27 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch49)] at premise27
                      clear * - branch49 premise27 branch1 premise0 h25 h22 h17 h13 h12 h11 h9 h8 h7 h6 h5 h3
                      omega
                · rw [max_eq_left (le_of_not_ge branch46)] at h20
                  clear * - branch46 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                  omega
        · rw [max_eq_left (le_of_not_ge branch28)] at h8
          clear * - branch28 branch27 branch0 h6
          omega
      · clear h23
        clear * - branch27 branch0 h6 h5
        omega
  · clear h14
    by_cases branch50 : ((4 * R) ≠ (0 + (4 * T)))
    · obtain ⟨premise50_0,premise50_1⟩ := h21 branch50
      clear h21
      by_cases branch51 : (m > 0)
      · have premise51 := h23 branch51
        clear h23
        by_cases branch52 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch52] at h8
          clear * - branch51 branch0 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch52)] at h8
          clear * - branch51 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
      · clear h23
        by_cases branch53 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch53] at h8
          clear * - branch51 h25 h16 h15 h12 h9 h8 h7 h6 h5 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch53)] at h8
          clear * - h25 h16 h15 h12 h9 h8 h7 h6 h4 h1
          omega
    · clear h21
      by_cases branch54 : (m > 0)
      · have premise54 := h23 branch54
        clear h23
        by_cases branch55 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch55] at h8
          clear * - branch54 branch0 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch55)] at h8
          clear * - branch54 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
      · clear h23
        by_cases branch56 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch56] at h8
          clear * - branch54 h25 h16 h15 h12 h9 h8 h7 h6 h5 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch56)] at h8
          clear * - h25 h16 h15 h12 h9 h8 h7 h6 h4 h1
          omega

theorem exterior_2 (o g a h m k P loss R T th ep pb g1 zz e2 wp Pi zd yd charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : (g1 ≥ 0))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : (o = ((2 * e2) + zz)))
    (h13 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h14 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h20 : (Pi = (max a (max (4 * m) (((2 * m) + a) - h)))))
    (h21 : (((4 * R) ≠ (0 + (4 * T))) → (((4 * R) ≥ (-Pi)) ∧ ((0 + (4 * T)) ≥ (-Pi)))))
    (h22 : ((zd + R) = (g1 + T)))
    (h23 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((0 + h) - (2 * m)) (a + 0 + zz + (4 * (R - g1))))))))
    (h24 : ((g1 % 2) = 0))
    (h25 : (charge ≥ 0))
    (h26 : (charge ≥ (g1 - 2)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h14 branch0
    clear h14
    by_cases branch1 : ((4 * R) ≠ (0 + (4 * T)))
    · obtain ⟨premise1_0,premise1_1⟩ := h21 branch1
      clear h21
      by_cases branch2 : (m > 0)
      · have premise2 := h23 branch2
        clear h23
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h8
          by_cases branch4 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch4] at h13
            by_cases branch5 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch5] at h19
              by_cases branch6 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch6] at h20
                clear * - branch6 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h20
                by_cases branch7 : (a ≤ (4 * m))
                · rw [max_eq_right branch7] at h20
                  by_cases branch8 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch8] at premise2
                    by_cases branch9 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch9] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch9)] at premise2
                      clear * - branch6 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch8)] at premise2
                    by_cases branch10 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch10] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch10)] at premise2
                      clear * - premise2 premise0 h26 h25 h24 h17 h16 h13 h12 h9 h8 h7 h6 h5 h3 h2 h0
                      omega
                · rw [max_eq_left (le_of_not_ge branch7)] at h20
                  clear * - branch7 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
            · rw [min_eq_right (le_of_not_ge branch5)] at h19
              by_cases branch11 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch11] at h20
                clear * - branch11 branch5 premise0 h25 h18 h17 h16 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2 h1
                omega
              · rw [max_eq_left (le_of_not_ge branch11)] at h20
                by_cases branch12 : (a ≤ (4 * m))
                · rw [max_eq_right branch12] at h20
                  by_cases branch13 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch13] at premise2
                    by_cases branch14 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch14] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch14)] at premise2
                      clear * - branch11 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch13)] at premise2
                    by_cases branch15 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch15] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch15)] at premise2
                      clear * - branch5 premise2 premise1_1 premise1_0 h25 h22 h20 h19 h18 h17 h16 h13 h12 h11 h8 h7 h6 h5 h3 h2 h1
                      omega
                · rw [max_eq_left (le_of_not_ge branch12)] at h20
                  clear * - branch12 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h13
            by_cases branch16 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch16] at h19
              by_cases branch17 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch17] at h20
                clear * - branch17 branch4 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch17)] at h20
                by_cases branch18 : (a ≤ (4 * m))
                · rw [max_eq_right branch18] at h20
                  by_cases branch19 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch19] at premise2
                    by_cases branch20 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch20] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch20)] at premise2
                      clear * - branch17 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch19)] at premise2
                    by_cases branch21 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch21] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch21)] at premise2
                      clear * - premise2 premise0 h26 h25 h24 h17 h16 h13 h12 h9 h8 h7 h6 h5 h3 h0
                      omega
                · rw [max_eq_left (le_of_not_ge branch18)] at h20
                  clear * - branch18 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
            · rw [min_eq_right (le_of_not_ge branch16)] at h19
              by_cases branch22 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch22] at h20
                clear * - branch22 branch4 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch22)] at h20
                by_cases branch23 : (a ≤ (4 * m))
                · rw [max_eq_right branch23] at h20
                  by_cases branch24 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch24] at premise2
                    by_cases branch25 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch25] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch25)] at premise2
                      clear * - branch22 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch24)] at premise2
                    by_cases branch26 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch26] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch26)] at premise2
                      clear * - premise2 branch2 premise1_1 premise1_0 h25 h22 h20 h19 h18 h17 h13 h12 h11 h8 h7 h6 h5 h3 h1
                      omega
                · rw [max_eq_left (le_of_not_ge branch23)] at h20
                  clear * - branch23 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h8
          clear * - branch3 branch2 branch0 h6
          omega
      · clear h23
        clear * - branch2 branch0 h6 h5
        omega
    · clear h21
      by_cases branch27 : (m > 0)
      · have premise27 := h23 branch27
        clear h23
        by_cases branch28 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch28] at h8
          by_cases branch29 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch29] at h13
            by_cases branch30 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch30] at h19
              by_cases branch31 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch31] at h20
                clear * - branch31 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch31)] at h20
                by_cases branch32 : (a ≤ (4 * m))
                · rw [max_eq_right branch32] at h20
                  by_cases branch33 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch33] at premise27
                    by_cases branch34 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch34] at premise27
                      clear * - branch31 branch29 premise27 branch27 branch0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch34)] at premise27
                      clear * - branch31 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch33)] at premise27
                    clear * - branch33 branch1 premise0 h25 h22 h17 h13 h12 h11 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch32)] at h20
                  clear * - branch32 branch31 branch29 branch27 branch0
                  omega
            · rw [min_eq_right (le_of_not_ge branch30)] at h19
              by_cases branch35 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch35] at h20
                clear * - branch35 branch30 premise0 h25 h18 h17 h16 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2 h1
                omega
              · rw [max_eq_left (le_of_not_ge branch35)] at h20
                by_cases branch36 : (a ≤ (4 * m))
                · rw [max_eq_right branch36] at h20
                  by_cases branch37 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch37] at premise27
                    by_cases branch38 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch38] at premise27
                      clear * - branch35 branch29 premise27 branch27 branch0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch38)] at premise27
                      clear * - branch35 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch37)] at premise27
                    clear * - branch37 branch1 premise0 h25 h22 h17 h13 h12 h11 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch36)] at h20
                  clear * - branch36 branch35 branch29 branch27 branch0
                  omega
          · rw [max_eq_left (le_of_not_ge branch29)] at h13
            by_cases branch39 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch39] at h19
              by_cases branch40 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch40] at h20
                clear * - branch40 branch29 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch40)] at h20
                by_cases branch41 : (a ≤ (4 * m))
                · rw [max_eq_right branch41] at h20
                  by_cases branch42 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch42] at premise27
                    by_cases branch43 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch43] at premise27
                      clear * - branch42 branch40 premise27 branch27 branch1 premise0 branch0 h22 h19 h17 h16 h13 h12 h6 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch43)] at premise27
                      clear * - branch40 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch42)] at premise27
                    by_cases branch44 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch44] at premise27
                      clear * - branch44 premise27 branch27 branch1 premise0 branch0 h22 h19 h17 h16 h13 h12 h6 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch44)] at premise27
                      clear * - premise27 branch27 branch1 h25 h22 h19 h17 h16 h13 h12 h11 h8 h7 h6 h5 h3
                      omega
                · rw [max_eq_left (le_of_not_ge branch41)] at h20
                  clear * - branch41 branch27 branch1 premise0 h26 h22 h19 h17 h16 h13 h12 h9 h8 h7 h6 h5 h3
                  omega
            · rw [min_eq_right (le_of_not_ge branch39)] at h19
              by_cases branch45 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch45] at h20
                clear * - branch45 branch29 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch45)] at h20
                by_cases branch46 : (a ≤ (4 * m))
                · rw [max_eq_right branch46] at h20
                  by_cases branch47 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch47] at premise27
                    by_cases branch48 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch48] at premise27
                      clear * - branch47 branch45 premise27 branch27 premise0 branch0 h10 h9 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch48)] at premise27
                      clear * - branch45 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch47)] at premise27
                    by_cases branch49 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch49] at premise27
                      clear * - premise27 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch49)] at premise27
                      clear * - branch49 premise27 branch1 premise0 h25 h22 h17 h13 h12 h11 h9 h8 h7 h6 h5 h3
                      omega
                · rw [max_eq_left (le_of_not_ge branch46)] at h20
                  clear * - branch46 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                  omega
        · rw [max_eq_left (le_of_not_ge branch28)] at h8
          clear * - branch28 branch27 branch0 h6
          omega
      · clear h23
        clear * - branch27 branch0 h6 h5
        omega
  · clear h14
    by_cases branch50 : ((4 * R) ≠ (0 + (4 * T)))
    · obtain ⟨premise50_0,premise50_1⟩ := h21 branch50
      clear h21
      by_cases branch51 : (m > 0)
      · have premise51 := h23 branch51
        clear h23
        by_cases branch52 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch52] at h8
          clear * - branch51 branch0 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch52)] at h8
          clear * - branch51 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
      · clear h23
        by_cases branch53 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch53] at h8
          clear * - branch51 h25 h16 h15 h12 h9 h8 h7 h6 h5 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch53)] at h8
          clear * - h25 h16 h15 h12 h9 h8 h7 h6 h4 h1
          omega
    · clear h21
      by_cases branch54 : (m > 0)
      · have premise54 := h23 branch54
        clear h23
        by_cases branch55 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch55] at h8
          clear * - branch54 branch0 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch55)] at h8
          clear * - branch54 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
      · clear h23
        by_cases branch56 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch56] at h8
          clear * - branch54 h25 h16 h15 h12 h9 h8 h7 h6 h5 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch56)] at h8
          clear * - h25 h16 h15 h12 h9 h8 h7 h6 h4 h1
          omega

theorem exterior_4 (o g a h m k P loss R T th ep pb g1 zz e2 wp Pi zd yd charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : (g1 ≥ 0))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : (o = ((2 * e2) + zz)))
    (h13 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h14 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h20 : (Pi = (max a (max (4 * m) (((2 * m) + a) - h)))))
    (h21 : (((4 * R) ≠ (0 + (4 * T))) → (((4 * R) ≥ (-Pi)) ∧ ((0 + (4 * T)) ≥ (-Pi)))))
    (h22 : ((zd + R) = (g1 + T)))
    (h23 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((0 + h) - (2 * m)) (a + 0 + zz + (4 * (R - g1))))))))
    (h24 : ((g1 % 4) = 0))
    (h25 : (charge ≥ 0))
    (h26 : (charge ≥ (g1 - 4)))
    : ((2 * loss) ≤ ((2 * k) + P + e2 + charge + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h14 branch0
    clear h14
    by_cases branch1 : ((4 * R) ≠ (0 + (4 * T)))
    · obtain ⟨premise1_0,premise1_1⟩ := h21 branch1
      clear h21
      by_cases branch2 : (m > 0)
      · have premise2 := h23 branch2
        clear h23
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h8
          by_cases branch4 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch4] at h13
            by_cases branch5 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch5] at h19
              by_cases branch6 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch6] at h20
                clear * - branch6 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h20
                by_cases branch7 : (a ≤ (4 * m))
                · rw [max_eq_right branch7] at h20
                  by_cases branch8 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch8] at premise2
                    by_cases branch9 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch9] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch9)] at premise2
                      clear * - branch6 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch8)] at premise2
                    by_cases branch10 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch10] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch10)] at premise2
                      rcases h11 with h11 | h11
                      · by_contra! negGoal
                        let signedDiv0 : ℤ := ((m + 1) / 2)
                        let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                        let signedDiv2 : ℤ := (g1 / 4)
                        have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                          clear * - h3
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut6 : (1:ℤ)*m + (-2:ℤ)*th ≤ (0:ℤ) := by
                          clear * - h5
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                          clear * - h6
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                          clear * - h7
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                          clear * - h8
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut12 : (1:ℤ)*g1 ≤ (0:ℤ) := by
                          clear * - h11
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut13 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                          clear * - h12
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut15 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                          clear * - h13
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut18 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                          clear * - h16
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut19 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                          clear * - h16
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut20 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                          clear * - h17
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut29 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                          clear * - h25
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut32 : (-2:ℤ)*R + (-1:ℤ)*a + (-1:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                          clear * - premise0
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut43 : (4:ℤ)*R + (1:ℤ)*a + (-4:ℤ)*g1 + (-1:ℤ)*h + (2:ℤ)*m + (1:ℤ)*zz ≤ (-1:ℤ) := by
                          clear * - branch8
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut45 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                          clear * - negGoal
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut47 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut48 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                          try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                          omega
                        have terminalCut52 : (-2:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*o + (-2:ℤ)*pb + (1:ℤ)*th ≤ (0:ℤ) := by
                          clear * - terminalCut20 terminalCut3
                          omega
                        have terminalCut54 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (4:ℤ)*ep + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                          clear * - terminalCut45 terminalCut9
                          omega
                        have terminalCut55 : (1:ℤ)*P + (1:ℤ)*e2 + (4:ℤ)*ep + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                          clear * - terminalCut54 terminalCut29
                          omega
                        have terminalCut59 : (-2:ℤ)*P + (-2:ℤ)*R + (-2:ℤ)*e2 + (-2:ℤ)*pb + (1:ℤ)*th + (-1:ℤ)*zz ≤ (0:ℤ) := by
                          clear * - terminalCut13 terminalCut52
                          omega
                        have terminalCut60 : (1:ℤ)*P + (1:ℤ)*e2 + (4:ℤ)*ep + (-4:ℤ)*m + (2:ℤ)*th ≤ (-1:ℤ) := by
                          clear * - terminalCut10 terminalCut55
                          omega
                        have terminalCut63 : (-4:ℤ)*P + (-2:ℤ)*R + (-2:ℤ)*pb + (1:ℤ)*th + (4:ℤ)*wp + (-1:ℤ)*zz ≤ (0:ℤ) := by
                          clear * - terminalCut19 terminalCut59
                          omega
                        have terminalCut64 : (1:ℤ)*P + (2:ℤ)*ep + (-2:ℤ)*m + (1:ℤ)*th + (-1:ℤ)*wp ≤ (-1:ℤ) := by
                          clear * - terminalCut60 terminalCut18
                          omega
                        have terminalCut70 : (-4:ℤ)*P + (-2:ℤ)*R + (-2:ℤ)*signedDiv1 + (1:ℤ)*th + (4:ℤ)*wp + (-1:ℤ)*zz ≤ (0:ℤ) := by
                          clear * - terminalCut15 terminalCut63
                          omega
                        have terminalCut73 : (-2:ℤ)*ep + (1:ℤ)*m ≤ (0:ℤ) := by
                          clear * - terminalCut8 terminalCut47
                          omega
                        have terminalCut76 : (-2:ℤ)*R + (8:ℤ)*ep + (-8:ℤ)*m + (-2:ℤ)*signedDiv1 + (5:ℤ)*th + (-1:ℤ)*zz ≤ (-4:ℤ) := by
                          clear * - terminalCut64 terminalCut70
                          omega
                        have terminalCut84 : (-2:ℤ)*R + (9:ℤ)*ep + (1:ℤ)*h + (-8:ℤ)*m + (4:ℤ)*th + (-1:ℤ)*zz ≤ (-3:ℤ) := by
                          clear * - terminalCut48 terminalCut76
                          omega
                        have terminalCut93 : (2:ℤ)*R + (-4:ℤ)*g1 + (-1:ℤ)*h + (1:ℤ)*m + (1:ℤ)*th + (1:ℤ)*zz ≤ (-1:ℤ) := by
                          clear * - terminalCut43 terminalCut32
                          omega
                        have terminalCut104 : (-4:ℤ)*R + (2:ℤ)*h + (-7:ℤ)*m + (8:ℤ)*th + (-2:ℤ)*zz ≤ (-6:ℤ) := by
                          clear * - terminalCut84 terminalCut73
                          omega
                        have terminalCut113 : (2:ℤ)*R + (-1:ℤ)*h + (1:ℤ)*m + (1:ℤ)*th + (1:ℤ)*zz ≤ (-1:ℤ) := by
                          clear * - terminalCut12 terminalCut93
                          omega
                        have terminalCut207 : (-1:ℤ)*m + (2:ℤ)*th ≤ (-2:ℤ) := by
                          clear * - terminalCut113 terminalCut104
                          omega
                        have terminalCut567 : (0:ℤ) ≤ (-2:ℤ) := by
                          clear * - terminalCut6 terminalCut207
                          omega
                        clear * - terminalCut567
                        omega
                      · rcases h9 with h9 | h9
                        · have split_par0 : (((m + 1) % 2) = 0) ∨ (((m + 1) % 2) = 1) := by omega
                          rcases split_par0 with par0 | par0
                          · by_contra! negGoal
                            let signedDiv0 : ℤ := ((m + 1) / 2)
                            let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                            let signedDiv2 : ℤ := (g1 / 4)
                            have terminalCut2 : (-1:ℤ)*h ≤ (0:ℤ) := by
                              clear * - h2
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                              clear * - h3
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                              clear * - h3
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut6 : (1:ℤ)*m + (-2:ℤ)*th ≤ (0:ℤ) := by
                              clear * - h5
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                              clear * - h6
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                              clear * - h7
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                              clear * - h8
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut11 : (1:ℤ)*zz ≤ (0:ℤ) := by
                              clear * - h9
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut12 : (-1:ℤ)*zz ≤ (0:ℤ) := by
                              clear * - h9
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut16 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                              clear * - h12
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut17 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                              clear * - h12
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut18 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                              clear * - h13
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut21 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                              clear * - h16
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut22 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                              clear * - h16
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut23 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                              clear * - h17
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut30 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                              clear * - h24
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut31 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                              clear * - h24
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut33 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                              clear * - h26
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut39 : (-1:ℤ)*m ≤ (-1:ℤ) := by
                              clear * - branch2
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut40 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                              clear * - premise2
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut48 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (-1:ℤ) := by
                              clear * - par0
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut49 : (-1:ℤ)*m + (2:ℤ)*signedDiv0 ≤ (1:ℤ) := by
                              clear * - par0
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut50 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                              clear * - negGoal
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut51 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                              try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                              omega
                            have terminalCut56 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (0:ℤ) := by
                              clear * - terminalCut16 terminalCut11
                              omega
                            have terminalCut57 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (0:ℤ) := by
                              clear * - terminalCut17 terminalCut12
                              omega
                            have terminalCut58 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                              clear * - terminalCut40 terminalCut12
                              omega
                            have terminalCut61 : (-1:ℤ)*signedDiv0 ≤ (-1:ℤ) := by
                              clear * - terminalCut39 terminalCut48
                              omega
                            have terminalCut62 : (1:ℤ)*signedDiv0 + (-1:ℤ)*th ≤ (0:ℤ) := by
                              clear * - terminalCut6 terminalCut49
                              omega
                            have terminalCut63 : (1:ℤ)*loss + (-4:ℤ)*signedDiv0 + (1:ℤ)*th ≤ (-2:ℤ) := by
                              clear * - terminalCut10 terminalCut48
                              omega
                            have terminalCut69 : (1:ℤ)*R + (-1:ℤ)*g1 + (2:ℤ)*signedDiv0 ≤ (1:ℤ) := by
                              clear * - terminalCut58 terminalCut49
                              omega
                            have terminalCut75 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (0:ℤ) := by
                              clear * - terminalCut3 terminalCut56
                              omega
                            have terminalCut76 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (0:ℤ) := by
                              clear * - terminalCut4 terminalCut57
                              omega
                            have terminalCut77 : (-1:ℤ)*k + (2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                              clear * - terminalCut9 terminalCut8
                              omega
                            have terminalCut80 : (1:ℤ)*h + (1:ℤ)*signedDiv0 + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                              clear * - terminalCut51 terminalCut8
                              omega
                            have terminalCut82 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                              clear * - terminalCut23 terminalCut18
                              omega
                            have terminalCut88 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                              clear * - terminalCut33 terminalCut31
                              omega
                            have terminalCut89 : (1:ℤ)*R + (2:ℤ)*signedDiv0 + (-4:ℤ)*signedDiv2 ≤ (1:ℤ) := by
                              clear * - terminalCut69 terminalCut30
                              omega
                            have terminalCut94 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                              clear * - terminalCut62 terminalCut75
                              omega
                            have terminalCut95 : (2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*loss + (-4:ℤ)*signedDiv0 ≤ (-2:ℤ) := by
                              clear * - terminalCut63 terminalCut76
                              omega
                            have terminalCut101 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*h + (1:ℤ)*signedDiv0 + (2:ℤ)*signedDiv1 ≤ (1:ℤ) := by
                              clear * - terminalCut80 terminalCut75
                              omega
                            have terminalCut103 : (-1:ℤ)*R + (-1:ℤ)*e2 + (1:ℤ)*g + (-1:ℤ)*signedDiv1 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                              clear * - terminalCut82 terminalCut21
                              omega
                            have terminalCut104 : (1:ℤ)*charge + (2:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (-1:ℤ) := by
                              clear * - terminalCut50 terminalCut22
                              omega
                            have terminalCut105 : (-1:ℤ)*e2 + (1:ℤ)*g + (2:ℤ)*signedDiv0 + (-1:ℤ)*signedDiv1 + (-4:ℤ)*signedDiv2 + (-2:ℤ)*wp ≤ (1:ℤ) := by
                              clear * - terminalCut103 terminalCut89
                              omega
                            have terminalCut112 : (-1:ℤ)*e2 + (-1:ℤ)*g ≤ (-1:ℤ) := by
                              clear * - terminalCut94 terminalCut61
                              omega
                            have terminalCut114 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                              clear * - terminalCut104 terminalCut88
                              omega
                            have terminalCut115 : (-4:ℤ)*e2 + (1:ℤ)*h + (5:ℤ)*signedDiv0 + (-8:ℤ)*signedDiv2 + (-4:ℤ)*wp ≤ (3:ℤ) := by
                              clear * - terminalCut101 terminalCut105
                              omega
                            have terminalCut117 : (1:ℤ)*e2 + (-1:ℤ)*loss + (2:ℤ)*signedDiv0 + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                              clear * - terminalCut114 terminalCut77
                              omega
                            have terminalCut123 : (1:ℤ)*h + (-4:ℤ)*loss + (13:ℤ)*signedDiv0 ≤ (7:ℤ) := by
                              clear * - terminalCut117 terminalCut115
                              omega
                            have terminalCut129 : (-4:ℤ)*loss + (13:ℤ)*signedDiv0 ≤ (7:ℤ) := by
                              clear * - terminalCut123 terminalCut2
                              omega
                            have terminalCut132 : (-6:ℤ)*e2 + (-6:ℤ)*g + (1:ℤ)*loss ≤ (-2:ℤ) := by
                              clear * - terminalCut94 terminalCut95
                              omega
                            have terminalCut177 : (26:ℤ)*e2 + (26:ℤ)*g + (-3:ℤ)*loss ≤ (2:ℤ) := by
                              clear * - terminalCut129 terminalCut95
                              omega
                            have terminalCut217 : (1:ℤ)*e2 + (1:ℤ)*g ≤ (-1:ℤ) := by
                              clear * - terminalCut132 terminalCut177
                              omega
                            have terminalCut325 : (0:ℤ) ≤ (-2:ℤ) := by
                              clear * - terminalCut217 terminalCut112
                              omega
                            clear * - terminalCut325
                            omega
                          · have split_par1 : ((((th - ep - h - 0) + 1) % 2) = 0) ∨ ((((th - ep - h - 0) + 1) % 2) = 1) := by omega
                            rcases split_par1 with par1 | par1
                            · by_contra! negGoal
                              let signedDiv0 : ℤ := ((m + 1) / 2)
                              let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                              let signedDiv2 : ℤ := (g1 / 4)
                              have terminalCut0 : (-1:ℤ)*a ≤ (0:ℤ) := by
                                clear * - h0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut1 : (-1:ℤ)*o ≤ (0:ℤ) := by
                                clear * - h1
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut2 : (-1:ℤ)*h ≤ (0:ℤ) := by
                                clear * - h2
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - h3
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - h3
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut7 : (1:ℤ)*ep + (-1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - h6
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - h6
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                                clear * - h7
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - h8
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut11 : (1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h9
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut12 : (-1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h9
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut14 : (1:ℤ)*zd ≤ (0:ℤ) := by
                                clear * - h11
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut16 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h12
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut17 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h12
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut18 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                                clear * - h13
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut20 : (-1:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - h15
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut21 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - h16
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut22 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - h16
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut23 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                                clear * - h17
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut26 : (1:ℤ)*Pi + (-4:ℤ)*m ≤ (0:ℤ) := by
                                clear * - h20
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut29 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 + (-1:ℤ)*zd ≤ (0:ℤ) := by
                                clear * - h22
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut30 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - h24
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut31 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - h24
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut32 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                                clear * - h25
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut33 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                                clear * - h26
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut36 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - premise0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut38 : (-1:ℤ)*Pi + (-4:ℤ)*T ≤ (0:ℤ) := by
                                clear * - premise1_1
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut40 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - premise2
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut42 : (1:ℤ)*ep + (1:ℤ)*h + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - branch4
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut48 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - par0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut49 : (-1:ℤ)*m + (2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - par0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut50 : (-1:ℤ)*ep + (-1:ℤ)*h + (-2:ℤ)*signedDiv1 + (1:ℤ)*th ≤ (-1:ℤ) := by
                                clear * - par1
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut51 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                                clear * - par1
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut52 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                                clear * - negGoal
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut55 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 ≤ (0:ℤ) := by
                                clear * - terminalCut29 terminalCut14
                                omega
                              have terminalCut56 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (0:ℤ) := by
                                clear * - terminalCut16 terminalCut11
                                omega
                              have terminalCut57 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (0:ℤ) := by
                                clear * - terminalCut17 terminalCut12
                                omega
                              have terminalCut58 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                                clear * - terminalCut40 terminalCut12
                                omega
                              have terminalCut62 : (-1:ℤ)*T + (-1:ℤ)*m ≤ (0:ℤ) := by
                                clear * - terminalCut38 terminalCut26
                                omega
                              have terminalCut63 : (-1:ℤ)*k + (2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - terminalCut9 terminalCut8
                                omega
                              have terminalCut65 : (1:ℤ)*h + (1:ℤ)*signedDiv0 + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut42 terminalCut8
                                omega
                              have terminalCut66 : (-1:ℤ)*h + (-1:ℤ)*signedDiv0 + (-2:ℤ)*signedDiv1 + (1:ℤ)*th ≤ (-1:ℤ) := by
                                clear * - terminalCut50 terminalCut7
                                omega
                              have terminalCut67 : (1:ℤ)*h + (1:ℤ)*signedDiv0 + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (1:ℤ) := by
                                clear * - terminalCut51 terminalCut8
                                omega
                              have terminalCut68 : (-1:ℤ)*e2 ≤ (0:ℤ) := by
                                clear * - terminalCut1 terminalCut56
                                omega
                              have terminalCut69 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut3 terminalCut56
                                omega
                              have terminalCut70 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut4 terminalCut57
                                omega
                              have terminalCut71 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                                clear * - terminalCut23 terminalCut18
                                omega
                              have terminalCut74 : (1:ℤ)*loss + (-4:ℤ)*signedDiv0 + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut10 terminalCut48
                                omega
                              have terminalCut77 : (2:ℤ)*R + (1:ℤ)*a + (2:ℤ)*signedDiv0 + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut36 terminalCut49
                                omega
                              have terminalCut79 : (-1:ℤ)*T + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - terminalCut62 terminalCut48
                                omega
                              have terminalCut80 : (1:ℤ)*R + (-1:ℤ)*g1 + (2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - terminalCut58 terminalCut49
                                omega
                              have terminalCut87 : (-1:ℤ)*R + (1:ℤ)*T + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut55 terminalCut31
                                omega
                              have terminalCut88 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                                clear * - terminalCut33 terminalCut31
                                omega
                              have terminalCut89 : (1:ℤ)*R + (2:ℤ)*signedDiv0 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut80 terminalCut30
                                omega
                              have terminalCut93 : (-1:ℤ)*P + (2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut68 terminalCut22
                                omega
                              have terminalCut94 : (-2:ℤ)*P + (-2:ℤ)*g + (1:ℤ)*th + (4:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut69 terminalCut22
                                omega
                              have terminalCut95 : (2:ℤ)*P + (2:ℤ)*g + (-1:ℤ)*th + (-4:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut70 terminalCut21
                                omega
                              have terminalCut96 : (2:ℤ)*P + (1:ℤ)*charge + (2:ℤ)*k + (-2:ℤ)*loss + (-2:ℤ)*wp ≤ (-1:ℤ) := by
                                clear * - terminalCut52 terminalCut21
                                omega
                              have terminalCut97 : (-1:ℤ)*R + (-2:ℤ)*signedDiv0 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut79 terminalCut87
                                omega
                              have terminalCut98 : (-1:ℤ)*P + (1:ℤ)*g + (2:ℤ)*signedDiv0 + (-1:ℤ)*signedDiv1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut71 terminalCut89
                                omega
                              have terminalCut100 : (1:ℤ)*a + (-2:ℤ)*signedDiv0 + (8:ℤ)*signedDiv2 + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut77 terminalCut97
                                omega
                              have terminalCut104 : (-2:ℤ)*h + (-1:ℤ)*k + (-4:ℤ)*signedDiv1 + (2:ℤ)*th ≤ (-2:ℤ) := by
                                clear * - terminalCut63 terminalCut66
                                omega
                              have terminalCut105 : (4:ℤ)*h + (1:ℤ)*loss + (8:ℤ)*signedDiv1 + (-3:ℤ)*th ≤ (4:ℤ) := by
                                clear * - terminalCut74 terminalCut67
                                omega
                              have terminalCut106 : (-1:ℤ)*P + (1:ℤ)*g + (-2:ℤ)*h + (-5:ℤ)*signedDiv1 + (-4:ℤ)*signedDiv2 + (2:ℤ)*th ≤ (-2:ℤ) := by
                                clear * - terminalCut98 terminalCut66
                                omega
                              have terminalCut109 : (1:ℤ)*a + (2:ℤ)*h + (4:ℤ)*signedDiv1 + (8:ℤ)*signedDiv2 + (-3:ℤ)*th ≤ (2:ℤ) := by
                                clear * - terminalCut100 terminalCut67
                                omega
                              have terminalCut111 : (-1:ℤ)*signedDiv1 ≤ (-1:ℤ) := by
                                clear * - terminalCut65 terminalCut66
                                omega
                              have terminalCut115 : (4:ℤ)*P + (4:ℤ)*g + (-2:ℤ)*h + (-1:ℤ)*k + (-4:ℤ)*signedDiv1 + (-8:ℤ)*wp ≤ (-2:ℤ) := by
                                clear * - terminalCut104 terminalCut95
                                omega
                              have terminalCut116 : (-6:ℤ)*P + (-6:ℤ)*g + (4:ℤ)*h + (1:ℤ)*loss + (8:ℤ)*signedDiv1 + (12:ℤ)*wp ≤ (4:ℤ) := by
                                clear * - terminalCut105 terminalCut94
                                omega
                              have terminalCut117 : (3:ℤ)*P + (5:ℤ)*g + (-2:ℤ)*h + (-5:ℤ)*signedDiv1 + (-4:ℤ)*signedDiv2 + (-8:ℤ)*wp ≤ (-2:ℤ) := by
                                clear * - terminalCut106 terminalCut95
                                omega
                              have terminalCut120 : (-6:ℤ)*P + (1:ℤ)*a + (-6:ℤ)*g + (2:ℤ)*h + (4:ℤ)*signedDiv1 + (8:ℤ)*signedDiv2 + (12:ℤ)*wp ≤ (2:ℤ) := by
                                clear * - terminalCut109 terminalCut94
                                omega
                              have terminalCut124 : (-3:ℤ)*P + (-3:ℤ)*g + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (4:ℤ)*signedDiv2 + (6:ℤ)*wp ≤ (1:ℤ) := by
                                clear * - terminalCut0 terminalCut120
                                omega
                              have terminalCut128 : (1:ℤ)*P + (1:ℤ)*k + (-1:ℤ)*loss + (-1:ℤ)*wp ≤ (-1:ℤ) := by
                                clear * - terminalCut96 terminalCut32
                                omega
                              have terminalCut129 : (1:ℤ)*P + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (-1:ℤ)*wp ≤ (1:ℤ) := by
                                clear * - terminalCut96 terminalCut88
                                omega
                              have terminalCut132 : (-5:ℤ)*P + (-6:ℤ)*g + (4:ℤ)*h + (1:ℤ)*k + (8:ℤ)*signedDiv1 + (11:ℤ)*wp ≤ (3:ℤ) := by
                                clear * - terminalCut116 terminalCut128
                                omega
                              have terminalCut133 : (-5:ℤ)*P + (-6:ℤ)*g + (4:ℤ)*h + (1:ℤ)*k + (8:ℤ)*signedDiv1 + (2:ℤ)*signedDiv2 + (11:ℤ)*wp ≤ (5:ℤ) := by
                                clear * - terminalCut116 terminalCut129
                                omega
                              have terminalCut135 : (-1:ℤ)*P + (-2:ℤ)*g + (2:ℤ)*h + (4:ℤ)*signedDiv1 + (3:ℤ)*wp ≤ (1:ℤ) := by
                                clear * - terminalCut132 terminalCut115
                                omega
                              have terminalCut136 : (-1:ℤ)*P + (-2:ℤ)*g + (2:ℤ)*h + (4:ℤ)*signedDiv1 + (2:ℤ)*signedDiv2 + (3:ℤ)*wp ≤ (3:ℤ) := by
                                clear * - terminalCut133 terminalCut115
                                omega
                              have terminalCut137 : (2:ℤ)*g + (-1:ℤ)*h + (-3:ℤ)*signedDiv1 + (-2:ℤ)*wp ≤ (-1:ℤ) := by
                                clear * - terminalCut117 terminalCut124
                                omega
                              have terminalCut138 : (5:ℤ)*g + (-2:ℤ)*h + (-5:ℤ)*signedDiv1 + (-4:ℤ)*signedDiv2 + (-2:ℤ)*wp ≤ (-2:ℤ) := by
                                clear * - terminalCut117 terminalCut93
                                omega
                              have terminalCut147 : (-1:ℤ)*g + (4:ℤ)*h + (7:ℤ)*signedDiv1 + (-4:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                                clear * - terminalCut117 terminalCut135
                                omega
                              have terminalCut148 : (-1:ℤ)*g + (4:ℤ)*h + (7:ℤ)*signedDiv1 + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (7:ℤ) := by
                                clear * - terminalCut117 terminalCut136
                                omega
                              have terminalCut151 : (7:ℤ)*h + (11:ℤ)*signedDiv1 + (4:ℤ)*signedDiv2 ≤ (13:ℤ) := by
                                clear * - terminalCut137 terminalCut148
                                omega
                              have terminalCut153 : (6:ℤ)*h + (10:ℤ)*signedDiv1 + (-8:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                                clear * - terminalCut138 terminalCut147
                                omega
                              have terminalCut176 : (3:ℤ)*h + (5:ℤ)*signedDiv1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut153 terminalCut20
                                omega
                              have terminalCut195 : (5:ℤ)*h + (8:ℤ)*signedDiv1 ≤ (6:ℤ) := by
                                clear * - terminalCut151 terminalCut176
                                omega
                              have terminalCut215 : (1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                                clear * - terminalCut195 terminalCut2
                                omega
                              have terminalCut216 : (0:ℤ) ≤ (-1:ℤ) := by
                                clear * - terminalCut215 terminalCut111
                                omega
                              clear * - terminalCut216
                              omega
                            · by_contra! negGoal
                              let signedDiv0 : ℤ := ((m + 1) / 2)
                              let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                              let signedDiv2 : ℤ := (g1 / 4)
                              have terminalCut0 : (-1:ℤ)*a ≤ (0:ℤ) := by
                                clear * - h0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut2 : (-1:ℤ)*h ≤ (0:ℤ) := by
                                clear * - h2
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - h3
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - h3
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut7 : (1:ℤ)*ep + (-1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - h6
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - h6
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                                clear * - h7
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - h8
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut11 : (1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h9
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut12 : (-1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h9
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut14 : (1:ℤ)*zd ≤ (0:ℤ) := by
                                clear * - h11
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut15 : (-1:ℤ)*zd ≤ (0:ℤ) := by
                                clear * - h11
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut16 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h12
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut17 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - h12
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut18 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                                clear * - h13
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut21 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - h16
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut22 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - h16
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut23 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                                clear * - h17
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut25 : (-1:ℤ)*g + (1:ℤ)*wp + (-1:ℤ)*zd ≤ (0:ℤ) := by
                                clear * - h19
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut26 : (1:ℤ)*Pi + (-4:ℤ)*m ≤ (0:ℤ) := by
                                clear * - h20
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut28 : (1:ℤ)*R + (-1:ℤ)*T + (-1:ℤ)*g1 + (1:ℤ)*zd ≤ (0:ℤ) := by
                                clear * - h22
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut29 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 + (-1:ℤ)*zd ≤ (0:ℤ) := by
                                clear * - h22
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut30 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - h24
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut31 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - h24
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut33 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                                clear * - h26
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut36 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - premise0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut38 : (-1:ℤ)*Pi + (-4:ℤ)*T ≤ (0:ℤ) := by
                                clear * - premise1_1
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut39 : (-1:ℤ)*m ≤ (-1:ℤ) := by
                                clear * - branch2
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut40 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                                clear * - premise2
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut48 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - par0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut49 : (-1:ℤ)*m + (2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                                clear * - par0
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut51 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*signedDiv1 + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - par1
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut52 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                                clear * - negGoal
                                try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                                omega
                              have terminalCut53 : (-1:ℤ)*g + (1:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut25 terminalCut14
                                omega
                              have terminalCut54 : (1:ℤ)*R + (-1:ℤ)*T + (-1:ℤ)*g1 ≤ (0:ℤ) := by
                                clear * - terminalCut28 terminalCut15
                                omega
                              have terminalCut55 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 ≤ (0:ℤ) := by
                                clear * - terminalCut29 terminalCut14
                                omega
                              have terminalCut56 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (0:ℤ) := by
                                clear * - terminalCut16 terminalCut11
                                omega
                              have terminalCut57 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (0:ℤ) := by
                                clear * - terminalCut17 terminalCut12
                                omega
                              have terminalCut58 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                                clear * - terminalCut40 terminalCut12
                                omega
                              have terminalCut62 : (1:ℤ)*ep + (1:ℤ)*h + (2:ℤ)*pb + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut51 terminalCut18
                                omega
                              have terminalCut64 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut3 terminalCut56
                                omega
                              have terminalCut65 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut4 terminalCut57
                                omega
                              have terminalCut67 : (1:ℤ)*R + (-1:ℤ)*T + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut54 terminalCut30
                                omega
                              have terminalCut68 : (-1:ℤ)*R + (1:ℤ)*T + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut55 terminalCut31
                                omega
                              have terminalCut69 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                                clear * - terminalCut33 terminalCut31
                                omega
                              have terminalCut70 : (1:ℤ)*R + (1:ℤ)*m + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut58 terminalCut30
                                omega
                              have terminalCut74 : (-2:ℤ)*ep + (1:ℤ)*m ≤ (0:ℤ) := by
                                clear * - terminalCut48 terminalCut8
                                omega
                              have terminalCut75 : (2:ℤ)*ep + (-1:ℤ)*m ≤ (0:ℤ) := by
                                clear * - terminalCut49 terminalCut7
                                omega
                              have terminalCut77 : (-1:ℤ)*T + (-1:ℤ)*m ≤ (0:ℤ) := by
                                clear * - terminalCut38 terminalCut26
                                omega
                              have terminalCut78 : (-1:ℤ)*ep ≤ (-1:ℤ) := by
                                clear * - terminalCut39 terminalCut74
                                omega
                              have terminalCut80 : (-4:ℤ)*ep + (1:ℤ)*loss + (1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut10 terminalCut74
                                omega
                              have terminalCut83 : (2:ℤ)*R + (1:ℤ)*a + (2:ℤ)*ep + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut36 terminalCut75
                                omega
                              have terminalCut85 : (-1:ℤ)*T + (-2:ℤ)*ep ≤ (0:ℤ) := by
                                clear * - terminalCut77 terminalCut74
                                omega
                              have terminalCut86 : (1:ℤ)*R + (2:ℤ)*ep + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut70 terminalCut75
                                omega
                              have terminalCut91 : (-1:ℤ)*R + (-1:ℤ)*e2 + (1:ℤ)*g + (-1:ℤ)*pb + (-2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut23 terminalCut21
                                omega
                              have terminalCut92 : (1:ℤ)*charge + (2:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (-1:ℤ) := by
                                clear * - terminalCut52 terminalCut22
                                omega
                              have terminalCut93 : (-1:ℤ)*T + (-1:ℤ)*e2 + (1:ℤ)*g + (-1:ℤ)*pb + (-4:ℤ)*signedDiv2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut91 terminalCut67
                                omega
                              have terminalCut95 : (2:ℤ)*T + (1:ℤ)*a + (2:ℤ)*ep + (8:ℤ)*signedDiv2 + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut83 terminalCut68
                                omega
                              have terminalCut97 : (1:ℤ)*T + (2:ℤ)*ep ≤ (0:ℤ) := by
                                clear * - terminalCut86 terminalCut68
                                omega
                              have terminalCut100 : (-1:ℤ)*e2 + (2:ℤ)*ep + (1:ℤ)*g + (-1:ℤ)*pb + (-4:ℤ)*signedDiv2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut93 terminalCut97
                                omega
                              have terminalCut102 : (1:ℤ)*a + (-2:ℤ)*ep + (8:ℤ)*signedDiv2 + (-1:ℤ)*th ≤ (0:ℤ) := by
                                clear * - terminalCut95 terminalCut85
                                omega
                              have terminalCut105 : (2:ℤ)*e2 + (-4:ℤ)*ep + (2:ℤ)*g + (1:ℤ)*loss ≤ (0:ℤ) := by
                                clear * - terminalCut80 terminalCut65
                                omega
                              have terminalCut108 : (1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*ep + (-2:ℤ)*g + (8:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut102 terminalCut64
                                omega
                              have terminalCut112 : (-2:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*g + (1:ℤ)*h + (2:ℤ)*pb ≤ (0:ℤ) := by
                                clear * - terminalCut62 terminalCut64
                                omega
                              have terminalCut113 : (-1:ℤ)*e2 + (-1:ℤ)*ep + (-1:ℤ)*g + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut0 terminalCut108
                                omega
                              have terminalCut116 : (-2:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*g + (2:ℤ)*pb ≤ (0:ℤ) := by
                                clear * - terminalCut2 terminalCut112
                                omega
                              have terminalCut121 : (-1:ℤ)*e2 + (-1:ℤ)*g + (1:ℤ)*pb ≤ (-1:ℤ) := by
                                clear * - terminalCut116 terminalCut78
                                omega
                              have terminalCut126 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                                clear * - terminalCut92 terminalCut69
                                omega
                              have terminalCut127 : (-4:ℤ)*e2 + (5:ℤ)*ep + (-8:ℤ)*signedDiv2 + (-4:ℤ)*wp ≤ (0:ℤ) := by
                                clear * - terminalCut116 terminalCut100
                                omega
                              have terminalCut131 : (-1:ℤ)*e2 + (1:ℤ)*ep + (-2:ℤ)*signedDiv2 + (-1:ℤ)*wp ≤ (-1:ℤ) := by
                                clear * - terminalCut121 terminalCut100
                                omega
                              have terminalCut138 : (3:ℤ)*e2 + (-4:ℤ)*ep + (2:ℤ)*g + (1:ℤ)*k + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                                clear * - terminalCut105 terminalCut126
                                omega
                              have terminalCut140 : (-4:ℤ)*e2 + (5:ℤ)*ep + (-4:ℤ)*g + (-8:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                                clear * - terminalCut53 terminalCut127
                                omega
                              have terminalCut143 : (-1:ℤ)*e2 + (1:ℤ)*ep + (-1:ℤ)*g + (-2:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                                clear * - terminalCut53 terminalCut131
                                omega
                              have terminalCut163 : (8:ℤ)*e2 + (-11:ℤ)*ep + (8:ℤ)*g + (4:ℤ)*k ≤ (4:ℤ) := by
                                clear * - terminalCut138 terminalCut127
                                omega
                              have terminalCut178 : (8:ℤ)*e2 + (-3:ℤ)*ep + (8:ℤ)*g ≤ (4:ℤ) := by
                                clear * - terminalCut163 terminalCut9
                                omega
                              have terminalCut205 : (7:ℤ)*e2 + (7:ℤ)*g + (-6:ℤ)*signedDiv2 ≤ (5:ℤ) := by
                                clear * - terminalCut140 terminalCut178
                                omega
                              have terminalCut235 : (-1:ℤ)*e2 + (-1:ℤ)*g + (1:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                                clear * - terminalCut143 terminalCut113
                                omega
                              have terminalCut246 : (5:ℤ)*e2 + (5:ℤ)*g + (-6:ℤ)*signedDiv2 ≤ (1:ℤ) := by
                                clear * - terminalCut143 terminalCut178
                                omega
                              have terminalCut342 : (1:ℤ)*signedDiv2 ≤ (-2:ℤ) := by
                                clear * - terminalCut205 terminalCut235
                                omega
                              have terminalCut429 : (-1:ℤ)*signedDiv2 ≤ (-4:ℤ) := by
                                clear * - terminalCut246 terminalCut235
                                omega
                              have terminalCut508 : (0:ℤ) ≤ (-6:ℤ) := by
                                clear * - terminalCut342 terminalCut429
                                omega
                              clear * - terminalCut508
                              omega
                        · by_contra! negGoal
                          let signedDiv0 : ℤ := ((m + 1) / 2)
                          let signedDiv1 : ℤ := (((th - ep - h - 0) + 1) / 2)
                          let signedDiv2 : ℤ := (g1 / 4)
                          have terminalCut12 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                            clear * - h9
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut14 : (1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - h11
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut26 : (1:ℤ)*Pi + (-4:ℤ)*m ≤ (0:ℤ) := by
                            clear * - h20
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut29 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 + (-1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - h22
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut38 : (-1:ℤ)*Pi + (-4:ℤ)*T ≤ (0:ℤ) := by
                            clear * - premise1_1
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut40 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - premise2
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut55 : (-1:ℤ)*T + (-1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut26 terminalCut38
                            omega
                          have terminalCut62 : (-1:ℤ)*R + (1:ℤ)*g1 + (-1:ℤ)*m + (-1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - terminalCut29 terminalCut55
                            omega
                          have terminalCut81 : (-1:ℤ)*R + (1:ℤ)*g1 + (-1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut14 terminalCut62
                            omega
                          have terminalCut97 : (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - terminalCut81 terminalCut40
                            omega
                          have terminalCut123 : (0:ℤ) ≤ (-1:ℤ) := by
                            clear * - terminalCut97 terminalCut12
                            omega
                          clear * - terminalCut123
                          omega
                · rw [max_eq_left (le_of_not_ge branch7)] at h20
                  clear * - branch7 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
            · rw [min_eq_right (le_of_not_ge branch5)] at h19
              by_cases branch11 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch11] at h20
                clear * - branch11 branch5 premise0 h25 h18 h17 h16 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2 h1
                omega
              · rw [max_eq_left (le_of_not_ge branch11)] at h20
                by_cases branch12 : (a ≤ (4 * m))
                · rw [max_eq_right branch12] at h20
                  by_cases branch13 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch13] at premise2
                    by_cases branch14 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch14] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch14)] at premise2
                      clear * - branch11 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch13)] at premise2
                    by_cases branch15 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch15] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch15)] at premise2
                      clear * - branch5 premise2 premise1_1 premise1_0 h25 h22 h20 h19 h18 h17 h16 h13 h12 h11 h8 h7 h6 h5 h3 h2 h1
                      omega
                · rw [max_eq_left (le_of_not_ge branch12)] at h20
                  clear * - branch12 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h13
            by_cases branch16 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch16] at h19
              by_cases branch17 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch17] at h20
                clear * - branch17 branch4 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch17)] at h20
                by_cases branch18 : (a ≤ (4 * m))
                · rw [max_eq_right branch18] at h20
                  by_cases branch19 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch19] at premise2
                    by_cases branch20 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch20] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch20)] at premise2
                      clear * - branch17 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch19)] at premise2
                    by_cases branch21 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch21] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch21)] at premise2
                      rcases h11 with h11 | h11
                      · rcases h9 with h9 | h9
                        · by_contra! negGoal
                          let signedDiv0 : ℤ := ((m + 1) / 2)
                          let signedDiv1 : ℤ := ((0 + 1) / 2)
                          let signedDiv2 : ℤ := (g1 / 4)
                          have terminalCut1 : (-1:ℤ)*o ≤ (0:ℤ) := by
                            clear * - h1
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - h3
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut6 : (1:ℤ)*m + (-2:ℤ)*th ≤ (0:ℤ) := by
                            clear * - h5
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                            clear * - h6
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                            clear * - h7
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - h8
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut11 : (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - h9
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut14 : (1:ℤ)*g1 ≤ (0:ℤ) := by
                            clear * - h11
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut15 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - h12
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut17 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                            clear * - h13
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut19 : (-1:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - h15
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut21 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - h16
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut22 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                            clear * - h17
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut31 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                            clear * - h25
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut39 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - premise2
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut47 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                            clear * - negGoal
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut49 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut50 : (1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut52 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (4:ℤ)*ep + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                            clear * - terminalCut47 terminalCut9
                            omega
                          have terminalCut55 : (-2:ℤ)*ep + (1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut8 terminalCut49
                            omega
                          have terminalCut57 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (4:ℤ)*ep + (-4:ℤ)*m + (2:ℤ)*th ≤ (-1:ℤ) := by
                            clear * - terminalCut10 terminalCut52
                            omega
                          have terminalCut59 : (1:ℤ)*P + (1:ℤ)*e2 + (4:ℤ)*ep + (-4:ℤ)*m + (2:ℤ)*th ≤ (-1:ℤ) := by
                            clear * - terminalCut57 terminalCut31
                            omega
                          have terminalCut61 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                            clear * - terminalCut17 terminalCut22
                            omega
                          have terminalCut62 : (4:ℤ)*R + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - terminalCut14 terminalCut39
                            omega
                          have terminalCut69 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g ≤ (0:ℤ) := by
                            clear * - terminalCut50 terminalCut61
                            omega
                          have terminalCut70 : (-1:ℤ)*P + (1:ℤ)*e2 ≤ (0:ℤ) := by
                            clear * - terminalCut21 terminalCut19
                            omega
                          have terminalCut71 : (-2:ℤ)*P + (-2:ℤ)*R + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - terminalCut69 terminalCut3
                            omega
                          have terminalCut72 : (-2:ℤ)*e2 + (-1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - terminalCut15 terminalCut1
                            omega
                          have terminalCut73 : (-2:ℤ)*P + (-2:ℤ)*R + (-2:ℤ)*e2 + (1:ℤ)*th + (-1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - terminalCut15 terminalCut71
                            omega
                          have terminalCut74 : (1:ℤ)*e2 + (2:ℤ)*ep + (-2:ℤ)*m + (1:ℤ)*th ≤ (-1:ℤ) := by
                            clear * - terminalCut59 terminalCut70
                            omega
                          have terminalCut75 : (-2:ℤ)*R + (8:ℤ)*ep + (-8:ℤ)*m + (5:ℤ)*th + (-1:ℤ)*zz ≤ (-2:ℤ) := by
                            clear * - terminalCut59 terminalCut73
                            omega
                          have terminalCut80 : (4:ℤ)*ep + (-4:ℤ)*m + (2:ℤ)*th + (-1:ℤ)*zz ≤ (-2:ℤ) := by
                            clear * - terminalCut74 terminalCut72
                            omega
                          have terminalCut91 : (-2:ℤ)*R + (8:ℤ)*ep + (-8:ℤ)*m + (5:ℤ)*th ≤ (-2:ℤ) := by
                            clear * - terminalCut11 terminalCut75
                            omega
                          have terminalCut101 : (2:ℤ)*R + (2:ℤ)*ep + (1:ℤ)*th ≤ (-1:ℤ) := by
                            clear * - terminalCut62 terminalCut80
                            omega
                          have terminalCut122 : (-2:ℤ)*R + (8:ℤ)*ep + (-11:ℤ)*th ≤ (-2:ℤ) := by
                            clear * - terminalCut6 terminalCut91
                            omega
                          have terminalCut149 : (-2:ℤ)*R + (-8:ℤ)*ep + (5:ℤ)*th ≤ (-2:ℤ) := by
                            clear * - terminalCut55 terminalCut91
                            omega
                          have terminalCut207 : (1:ℤ)*ep + (-1:ℤ)*th ≤ (-1:ℤ) := by
                            clear * - terminalCut101 terminalCut122
                            omega
                          have terminalCut210 : (-1:ℤ)*ep + (1:ℤ)*th ≤ (-1:ℤ) := by
                            clear * - terminalCut101 terminalCut149
                            omega
                          have terminalCut568 : (0:ℤ) ≤ (-2:ℤ) := by
                            clear * - terminalCut207 terminalCut210
                            omega
                          clear * - terminalCut568
                          omega
                        · by_contra! negGoal
                          let signedDiv0 : ℤ := ((m + 1) / 2)
                          let signedDiv1 : ℤ := ((0 + 1) / 2)
                          let signedDiv2 : ℤ := (g1 / 4)
                          have terminalCut12 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                            clear * - h9
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut14 : (1:ℤ)*g1 ≤ (0:ℤ) := by
                            clear * - h11
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut25 : (1:ℤ)*Pi + (-4:ℤ)*m ≤ (0:ℤ) := by
                            clear * - h20
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut36 : (-1:ℤ)*Pi + (-4:ℤ)*R ≤ (0:ℤ) := by
                            clear * - premise1_0
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut39 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - premise2
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut53 : (-1:ℤ)*R + (-1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut25 terminalCut36
                            omega
                          have terminalCut62 : (4:ℤ)*R + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - terminalCut14 terminalCut39
                            omega
                          have terminalCut99 : (1:ℤ)*R + (1:ℤ)*m ≤ (-1:ℤ) := by
                            clear * - terminalCut62 terminalCut12
                            omega
                          have terminalCut190 : (0:ℤ) ≤ (-1:ℤ) := by
                            clear * - terminalCut99 terminalCut53
                            omega
                          clear * - terminalCut190
                          omega
                      · rcases h9 with h9 | h9
                        · by_contra! negGoal
                          let signedDiv0 : ℤ := ((m + 1) / 2)
                          let signedDiv1 : ℤ := ((0 + 1) / 2)
                          let signedDiv2 : ℤ := (g1 / 4)
                          have terminalCut0 : (-1:ℤ)*a ≤ (0:ℤ) := by
                            clear * - h0
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut3 : (-2:ℤ)*g + (-1:ℤ)*o + (1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - h3
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut4 : (2:ℤ)*g + (1:ℤ)*o + (-1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - h3
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut8 : (-1:ℤ)*ep + (1:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                            clear * - h6
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut9 : (2:ℤ)*ep + (-1:ℤ)*k ≤ (0:ℤ) := by
                            clear * - h7
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut10 : (1:ℤ)*loss + (-2:ℤ)*m + (1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - h8
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut11 : (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - h9
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut12 : (-1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - h9
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut14 : (1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - h11
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut16 : (-2:ℤ)*e2 + (1:ℤ)*o + (-1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - h12
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut17 : (2:ℤ)*e2 + (-1:ℤ)*o + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - h12
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut18 : (1:ℤ)*pb + (-1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                            clear * - h13
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut21 : (1:ℤ)*P + (-1:ℤ)*e2 + (-2:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - h16
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut22 : (-1:ℤ)*P + (1:ℤ)*e2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - h16
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut23 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g + (-1:ℤ)*pb ≤ (0:ℤ) := by
                            clear * - h17
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut25 : (-1:ℤ)*g + (1:ℤ)*wp + (-1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - h19
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut26 : (1:ℤ)*Pi + (-4:ℤ)*m ≤ (0:ℤ) := by
                            clear * - h20
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut29 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 + (-1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - h22
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut30 : (1:ℤ)*g1 + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - h24
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut31 : (-1:ℤ)*g1 + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - h24
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut32 : (-1:ℤ)*charge ≤ (0:ℤ) := by
                            clear * - h25
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut33 : (-1:ℤ)*charge + (1:ℤ)*g1 ≤ (4:ℤ) := by
                            clear * - h26
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut36 : (2:ℤ)*R + (1:ℤ)*a + (1:ℤ)*m + (-1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - premise0
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut38 : (-1:ℤ)*Pi + (-4:ℤ)*T ≤ (0:ℤ) := by
                            clear * - premise1_1
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut40 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - premise2
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut48 : (1:ℤ)*P + (1:ℤ)*charge + (1:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss ≤ (-1:ℤ) := by
                            clear * - negGoal
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut50 : (1:ℤ)*m + (-2:ℤ)*signedDiv0 ≤ (0:ℤ) := by
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut51 : (1:ℤ)*signedDiv1 ≤ (0:ℤ) := by
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut53 : (1:ℤ)*pb ≤ (0:ℤ) := by
                            clear * - terminalCut18 terminalCut51
                            omega
                          have terminalCut55 : (-1:ℤ)*P + (-1:ℤ)*R + (1:ℤ)*g ≤ (0:ℤ) := by
                            clear * - terminalCut23 terminalCut53
                            omega
                          have terminalCut56 : (-1:ℤ)*g + (1:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - terminalCut25 terminalCut14
                            omega
                          have terminalCut58 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 ≤ (0:ℤ) := by
                            clear * - terminalCut29 terminalCut14
                            omega
                          have terminalCut59 : (-2:ℤ)*e2 + (1:ℤ)*o ≤ (0:ℤ) := by
                            clear * - terminalCut16 terminalCut11
                            omega
                          have terminalCut60 : (2:ℤ)*e2 + (-1:ℤ)*o ≤ (0:ℤ) := by
                            clear * - terminalCut17 terminalCut12
                            omega
                          have terminalCut61 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut40 terminalCut12
                            omega
                          have terminalCut65 : (-2:ℤ)*ep + (1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut50 terminalCut8
                            omega
                          have terminalCut68 : (-1:ℤ)*R + (1:ℤ)*T + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut58 terminalCut31
                            omega
                          have terminalCut69 : (-1:ℤ)*charge + (4:ℤ)*signedDiv2 ≤ (4:ℤ) := by
                            clear * - terminalCut33 terminalCut31
                            omega
                          have terminalCut70 : (1:ℤ)*R + (1:ℤ)*m + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut61 terminalCut30
                            omega
                          have terminalCut75 : (-2:ℤ)*e2 + (-2:ℤ)*g + (1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - terminalCut3 terminalCut59
                            omega
                          have terminalCut76 : (2:ℤ)*e2 + (2:ℤ)*g + (-1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - terminalCut4 terminalCut60
                            omega
                          have terminalCut78 : (-1:ℤ)*T + (-1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut38 terminalCut26
                            omega
                          have terminalCut79 : (-1:ℤ)*R + (-1:ℤ)*e2 + (1:ℤ)*g + (-2:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - terminalCut55 terminalCut21
                            omega
                          have terminalCut80 : (1:ℤ)*charge + (2:ℤ)*e2 + (2:ℤ)*k + (-2:ℤ)*loss + (2:ℤ)*wp ≤ (-1:ℤ) := by
                            clear * - terminalCut48 terminalCut22
                            omega
                          have terminalCut81 : (-1:ℤ)*R + (-1:ℤ)*m + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut78 terminalCut68
                            omega
                          have terminalCut84 : (2:ℤ)*R + (1:ℤ)*loss + (-8:ℤ)*signedDiv2 + (1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - terminalCut10 terminalCut70
                            omega
                          have terminalCut87 : (1:ℤ)*R + (1:ℤ)*a + (4:ℤ)*signedDiv2 + (-1:ℤ)*th ≤ (0:ℤ) := by
                            clear * - terminalCut36 terminalCut81
                            omega
                          have terminalCut92 : (-1:ℤ)*R + (-2:ℤ)*ep + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut65 terminalCut81
                            omega
                          have terminalCut94 : (2:ℤ)*R + (2:ℤ)*e2 + (2:ℤ)*g + (1:ℤ)*loss + (-8:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut84 terminalCut76
                            omega
                          have terminalCut97 : (1:ℤ)*R + (1:ℤ)*a + (-2:ℤ)*e2 + (-2:ℤ)*g + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut87 terminalCut75
                            omega
                          have terminalCut100 : (1:ℤ)*R + (-2:ℤ)*e2 + (-2:ℤ)*g + (4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut0 terminalCut97
                            omega
                          have terminalCut112 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (1:ℤ)*wp ≤ (-1:ℤ) := by
                            clear * - terminalCut80 terminalCut32
                            omega
                          have terminalCut113 : (1:ℤ)*e2 + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 + (1:ℤ)*wp ≤ (1:ℤ) := by
                            clear * - terminalCut80 terminalCut69
                            omega
                          have terminalCut120 : (3:ℤ)*R + (1:ℤ)*loss + (-4:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut94 terminalCut100
                            omega
                          have terminalCut122 : (2:ℤ)*R + (2:ℤ)*e2 + (1:ℤ)*loss + (-8:ℤ)*signedDiv2 + (2:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - terminalCut94 terminalCut56
                            omega
                          have terminalCut132 : (-1:ℤ)*R + (-1:ℤ)*e2 + (-1:ℤ)*wp ≤ (0:ℤ) := by
                            clear * - terminalCut79 terminalCut56
                            omega
                          have terminalCut177 : (-1:ℤ)*R + (1:ℤ)*k + (-1:ℤ)*loss ≤ (-1:ℤ) := by
                            clear * - terminalCut112 terminalCut132
                            omega
                          have terminalCut188 : (-1:ℤ)*R + (1:ℤ)*k + (-1:ℤ)*loss + (2:ℤ)*signedDiv2 ≤ (1:ℤ) := by
                            clear * - terminalCut113 terminalCut132
                            omega
                          have terminalCut197 : (1:ℤ)*loss + (-8:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut122 terminalCut132
                            omega
                          have terminalCut255 : (2:ℤ)*R + (1:ℤ)*k + (-2:ℤ)*signedDiv2 ≤ (1:ℤ) := by
                            clear * - terminalCut120 terminalCut188
                            omega
                          have terminalCut459 : (-1:ℤ)*R + (1:ℤ)*k + (-8:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                            clear * - terminalCut197 terminalCut177
                            omega
                          have terminalCut553 : (1:ℤ)*R + (1:ℤ)*ep + (-1:ℤ)*signedDiv2 ≤ (0:ℤ) := by
                            clear * - terminalCut255 terminalCut9
                            omega
                          have terminalCut754 : (-1:ℤ)*R + (2:ℤ)*ep + (-8:ℤ)*signedDiv2 ≤ (-1:ℤ) := by
                            clear * - terminalCut459 terminalCut9
                            omega
                          have terminalCut870 : (3:ℤ)*R + (2:ℤ)*ep ≤ (0:ℤ) := by
                            clear * - terminalCut92 terminalCut553
                            omega
                          have terminalCut969 : (-3:ℤ)*R + (-2:ℤ)*ep ≤ (-1:ℤ) := by
                            clear * - terminalCut92 terminalCut754
                            omega
                          have terminalCut1875 : (0:ℤ) ≤ (-1:ℤ) := by
                            clear * - terminalCut870 terminalCut969
                            omega
                          clear * - terminalCut1875
                          omega
                        · by_contra! negGoal
                          let signedDiv0 : ℤ := ((m + 1) / 2)
                          let signedDiv1 : ℤ := ((0 + 1) / 2)
                          let signedDiv2 : ℤ := (g1 / 4)
                          have terminalCut12 : (-1:ℤ)*zz ≤ (-1:ℤ) := by
                            clear * - h9
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut14 : (1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - h11
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut26 : (1:ℤ)*Pi + (-4:ℤ)*m ≤ (0:ℤ) := by
                            clear * - h20
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut29 : (-1:ℤ)*R + (1:ℤ)*T + (1:ℤ)*g1 + (-1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - h22
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut38 : (-1:ℤ)*Pi + (-4:ℤ)*T ≤ (0:ℤ) := by
                            clear * - premise1_1
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut40 : (4:ℤ)*R + (-4:ℤ)*g1 + (4:ℤ)*m + (1:ℤ)*zz ≤ (0:ℤ) := by
                            clear * - premise2
                            try dsimp only [signedDiv0, signedDiv1, signedDiv2]
                            omega
                          have terminalCut55 : (-1:ℤ)*T + (-1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut26 terminalCut38
                            omega
                          have terminalCut59 : (-1:ℤ)*R + (1:ℤ)*g1 + (-1:ℤ)*m + (-1:ℤ)*zd ≤ (0:ℤ) := by
                            clear * - terminalCut29 terminalCut55
                            omega
                          have terminalCut69 : (-1:ℤ)*R + (1:ℤ)*g1 + (-1:ℤ)*m ≤ (0:ℤ) := by
                            clear * - terminalCut14 terminalCut59
                            omega
                          have terminalCut96 : (1:ℤ)*R + (-1:ℤ)*g1 + (1:ℤ)*m ≤ (-1:ℤ) := by
                            clear * - terminalCut40 terminalCut12
                            omega
                          have terminalCut277 : (0:ℤ) ≤ (-1:ℤ) := by
                            clear * - terminalCut96 terminalCut69
                            omega
                          clear * - terminalCut277
                          omega
                · rw [max_eq_left (le_of_not_ge branch18)] at h20
                  clear * - branch18 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
            · rw [min_eq_right (le_of_not_ge branch16)] at h19
              by_cases branch22 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch22] at h20
                clear * - branch22 branch4 branch2 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch22)] at h20
                by_cases branch23 : (a ≤ (4 * m))
                · rw [max_eq_right branch23] at h20
                  by_cases branch24 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch24] at premise2
                    by_cases branch25 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch25] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch25)] at premise2
                      clear * - branch22 premise2
                      omega
                  · rw [min_eq_right (le_of_not_ge branch24)] at premise2
                    by_cases branch26 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch26] at premise2
                      clear * - premise2 branch2 premise1_0 premise0 branch0 h20 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch26)] at premise2
                      clear * - premise2 branch2 premise1_1 premise1_0 h25 h22 h20 h19 h18 h17 h13 h12 h11 h8 h7 h6 h5 h3 h1
                      omega
                · rw [max_eq_left (le_of_not_ge branch23)] at h20
                  clear * - branch23 branch2 premise1_0 premise0 branch0 h20 h6
                  omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h8
          clear * - branch3 branch2 branch0 h6
          omega
      · clear h23
        clear * - branch2 branch0 h6 h5
        omega
    · clear h21
      by_cases branch27 : (m > 0)
      · have premise27 := h23 branch27
        clear h23
        by_cases branch28 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch28] at h8
          by_cases branch29 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch29] at h13
            by_cases branch30 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch30] at h19
              by_cases branch31 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch31] at h20
                clear * - branch31 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch31)] at h20
                by_cases branch32 : (a ≤ (4 * m))
                · rw [max_eq_right branch32] at h20
                  by_cases branch33 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch33] at premise27
                    by_cases branch34 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch34] at premise27
                      clear * - branch31 branch29 premise27 branch27 branch0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch34)] at premise27
                      clear * - branch31 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch33)] at premise27
                    clear * - branch33 branch1 premise0 h25 h22 h17 h13 h12 h11 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch32)] at h20
                  clear * - branch32 branch31 branch29 branch27 branch0
                  omega
            · rw [min_eq_right (le_of_not_ge branch30)] at h19
              by_cases branch35 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch35] at h20
                clear * - branch35 branch30 premise0 h25 h18 h17 h16 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2 h1
                omega
              · rw [max_eq_left (le_of_not_ge branch35)] at h20
                by_cases branch36 : (a ≤ (4 * m))
                · rw [max_eq_right branch36] at h20
                  by_cases branch37 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch37] at premise27
                    by_cases branch38 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch38] at premise27
                      clear * - branch35 branch29 premise27 branch27 branch0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch38)] at premise27
                      clear * - branch35 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch37)] at premise27
                    clear * - branch37 branch1 premise0 h25 h22 h17 h13 h12 h11 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch36)] at h20
                  clear * - branch36 branch35 branch29 branch27 branch0
                  omega
          · rw [max_eq_left (le_of_not_ge branch29)] at h13
            by_cases branch39 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch39] at h19
              by_cases branch40 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch40] at h20
                clear * - branch40 branch29 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch40)] at h20
                by_cases branch41 : (a ≤ (4 * m))
                · rw [max_eq_right branch41] at h20
                  by_cases branch42 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch42] at premise27
                    by_cases branch43 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch43] at premise27
                      clear * - branch42 branch40 premise27 branch27 branch1 premise0 branch0 h22 h19 h17 h16 h13 h12 h6 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch43)] at premise27
                      clear * - branch40 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch42)] at premise27
                    by_cases branch44 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch44] at premise27
                      clear * - branch44 premise27 branch27 branch1 premise0 branch0 h22 h19 h17 h16 h13 h12 h6 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch44)] at premise27
                      clear * - premise27 branch27 branch1 h25 h22 h19 h17 h16 h13 h12 h11 h8 h7 h6 h5 h3
                      omega
                · rw [max_eq_left (le_of_not_ge branch41)] at h20
                  clear * - branch41 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                  omega
            · rw [min_eq_right (le_of_not_ge branch39)] at h19
              by_cases branch45 : ((4 * m) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch45] at h20
                clear * - branch45 branch29 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                omega
              · rw [max_eq_left (le_of_not_ge branch45)] at h20
                by_cases branch46 : (a ≤ (4 * m))
                · rw [max_eq_right branch46] at h20
                  by_cases branch47 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
                  · rw [min_eq_left branch47] at premise27
                    by_cases branch48 : (0 ≤ ((0 + h) - (2 * m)))
                    · rw [min_eq_left branch48] at premise27
                      clear * - branch47 branch45 premise27 branch27 premise0 branch0 h10 h9 h6
                      omega
                    · rw [min_eq_right (le_of_not_ge branch48)] at premise27
                      clear * - branch45 premise27
                      omega
                  · rw [min_eq_right (le_of_not_ge branch47)] at premise27
                    by_cases branch49 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
                    · rw [min_eq_left branch49] at premise27
                      clear * - premise27 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                      omega
                    · rw [min_eq_right (le_of_not_ge branch49)] at premise27
                      clear * - branch49 premise27 branch1 premise0 h25 h22 h17 h13 h12 h11 h9 h8 h7 h6 h5 h3
                      omega
                · rw [max_eq_left (le_of_not_ge branch46)] at h20
                  clear * - branch46 branch27 premise0 h25 h17 h13 h12 h9 h8 h7 h6 h5 h3
                  omega
        · rw [max_eq_left (le_of_not_ge branch28)] at h8
          clear * - branch28 branch27 branch0 h6
          omega
      · clear h23
        clear * - branch27 branch0 h6 h5
        omega
  · clear h14
    by_cases branch50 : ((4 * R) ≠ (0 + (4 * T)))
    · obtain ⟨premise50_0,premise50_1⟩ := h21 branch50
      clear h21
      by_cases branch51 : (m > 0)
      · have premise51 := h23 branch51
        clear h23
        by_cases branch52 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch52] at h8
          clear * - branch51 branch0 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch52)] at h8
          clear * - branch51 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
      · clear h23
        by_cases branch53 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch53] at h8
          clear * - branch51 h25 h16 h15 h12 h9 h8 h7 h6 h5 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch53)] at h8
          clear * - h25 h16 h15 h12 h9 h8 h7 h6 h4 h1
          omega
    · clear h21
      by_cases branch54 : (m > 0)
      · have premise54 := h23 branch54
        clear h23
        by_cases branch55 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch55] at h8
          clear * - branch54 branch0 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch55)] at h8
          clear * - branch54 h25 h16 h15 h12 h9 h8 h7 h6 h1
          omega
      · clear h23
        by_cases branch56 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch56] at h8
          clear * - branch54 h25 h16 h15 h12 h9 h8 h7 h6 h5 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch56)] at h8
          clear * - h25 h16 h15 h12 h9 h8 h7 h6 h4 h1
          omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.AlphaSmallLocal

end Merged_NativeAlphaSmallLocal6407

-- merged module NativeAlphaSmallRows6407
section Merged_NativeAlphaSmallRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open AlphaSmallLocal
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The signed orders required by the small-power terminal row. -/
structure AlphaSmallRows
    (o g a h y m k P loss R T θ g₁ z d₂ wp zd yd i e : ℤ) : Prop where
  site : (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)
  a_nonnegative : 0≤ a
  first_lower : -i≤ o
  middle_lower : -i≤ h
  first_factor : a+h=2*o+y
  wronskian : θ=o+2*g
  pole_nonnegative : 0≤ m
  effective_pole : m≤2*θ
  determinant : 2*((m+1)/2)-2*i≤ k
  shift_loss : loss≤ max 0 (2*m-θ)+2*i
  source_order : z=0 ∨ z=1
  G_nonnegative : 0≤ g₁
  reduced : g₁=0 ∨ zd=0
  second_factor : o=2*d₂+z
  denominator_root : 0< zd → z=0
  polar : θ-m<(m+1)/2 → θ-m-i-a=2*R
  cross_nonnegative : 0≤ wp
  cross_factor : P=d₂+2*wp
  cross_payer : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ P
  denominator_nonnegative : 0≤ yd
  triangle : min wp (g₁+yd)≤ g+zd
  companion : zd+R=g₁+T
  node_roots : e=1 → y=(if 0< g then 1 else 0) ∧ z=(if 0< g₁ then 1 else 0)
  separate : 4*R≠e+4*T →
    (let cutoff := max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h));
     (-cutoff≤4*R ∧ -cutoff≤ e+4*T))
  minimum : 0< m →
    min (3*(e-i)) (min (e+2*(e-i)+h-2*m) (a+3*e+z+4*(R-g₁)))≤ a+4*(e-i)-4*m

theorem alpha_small_scalar
    (o g a h y m k P loss R T θ g₁ z d₂ wp zd yd i e H nr : ℤ)
    (B : AlphaSmallRows o g a h y m k P loss R T θ g₁ z d₂ wp zd yd i e)
    (Hcase : H=1 ∨ H=2 ∨ H=4) (power : g₁=H*nr) :
    2*loss≤2*k+P+d₂+H*(nr-nr%2)+10*i := by
  rcases B with ⟨site,an,ol,hl,ofac,qt,mn,mt,kl,ul,zo,gn,red,fact,zunit,polar,wn,wfac,pay,
    ydn,tri,comp,roots,sep,minimum⟩
  let ep := (m+1)/2
  let pb := (max 0 (θ-ep-h-i)+1)/2
  rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let Pi := max a (max (4*m) (2*m+a-h))
    have hs : 4*R≠0+4*T→4*R≥-Pi ∧ 0+4*T≥-Pi := by
      simpa only [Pi,mul_zero,add_zero,sub_zero,zero_add] using sep
    have hm : 0< m→ a+0-4*m≥ min 0 (min (0+h-2*m) (a+0+z+4*(R-g₁))) := by
      simpa only [sub_zero,zero_sub,mul_zero,add_zero,zero_add] using minimum
    have eq : zd+R=g₁+T := comp
    rcases Hcase with rfl|rfl|rfl
    · have gmod : g₁%1=0 := by omega
      let charge := 1*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-1≤ charge := by omega
      have row := exterior_1 o g a h m k P loss R T θ ep pb g₁ z d₂ wp Pi zd yd charge
        an (by omega) (by omega) qt mn mt rfl (by omega) (by simpa only [mul_zero,add_zero] using ul) zo gn red fact rfl
        (by simpa only [sub_zero] using polar) wn wfac (by simpa only [pb,ep,sub_zero] using pay) ydn tri rfl hs eq hm gmod c0 c1
      dsimp only [charge] at row
      omega
    · have gmod : g₁%2=0 := by omega
      let charge := 2*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-2≤ charge := by omega
      have row := exterior_2 o g a h m k P loss R T θ ep pb g₁ z d₂ wp Pi zd yd charge
        an (by omega) (by omega) qt mn mt rfl (by omega) (by simpa only [mul_zero,add_zero] using ul) zo gn red fact rfl
        (by simpa only [sub_zero] using polar) wn wfac (by simpa only [pb,ep,sub_zero] using pay) ydn tri rfl hs eq hm gmod c0 c1
      dsimp only [charge] at row
      omega
    · have gmod : g₁%4=0 := by omega
      let charge := 4*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-4≤ charge := by omega
      have row := exterior_4 o g a h m k P loss R T θ ep pb g₁ z d₂ wp Pi zd yd charge
        an (by omega) (by omega) qt mn mt rfl (by omega) (by simpa only [mul_zero,add_zero] using ul) zo gn red fact rfl
        (by simpa only [sub_zero] using polar) wn wfac (by simpa only [pb,ep,sub_zero] using pay) ydn tri rfl hs eq hm gmod c0 c1
      dsimp only [charge] at row
      omega
  · have yy := (roots rfl).2
    have hm : 0< m→ a+4-4*m≥ min 3 (min (3+h-2*m) (a+3+z+4*(R-g₁))) := by
      norm_num at minimum ⊢
      exact minimum
    rcases Hcase with rfl|rfl|rfl
    · have gmod : g₁%1=0 := by omega
      let charge := 1*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-1≤ charge := by omega
      have row := high_1 o g a h m k P loss R θ ep pb g₁ z d₂ wp zd yd charge
        an (by omega) (by omega) qt mn mt rfl (by omega) (by simpa only [mul_zero,add_zero] using ul) gn fact zunit rfl
        (by simpa only [sub_zero] using polar) yy wn wfac (by simpa only [pb,ep,sub_zero] using pay) ydn tri hm gmod c0 c1
      dsimp only [charge] at row
      omega
    · have gmod : g₁%2=0 := by omega
      let charge := 2*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-2≤ charge := by omega
      have row := high_2 o g a h m k P loss R θ ep pb g₁ z d₂ wp zd yd charge
        an (by omega) (by omega) qt mn mt rfl (by omega) (by simpa only [mul_zero,add_zero] using ul) gn fact zunit rfl
        (by simpa only [sub_zero] using polar) yy wn wfac (by simpa only [pb,ep,sub_zero] using pay) ydn tri hm gmod c0 c1
      dsimp only [charge] at row
      omega
    · have gmod : g₁%4=0 := by omega
      let charge := 4*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-4≤ charge := by omega
      have row := high_4 o g a h m k P loss R θ ep pb g₁ z d₂ wp zd yd charge
        an (by omega) (by omega) qt mn mt rfl (by omega) (by simpa only [mul_zero,add_zero] using ul) gn fact zunit rfl
        (by simpa only [sub_zero] using polar) yy wn wfac (by simpa only [pb,ep,sub_zero] using pay) ydn tri hm gmod c0 c1
      have source := (roots rfl).1
      have aSourceLo : 2*o≤ a+h := by split_ifs at source <;> omega
      have row := row aSourceLo
      dsimp only [charge] at row
      omega
  · have yy := (roots rfl).1
    have hm : 0< m→ a+0-4*m≥ min 0 (min (1+h-2*m) (a+3+z+4*(R-g₁))) := by
      simpa only [sub_self,mul_zero,add_zero,zero_add,Int.mul_one] using minimum
    rcases Hcase with rfl|rfl|rfl
    · have gmod : g₁%1=0 := by omega
      let charge := 1*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-1≤ charge := by omega
      have row := low_1 o g a h y m k P loss R θ ep pb g₁ z d₂ wp charge
        an hl ofac qt mn mt rfl (by omega) (by omega) zo gn fact rfl
        (by simpa only [sub_zero] using polar) yy wn wfac (by simpa only [pb,ep,sub_zero] using pay) hm gmod c0 c1
      dsimp only [charge] at row
      omega
    · have gmod : g₁%2=0 := by omega
      let charge := 2*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-2≤ charge := by omega
      have row := low_2 o g a h y m k P loss R θ ep pb g₁ z d₂ wp charge
        an hl ofac qt mn mt rfl (by omega) (by omega) zo gn fact rfl
        (by simpa only [sub_zero] using polar) yy wn wfac (by simpa only [pb,ep,sub_zero] using pay) hm gmod c0 c1
      dsimp only [charge] at row
      omega
    · have gmod : g₁%4=0 := by omega
      let charge := 4*(nr-nr%2)
      have c0 : 0≤ charge := by omega
      have c1 : g₁-4≤ charge := by omega
      have row := low_4 o g a h y m k P loss R θ ep pb g₁ z d₂ wp charge
        an hl ofac qt mn mt rfl (by omega) (by omega) zo gn fact rfl
        (by simpa only [sub_zero] using polar) yy wn wfac (by simpa only [pb,ep,sub_zero] using pay) hm gmod c0 c1
      dsimp only [charge] at row
      omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativeAlphaSmallRows6407
