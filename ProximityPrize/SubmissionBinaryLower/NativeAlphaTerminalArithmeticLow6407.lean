import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace B6407TerminalOrderArithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option Elab.async false

theorem term_low_small (o g a h yy m k P loss R th ep pb g1 zz e2 wp Pi zd yd kap j w fw x sc cost charge : ℤ)
    (h0 : (charge ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h2 : (((g1 % 16) ≠ 0) → (charge ≥ (g1 - 8))))
    (h3 : (a ≥ 0))
    (h4 : (h ≥ -1))
    (h5 : ((a + h) = ((2 * o) + yy)))
    (h6 : (th = (o + (2 * g))))
    (h7 : (m ≥ 0))
    (h8 : (m ≤ (2 * th)))
    (h9 : (ep = ((m + 1) / 2)))
    (h10 : (k ≥ ((2 * ep) - 2)))
    (h11 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h12 : ((yy = 0) ∨ (yy = 1)))
    (h13 : ((zz = 0) ∨ (zz = 1)))
    (h14 : (zd ≥ 0))
    (h15 : (o = ((2 * e2) + zz)))
    (h16 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h17 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h18 : (P = (e2 + (2 * wp))))
    (h19 : (P ≥ (g - 1 - R - pb)))
    (h20 : (yd ≥ 0))
    (h21 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h22 : (Pi = (max (a + 3) (max ((4 * m) + 3) (((2 * m) + a + 2) - h)))))
    (h23 : ((4 * R) ≥ (-(Pi + 0))))
    (h24 : (k = (2 * kap)))
    (h25 : (j = (a + (2 * R))))
    (h26 : (fw = (w - o - g)))
    (h27 : (fw = (wp + (R - g1))))
    (h28 : (j ≥ (min kap w)))
    (h29 : (w ≥ (min kap j)))
    (h30 : (x = (e2 + wp)))
    (h31 : (sc = ((k + R) - g1)))
    (h32 : (cost = (loss - k)))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 184)) := by
  by_cases branch0 : ((g1 % 16) ≠ 0)
  · have premise0 := h2 branch0
    clear h2
    by_cases branch1 : (ep > (th - m))
    · have premise1 := h17 branch1
      clear h17
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h11
        by_cases branch3 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch3] at h16
          by_cases branch4 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch4] at h21
            by_cases branch5 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch5] at h22
              by_cases branch6 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch6] at h22
                by_cases branch7 : (kap ≤ w)
                · rw [min_eq_left branch7] at h28
                  clear * - premise1 branch1 h28 h25 h24 h10
                  omega
                · rw [min_eq_right (le_of_not_ge branch7)] at h28
                  by_cases branch8 : (kap ≤ j)
                  · rw [min_eq_left branch8] at h29
                    clear * - branch7 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch8)] at h29
                    clear * - premise1 premise0 h32 h31 h30 h29 h27 h26 h25 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h8 h6 h4 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h22
                clear * - branch5 branch3 premise1 branch1 h23 h22 h9 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h22
              by_cases branch9 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch9] at h22
                by_cases branch10 : (kap ≤ w)
                · rw [min_eq_left branch10] at h28
                  clear * - premise1 branch1 h28 h25 h24 h10
                  omega
                · rw [min_eq_right (le_of_not_ge branch10)] at h28
                  by_cases branch11 : (kap ≤ j)
                  · rw [min_eq_left branch11] at h29
                    clear * - branch10 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch11)] at h29
                    clear * - premise1 premise0 h32 h31 h30 h29 h27 h26 h25 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h8 h6 h4 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch9)] at h22
                clear * - branch9 branch3 premise1 branch1 h23 h22 h9 h4
                omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h21
            clear * - branch3 premise1 branch1 h32 h31 h30 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h4 h3 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h16
          by_cases branch12 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch12] at h21
            by_cases branch13 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch13] at h22
              by_cases branch14 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch14] at h22
                clear * - branch13 branch3 premise1 branch1 h23 h22 h9 h8
                omega
              · rw [max_eq_left (le_of_not_ge branch14)] at h22
                clear * - branch13 premise1 branch1 h23 h22 h9 h8 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch13)] at h22
              by_cases branch15 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch15] at h22
                by_cases branch16 : (kap ≤ w)
                · rw [min_eq_left branch16] at h28
                  clear * - premise1 branch1 h28 h25 h24 h10
                  omega
                · rw [min_eq_right (le_of_not_ge branch16)] at h28
                  by_cases branch17 : (kap ≤ j)
                  · rw [min_eq_left branch17] at h29
                    clear * - branch16 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch17)] at h29
                    clear * - premise1 premise0 h32 h31 h30 h29 h27 h26 h25 h19 h18 h16 h15 h13 h11 h10 h9 h8 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch15)] at h22
                clear * - branch15 premise1 branch1 h23 h22 h9 h8
                omega
          · rw [min_eq_right (le_of_not_ge branch12)] at h21
            clear * - premise1 branch1 h32 h31 h30 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h11
        clear * - branch2 branch1 h9 h8
        omega
    · clear h17
      by_cases branch18 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch18] at h11
        by_cases branch19 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch19] at h16
          by_cases branch20 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch20] at h21
            by_cases branch21 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch21] at h22
              by_cases branch22 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch22] at h22
                by_cases branch23 : (kap ≤ w)
                · rw [min_eq_left branch23] at h28
                  clear * - branch23 branch19 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch23)] at h28
                  by_cases branch24 : (kap ≤ j)
                  · rw [min_eq_left branch24] at h29
                    clear * - branch23 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch24)] at h29
                    clear * - branch1 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h4 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch22)] at h22
                clear * - branch22 branch19 branch18 h9 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch21)] at h22
              by_cases branch25 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch25] at h22
                by_cases branch26 : (kap ≤ w)
                · rw [min_eq_left branch26] at h28
                  clear * - branch26 branch21 branch19 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h6 h4 h3 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch26)] at h28
                  by_cases branch27 : (kap ≤ j)
                  · rw [min_eq_left branch27] at h29
                    clear * - branch26 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch27)] at h29
                    clear * - branch1 premise0 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h6 h4 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch25)] at h22
                clear * - branch25 branch21 branch19 branch18 h9 h3
                omega
          · rw [min_eq_right (le_of_not_ge branch20)] at h21
            by_cases branch28 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch28] at h22
              by_cases branch29 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch29] at h22
                clear * - branch19 branch18 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch29)] at h22
                clear * - branch29 branch19 branch18 h9 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch28)] at h22
              by_cases branch30 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch30] at h22
                clear * - branch28 branch19 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch30)] at h22
                clear * - branch30 branch28 branch19 branch18 h9 h3
                omega
        · rw [max_eq_left (le_of_not_ge branch19)] at h16
          by_cases branch31 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch31] at h21
            by_cases branch32 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch32] at h22
              by_cases branch33 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch33] at h22
                by_cases branch34 : (kap ≤ w)
                · rw [min_eq_left branch34] at h28
                  clear * - branch34 branch33 branch19 branch1 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch34)] at h28
                  by_cases branch35 : (kap ≤ j)
                  · rw [min_eq_left branch35] at h29
                    clear * - branch34 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch35)] at h29
                    clear * - branch33 branch32 branch19 branch1 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h6 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch33)] at h22
                by_cases branch36 : (kap ≤ w)
                · rw [min_eq_left branch36] at h28
                  clear * - branch36 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch36)] at h28
                  by_cases branch37 : (kap ≤ j)
                  · rw [min_eq_left branch37] at h29
                    clear * - branch36 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch37)] at h29
                    clear * - branch32 branch19 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h8 h7 h6 h0
                    omega
            · rw [max_eq_left (le_of_not_ge branch32)] at h22
              by_cases branch38 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch38] at h22
                by_cases branch39 : (kap ≤ w)
                · rw [min_eq_left branch39] at h28
                  clear * - branch39 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch39)] at h28
                  by_cases branch40 : (kap ≤ j)
                  · rw [min_eq_left branch40] at h29
                    clear * - branch39 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch40)] at h29
                    clear * - branch1 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch38)] at h22
                by_cases branch41 : (kap ≤ w)
                · rw [min_eq_left branch41] at h28
                  clear * - branch41 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch41)] at h28
                  by_cases branch42 : (kap ≤ j)
                  · rw [min_eq_left branch42] at h29
                    clear * - branch41 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch42)] at h29
                    clear * - branch38 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h8 h7 h6 h0
                    omega
          · rw [min_eq_right (le_of_not_ge branch31)] at h21
            by_cases branch43 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch43] at h22
              by_cases branch44 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch44] at h22
                clear * - branch44 branch43 branch19 branch1 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch44)] at h22
                clear * - branch43 branch19 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch43)] at h22
              by_cases branch45 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch45] at h22
                clear * - h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch45)] at h22
                clear * - branch45 branch43 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h0
                omega
      · rw [max_eq_left (le_of_not_ge branch18)] at h11
        by_cases branch46 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch46] at h16
          by_cases branch47 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch47] at h21
            by_cases branch48 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch48] at h22
              by_cases branch49 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch49] at h22
                by_cases branch50 : (kap ≤ w)
                · rw [min_eq_left branch50] at h28
                  clear * - branch50 branch18 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch50)] at h28
                  by_cases branch51 : (kap ≤ j)
                  · rw [min_eq_left branch51] at h29
                    clear * - branch50 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch51)] at h29
                    clear * - branch50 branch18 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h21 h15 h14 h13 h11 h10 h9 h6 h4 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch49)] at h22
                by_cases branch52 : (kap ≤ w)
                · rw [min_eq_left branch52] at h28
                  clear * - branch52 branch18 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch52)] at h28
                  by_cases branch53 : (kap ≤ j)
                  · rw [min_eq_left branch53] at h29
                    clear * - branch52 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch53)] at h29
                    clear * - branch49 branch48 h32 h31 h30 h29 h27 h26 h25 h23 h22 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h7 h6 h0
                    omega
            · rw [max_eq_left (le_of_not_ge branch48)] at h22
              by_cases branch54 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch54] at h22
                by_cases branch55 : (kap ≤ w)
                · rw [min_eq_left branch55] at h28
                  clear * - branch55 branch18 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch55)] at h28
                  by_cases branch56 : (kap ≤ j)
                  · rw [min_eq_left branch56] at h29
                    clear * - branch55 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch56)] at h29
                    clear * - h32 h31 h30 h29 h27 h26 h25 h23 h22 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h7 h6 h4 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch54)] at h22
                by_cases branch57 : (kap ≤ w)
                · rw [min_eq_left branch57] at h28
                  clear * - branch57 branch54 branch48 branch46 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch57)] at h28
                  by_cases branch58 : (kap ≤ j)
                  · rw [min_eq_left branch58] at h29
                    clear * - branch57 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch58)] at h29
                    clear * - branch54 branch48 branch46 h32 h31 h30 h29 h27 h26 h25 h23 h22 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                    omega
          · rw [min_eq_right (le_of_not_ge branch47)] at h21
            by_cases branch59 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch59] at h22
              by_cases branch60 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch60] at h22
                clear * - h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch60)] at h22
                clear * - h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch59)] at h22
              by_cases branch61 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch61] at h22
                clear * - branch59 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch61)] at h22
                clear * - branch61 branch59 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch46)] at h16
          by_cases branch62 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch62] at h21
            by_cases branch63 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch63] at h22
              by_cases branch64 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch64] at h22
                by_cases branch65 : (kap ≤ w)
                · rw [min_eq_left branch65] at h28
                  clear * - branch65 branch64 branch46 branch18 premise0 h32 h31 h30 h27 h26 h24 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h6
                  omega
                · rw [min_eq_right (le_of_not_ge branch65)] at h28
                  by_cases branch66 : (kap ≤ j)
                  · rw [min_eq_left branch66] at h29
                    clear * - branch65 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch66)] at h29
                    clear * - branch64 branch63 branch46 branch18 premise0 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h6
                    omega
              · rw [max_eq_left (le_of_not_ge branch64)] at h22
                by_cases branch67 : (kap ≤ w)
                · rw [min_eq_left branch67] at h28
                  clear * - branch67 branch18 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch67)] at h28
                  by_cases branch68 : (kap ≤ j)
                  · rw [min_eq_left branch68] at h29
                    clear * - branch67 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch68)] at h29
                    clear * - branch63 branch46 branch18 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h7 h6 h0
                    omega
            · rw [max_eq_left (le_of_not_ge branch63)] at h22
              by_cases branch69 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch69] at h22
                by_cases branch70 : (kap ≤ w)
                · rw [min_eq_left branch70] at h28
                  clear * - branch70 branch18 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch70)] at h28
                  by_cases branch71 : (kap ≤ j)
                  · rw [min_eq_left branch71] at h29
                    clear * - branch70 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch71)] at h29
                    clear * - branch70 premise0 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch69)] at h22
                by_cases branch72 : (kap ≤ w)
                · rw [min_eq_left branch72] at h28
                  clear * - branch72 branch18 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch72)] at h28
                  by_cases branch73 : (kap ≤ j)
                  · rw [min_eq_left branch73] at h29
                    clear * - branch72 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch73)] at h29
                    clear * - branch72 branch69 premise0 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h19 h18 h16 h15 h13 h11 h7 h0
                    omega
          · rw [min_eq_right (le_of_not_ge branch62)] at h21
            by_cases branch74 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch74] at h22
              by_cases branch75 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch75] at h22
                clear * - branch75 branch74 branch46 branch18 premise0 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5
                omega
              · rw [max_eq_left (le_of_not_ge branch75)] at h22
                clear * - branch74 branch46 branch18 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch74)] at h22
              by_cases branch76 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch76] at h22
                clear * - branch46 branch18 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch76)] at h22
                clear * - branch76 branch46 branch18 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h0
                omega
  · clear h2
    by_cases branch77 : (ep > (th - m))
    · have premise77 := h17 branch77
      clear h17
      by_cases branch78 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch78] at h11
        by_cases branch79 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch79] at h16
          by_cases branch80 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch80] at h21
            by_cases branch81 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch81] at h22
              by_cases branch82 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch82] at h22
                by_cases branch83 : (kap ≤ w)
                · rw [min_eq_left branch83] at h28
                  clear * - premise77 branch77 h28 h25 h24 h10
                  omega
                · rw [min_eq_right (le_of_not_ge branch83)] at h28
                  by_cases branch84 : (kap ≤ j)
                  · rw [min_eq_left branch84] at h29
                    clear * - branch83 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch84)] at h29
                    clear * - branch81 premise77 h32 h31 h30 h29 h27 h26 h25 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h8 h6 h4 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch82)] at h22
                clear * - branch81 branch79 premise77 branch77 h23 h22 h9 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch81)] at h22
              by_cases branch85 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch85] at h22
                by_cases branch86 : (kap ≤ w)
                · rw [min_eq_left branch86] at h28
                  clear * - premise77 branch77 h28 h25 h24 h10
                  omega
                · rw [min_eq_right (le_of_not_ge branch86)] at h28
                  by_cases branch87 : (kap ≤ j)
                  · rw [min_eq_left branch87] at h29
                    clear * - branch86 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch87)] at h29
                    clear * - premise77 branch0 h32 h31 h30 h29 h28 h27 h26 h25 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h4 h3 h1 h0
                    by_contra failed_goal
                    have integer_choices : ((zz = 0)) ∨ ((zz = 1)) := by omega
                    rcases integer_choices with chosen | chosen
                    · have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by omega
                      have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by omega
                      have given_2 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by omega
                      have given_3 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by omega
                      have given_4 : (cost + k - loss) ≤ (0:ℤ) := by omega
                      have given_7 : (R + k - g1 - sc) ≤ (0:ℤ) := by omega
                      have given_9 : (e2 + wp - x) ≤ (0:ℤ) := by omega
                      have given_10 : (j - w) ≤ (0:ℤ) := by omega
                      have given_11 : (w - j) ≤ (0:ℤ) := by omega
                      have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by omega
                      have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by omega
                      have given_14 : (fw + o + g - w) ≤ (0:ℤ) := by omega
                      have given_15 : (w - fw - o - g) ≤ (0:ℤ) := by omega
                      have given_16 : (j - a - 2*R) ≤ (0:ℤ) := by omega
                      have given_17 : (a + 2*R - j) ≤ (0:ℤ) := by omega
                      have given_18 : (g - R - P - pb) ≤ (1:ℤ) := by omega
                      have given_19 : (P - e2 - 2*wp) ≤ (0:ℤ) := by omega
                      have given_20 : (e2 + 2*wp - P) ≤ (0:ℤ) := by omega
                      have given_21 : (pb - (((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by omega
                      have given_23 : (o - 2*e2 - zz) ≤ (0:ℤ) := by omega
                      have given_25 : (th + loss - 2*m) ≤ (2:ℤ) := by omega
                      have given_26 : (2*ep - k) ≤ (2:ℤ) := by omega
                      have given_28 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by omega
                      have given_29 : (m - 2*th) ≤ (0:ℤ) := by omega
                      have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by omega
                      have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by omega
                      have given_32 : (0 - h) ≤ (1:ℤ) := by omega
                      have given_33 : (0 - a) ≤ (0:ℤ) := by omega
                      have given_34 : (g1 - charge) ≤ (16:ℤ) := by omega
                      have given_35 : (0 - charge) ≤ (0:ℤ) := by omega
                      have given_36 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-185:ℤ) := by omega
                      have given_37 : (zz) ≤ (0:ℤ) := by omega
                      have given_40 : (ep + h + 2*(((th - ep - h - 1) + 1) / 2) - th) ≤ (0:ℤ) := by omega
                      have given_43 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by omega
                      have cut_0_strict : ((g1 / 16)) < (2:ℤ) := by
                        linarith only [given_32, given_34, given_23, given_40, given_9, given_37, given_25, given_21, given_3, given_17, given_29, given_19, given_7, given_33, given_43, given_18, given_26, given_0, given_4, given_36, given_28, given_15, given_10, given_12]
                      have cut_0 : ((g1 / 16)) ≤ (1:ℤ) := by omega
                      have cut_1_strict : (pb) < (1:ℤ) := by
                        linarith only [given_19, given_15, given_32, given_7, given_23, given_34, given_33, given_36, given_4, given_43, given_26, given_25, given_10, given_9, given_0, given_37, given_18, given_21, given_28, given_35, given_40, given_17, given_12]
                      have cut_1 : (pb) ≤ (0:ℤ) := by omega
                      have cut_2_strict : (0 - (g1 / 16)) < (0:ℤ) := by
                        linarith only [given_32, given_15, given_9, given_4, given_40, given_25, given_18, given_35, given_12, given_28, given_23, given_19, given_7, given_17, given_26, given_37, given_33, given_29, given_21, given_2, given_43, given_0, given_10, given_36]
                      have cut_2 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by omega
                      have cut_3_strict : (0 - pb) < (1:ℤ) := by
                        linarith only [given_26, given_15, given_23, given_9, given_10, given_25, given_43, given_33, given_7, given_34, given_29, given_12, given_36, given_37, given_17, given_28, given_18, given_35, given_19, given_0, given_4]
                      have cut_3 : (0 - pb) ≤ (0:ℤ) := by omega
                      have cut_4_strict : (R + P + pb - g) < (1:ℤ) := by
                        linarith only [given_10, given_40, given_33, given_19, given_32, given_21, given_15, given_26, given_23, given_12, given_36, given_29, given_43, given_4, given_37, given_35, given_28, given_7, given_0, given_9, given_17, given_25, given_34]
                      have cut_4 : (R + P + pb - g) ≤ (0:ℤ) := by omega
                      have cut_5_strict : (th) < (11:ℤ) := by
                        linarith only [given_7, given_13, given_37, given_43, given_4, given_30, given_26, given_35, given_16, given_2, given_28, given_36, given_25, given_23, given_1, cut_1, given_19, given_18, given_14, cut_0, given_11, given_9]
                      have cut_5 : (th) ≤ (10:ℤ) := by omega
                      have cut_6_strict : (0 - th) < (-10:ℤ) := by
                        linarith only [cut_3, given_20, given_37, given_15, given_10, given_23, given_17, given_12, cut_4, cut_2, given_31, given_3, given_0, given_33, given_29]
                      have cut_6 : (0 - th) ≤ (-11:ℤ) := by omega
                      linarith only [cut_5, cut_6]
                    · have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by omega
                      have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by omega
                      have given_2 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by omega
                      have given_3 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by omega
                      have given_4 : (cost + k - loss) ≤ (0:ℤ) := by omega
                      have given_6 : (g1 + sc - R - k) ≤ (0:ℤ) := by omega
                      have given_7 : (R + k - g1 - sc) ≤ (0:ℤ) := by omega
                      have given_8 : (x - e2 - wp) ≤ (0:ℤ) := by omega
                      have given_9 : (e2 + wp - x) ≤ (0:ℤ) := by omega
                      have given_10 : (j - w) ≤ (0:ℤ) := by omega
                      have given_11 : (w - j) ≤ (0:ℤ) := by omega
                      have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by omega
                      have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by omega
                      have given_14 : (fw + o + g - w) ≤ (0:ℤ) := by omega
                      have given_15 : (w - fw - o - g) ≤ (0:ℤ) := by omega
                      have given_16 : (j - a - 2*R) ≤ (0:ℤ) := by omega
                      have given_17 : (a + 2*R - j) ≤ (0:ℤ) := by omega
                      have given_18 : (g - R - P - pb) ≤ (1:ℤ) := by omega
                      have given_19 : (P - e2 - 2*wp) ≤ (0:ℤ) := by omega
                      have given_21 : (pb - (((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by omega
                      have given_23 : (o - 2*e2 - zz) ≤ (0:ℤ) := by omega
                      have given_24 : (2*e2 + zz - o) ≤ (0:ℤ) := by omega
                      have given_25 : (th + loss - 2*m) ≤ (2:ℤ) := by omega
                      have given_26 : (2*ep - k) ≤ (2:ℤ) := by omega
                      have given_27 : (ep - ((m + 1) / 2)) ≤ (0:ℤ) := by omega
                      have given_28 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by omega
                      have given_29 : (m - 2*th) ≤ (0:ℤ) := by omega
                      have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by omega
                      have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by omega
                      have given_32 : (0 - h) ≤ (1:ℤ) := by omega
                      have given_33 : (0 - a) ≤ (0:ℤ) := by omega
                      have given_34 : (g1 - charge) ≤ (16:ℤ) := by omega
                      have given_35 : (0 - charge) ≤ (0:ℤ) := by omega
                      have given_36 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-185:ℤ) := by omega
                      have given_37 : (zz) ≤ (1:ℤ) := by omega
                      have given_38 : (0 - zz) ≤ (-1:ℤ) := by omega
                      have given_40 : (ep + h + 2*(((th - ep - h - 1) + 1) / 2) - th) ≤ (0:ℤ) := by omega
                      have given_43 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by omega
                      have cut_0_strict : ((g1 / 16)) < (2:ℤ) := by
                        linarith only [given_33, given_23, given_32, given_15, given_43, given_10, given_26, given_12, given_19, given_3, given_29, given_36, given_4, given_21, given_18, given_9, given_28, given_7, given_0, given_34, given_37, given_17, given_40, given_25]
                      have cut_0 : ((g1 / 16)) ≤ (1:ℤ) := by omega
                      have cut_1_strict : (sc) < (-1:ℤ) := by
                        linarith only [given_30, given_13, given_1, given_16, given_32, given_25, given_18, given_43, given_21, given_34, given_23, given_36, given_9, given_19, given_40, given_37, given_33, given_35, given_6, given_11, given_4, given_26, given_28, given_14]
                      have cut_1 : (sc) ≤ (-2:ℤ) := by omega
                      have cut_2_strict : (pb) < (2:ℤ) := by
                        linarith only [given_18, given_28, given_21, given_35, given_33, given_32, given_12, given_23, given_15, given_34, given_26, given_4, given_37, given_40, given_43, given_19, given_36, given_7, given_0, given_25, given_17, given_10, given_9]
                      have cut_2 : (pb) ≤ (1:ℤ) := by omega
                      have cut_3_strict : (0 - R) < (9:ℤ) := by
                        linarith only [given_17, given_32, given_23, given_30, given_25, given_10, given_4, given_43, given_36, given_9, given_28, given_18, given_21, given_12, given_19, given_15, given_37, given_26, given_29, given_35, given_34, given_40, given_0, given_7]
                      have cut_3 : (0 - R) ≤ (8:ℤ) := by omega
                      have cut_4_strict : (0 - (g1 / 16)) < (0:ℤ) := by
                        linarith only [given_33, given_23, given_43, given_35, given_15, given_12, given_40, given_21, given_26, given_17, given_28, given_18, given_9, given_2, given_4, given_19, given_32, given_10, given_29, given_0, given_25, given_7, given_37, given_36]
                      have cut_4 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by omega
                      have cut_5_strict : (k - 2*ep) < (-1:ℤ) := by
                        linarith only [given_29, given_35, given_17, given_28, given_7, given_36, given_32, given_21, given_33, given_19, given_34, given_43, given_37, given_25, given_18, given_23, given_12, given_40, given_0, given_4, given_10, given_9, given_15]
                      have cut_5 : (k - 2*ep) ≤ (-2:ℤ) := by omega
                      have cut_6_strict : (2*((m + 1) / 2) - m) < (1:ℤ) := by
                        linarith only [given_37, given_28, given_19, given_29, given_33, given_4, given_21, given_36, given_34, given_40, given_23, given_18, given_26, given_9, given_35, given_7, given_12, given_15, given_17, given_25, given_32, given_10, given_0]
                      have cut_6 : (2*((m + 1) / 2) - m) ≤ (0:ℤ) := by omega
                      have cut_7_strict : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) < (-11:ℤ) := by
                        linarith only [given_2, given_36, given_34]
                      have cut_7 : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) ≤ (-12:ℤ) := by omega
                      have cut_8_strict : (pb) < (1:ℤ) := by
                        linarith only [given_18, cut_7, given_4, given_40, given_26, given_23, given_32, given_19, given_43, given_9, given_31, given_25, given_15, given_28, given_10, cut_4, given_7, given_21, given_3, given_0, given_37, cut_1, given_12, given_17]
                      have cut_8 : (pb) ≤ (0:ℤ) := by omega
                      have cut_9_strict : (0 - sc) < (4:ℤ) := by
                        linarith only [given_23, given_9, given_2, given_15, given_10, given_4, given_26, given_43, given_35, given_25, given_31, cut_0, given_36, cut_3, given_28, given_37, given_7, given_17, given_0, given_12, given_29]
                      have cut_9 : (0 - sc) ≤ (3:ℤ) := by omega
                      have cut_10_strict : (0 - x) < (-4:ℤ) := by
                        linarith only [given_10, given_33, cut_2, given_19, given_9, given_15, given_37, given_12, given_3, given_23, cut_4, given_18, given_17]
                      have cut_10 : (0 - x) ≤ (-5:ℤ) := by omega
                      linarith only [given_2, cut_5, given_13, given_4, given_11, given_27, cut_0, given_19, given_1, given_8, cut_8, cut_9, given_36, cut_10, given_16, given_35, given_18, given_38, given_24, cut_6, given_30, given_25, given_14, given_6]
              · rw [max_eq_left (le_of_not_ge branch85)] at h22
                clear * - branch85 branch79 premise77 branch77 h23 h22 h9 h4
                omega
          · rw [min_eq_right (le_of_not_ge branch80)] at h21
            clear * - premise77 branch77 h32 h31 h30 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch79)] at h16
          by_cases branch88 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch88] at h21
            by_cases branch89 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch89] at h22
              by_cases branch90 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch90] at h22
                clear * - branch89 branch79 premise77 branch77 h23 h22 h9 h8
                omega
              · rw [max_eq_left (le_of_not_ge branch90)] at h22
                clear * - branch89 premise77 branch77 h23 h22 h9 h8 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch89)] at h22
              by_cases branch91 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch91] at h22
                by_cases branch92 : (kap ≤ w)
                · rw [min_eq_left branch92] at h28
                  clear * - premise77 branch77 h28 h25 h24 h10
                  omega
                · rw [min_eq_right (le_of_not_ge branch92)] at h28
                  by_cases branch93 : (kap ≤ j)
                  · rw [min_eq_left branch93] at h29
                    clear * - branch92 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch93)] at h29
                    clear * - premise77 branch0 h32 h31 h30 h29 h28 h27 h26 h25 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h3 h1 h0
                    by_contra failed_goal
                    have integer_choices : ((zz = 0)) ∨ ((zz = 1)) := by omega
                    rcases integer_choices with chosen | chosen
                    · have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by omega
                      have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by omega
                      have given_2 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by omega
                      have given_3 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by omega
                      have given_4 : (cost + k - loss) ≤ (0:ℤ) := by omega
                      have given_7 : (R + k - g1 - sc) ≤ (0:ℤ) := by omega
                      have given_9 : (e2 + wp - x) ≤ (0:ℤ) := by omega
                      have given_10 : (j - w) ≤ (0:ℤ) := by omega
                      have given_11 : (w - j) ≤ (0:ℤ) := by omega
                      have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by omega
                      have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by omega
                      have given_14 : (fw + o + g - w) ≤ (0:ℤ) := by omega
                      have given_15 : (w - fw - o - g) ≤ (0:ℤ) := by omega
                      have given_16 : (j - a - 2*R) ≤ (0:ℤ) := by omega
                      have given_17 : (a + 2*R - j) ≤ (0:ℤ) := by omega
                      have given_18 : (g - R - P - pb) ≤ (1:ℤ) := by omega
                      have given_19 : (P - e2 - 2*wp) ≤ (0:ℤ) := by omega
                      have given_20 : (e2 + 2*wp - P) ≤ (0:ℤ) := by omega
                      have given_21 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by omega
                      have given_22 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by omega
                      have given_23 : (o - 2*e2 - zz) ≤ (0:ℤ) := by omega
                      have given_24 : (2*e2 + zz - o) ≤ (0:ℤ) := by omega
                      have given_25 : (th + loss - 2*m) ≤ (2:ℤ) := by omega
                      have given_26 : (2*ep - k) ≤ (2:ℤ) := by omega
                      have given_28 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by omega
                      have given_29 : (m - 2*th) ≤ (0:ℤ) := by omega
                      have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by omega
                      have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by omega
                      have given_32 : (0 - a) ≤ (0:ℤ) := by omega
                      have given_33 : (g1 - charge) ≤ (16:ℤ) := by omega
                      have given_34 : (0 - charge) ≤ (0:ℤ) := by omega
                      have given_35 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-185:ℤ) := by omega
                      have given_36 : (zz) ≤ (0:ℤ) := by omega
                      have given_37 : (0 - zz) ≤ (0:ℤ) := by omega
                      have given_39 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by omega
                      have given_40 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by omega
                      have given_42 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by omega
                      have cut_0_strict : ((g1 / 16)) < (2:ℤ) := by
                        linarith only [given_42, given_33, given_28, given_19, given_23, given_35, given_39, given_21, given_32, given_25, given_36, given_15, given_9, given_18, given_3, given_0, given_4, given_26, given_7, given_17, given_12, given_29, given_10]
                      have cut_0 : ((g1 / 16)) ≤ (1:ℤ) := by omega
                      have cut_1_strict : (pb) < (1:ℤ) := by
                        linarith only [given_39, given_21]
                      have cut_1 : (pb) ≤ (0:ℤ) := by omega
                      have cut_2_strict : (0 - R) < (8:ℤ) := by
                        linarith only [given_9, given_25, given_4, given_30, given_39, given_18, given_35, given_28, given_17, given_12, given_10, given_29, given_21, given_19, given_34, given_36, given_42, given_15, given_0, given_33, given_23, given_26, given_7]
                      have cut_2 : (0 - R) ≤ (7:ℤ) := by omega
                      have cut_3_strict : (0 - (g1 / 16)) < (0:ℤ) := by
                        linarith only [given_9, given_21, given_32, given_29, given_23, given_12, given_39, given_7, given_34, given_2, given_36, given_15, given_26, given_25, given_28, given_10, given_17, given_42, given_18, given_19, given_35, given_4, given_0]
                      have cut_3 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by omega
                      have cut_4_strict : (R + P + pb - g) < (1:ℤ) := by
                        linarith only [given_34, given_9, given_32, given_26, given_21, given_33, given_36, given_7, given_0, given_4, given_25, given_42, given_23, given_10, given_15, given_19, given_29, given_17, given_35, given_28, given_12, given_39]
                      have cut_4 : (R + P + pb - g) ≤ (0:ℤ) := by omega
                      have cut_5_strict : (2*th - m) < (1:ℤ) := by
                        linarith only [given_32, given_4, given_7, given_25, given_12, given_39, given_36, given_33, given_28, given_21, given_17, given_23, given_19, given_34, given_15, given_9, given_42, given_18, given_10, given_0, given_35, given_26]
                      have cut_5 : (2*th - m) ≤ (0:ℤ) := by omega
                      have cut_6_strict : (th) < (11:ℤ) := by
                        linarith only [given_1, given_37, given_24, given_19, cut_5, given_30, given_14, given_2, cut_0, cut_2, given_11, given_16, given_13, cut_1, given_18]
                      have cut_6 : (th) ≤ (10:ℤ) := by omega
                      have cut_7_strict : (0 - th) < (-10:ℤ) := by
                        linarith only [given_12, given_29, given_23, given_15, given_31, cut_4, given_32, given_22, given_36, given_3, given_10, given_40, given_17, given_0, given_20, cut_3]
                      have cut_7 : (0 - th) ≤ (-11:ℤ) := by omega
                      linarith only [cut_6, cut_7]
                    · have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by omega
                      have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by omega
                      have given_2 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by omega
                      have given_3 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by omega
                      have given_4 : (cost + k - loss) ≤ (0:ℤ) := by omega
                      have given_5 : (loss - cost - k) ≤ (0:ℤ) := by omega
                      have given_6 : (g1 + sc - R - k) ≤ (0:ℤ) := by omega
                      have given_7 : (R + k - g1 - sc) ≤ (0:ℤ) := by omega
                      have given_9 : (e2 + wp - x) ≤ (0:ℤ) := by omega
                      have given_10 : (j - w) ≤ (0:ℤ) := by omega
                      have given_11 : (w - j) ≤ (0:ℤ) := by omega
                      have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by omega
                      have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by omega
                      have given_14 : (fw + o + g - w) ≤ (0:ℤ) := by omega
                      have given_15 : (w - fw - o - g) ≤ (0:ℤ) := by omega
                      have given_16 : (j - a - 2*R) ≤ (0:ℤ) := by omega
                      have given_17 : (a + 2*R - j) ≤ (0:ℤ) := by omega
                      have given_18 : (g - R - P - pb) ≤ (1:ℤ) := by omega
                      have given_19 : (P - e2 - 2*wp) ≤ (0:ℤ) := by omega
                      have given_20 : (e2 + 2*wp - P) ≤ (0:ℤ) := by omega
                      have given_21 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by omega
                      have given_22 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by omega
                      have given_23 : (o - 2*e2 - zz) ≤ (0:ℤ) := by omega
                      have given_24 : (2*e2 + zz - o) ≤ (0:ℤ) := by omega
                      have given_25 : (th + loss - 2*m) ≤ (2:ℤ) := by omega
                      have given_26 : (2*ep - k) ≤ (2:ℤ) := by omega
                      have given_28 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by omega
                      have given_29 : (m - 2*th) ≤ (0:ℤ) := by omega
                      have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by omega
                      have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by omega
                      have given_32 : (0 - a) ≤ (0:ℤ) := by omega
                      have given_33 : (g1 - charge) ≤ (16:ℤ) := by omega
                      have given_34 : (0 - charge) ≤ (0:ℤ) := by omega
                      have given_35 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-185:ℤ) := by omega
                      have given_36 : (zz) ≤ (1:ℤ) := by omega
                      have given_37 : (0 - zz) ≤ (-1:ℤ) := by omega
                      have given_39 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by omega
                      have given_40 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by omega
                      have given_42 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by omega
                      have cut_0_strict : ((g1 / 16)) < (2:ℤ) := by
                        linarith only [given_26, given_19, given_17, given_23, given_21, given_28, given_15, given_42, given_25, given_35, given_36, given_3, given_39, given_12, given_32, given_10, given_0, given_7, given_4, given_18, given_33, given_29, given_9]
                      have cut_0 : ((g1 / 16)) ≤ (1:ℤ) := by omega
                      have cut_1_strict : (pb) < (1:ℤ) := by
                        linarith only [given_39, given_21]
                      have cut_1 : (pb) ≤ (0:ℤ) := by omega
                      have cut_2_strict : (((0 + 1) / 2)) < (1:ℤ) := by
                        linarith only [given_39]
                      have cut_2 : (((0 + 1) / 2)) ≤ (0:ℤ) := by omega
                      have cut_3_strict : (0 - (g1 / 16)) < (0:ℤ) := by
                        linarith only [given_21, given_19, given_12, given_2, given_25, given_23, given_35, given_42, given_36, given_10, given_39, given_26, given_32, given_7, given_9, given_28, given_15, given_17, given_34, given_18, given_4, given_0, given_29]
                      have cut_3 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by omega
                      have cut_4_strict : (0 - sc) < (5:ℤ) := by
                        linarith only [given_18, given_31, given_39, given_4, given_36, given_21, given_33, given_34, given_19, given_42, given_28, given_9, given_25, given_7, given_35, given_10, given_12, given_17, given_29, given_26, given_0, given_15, given_23]
                      have cut_4 : (0 - sc) ≤ (4:ℤ) := by omega
                      have cut_5_strict : (2*m - th - loss) < (0:ℤ) := by
                        linarith only [given_7, given_26, given_0, given_36, given_29, given_32, given_9, given_21, given_33, given_28, given_12, given_19, given_10, given_39, given_18, given_15, given_35, given_42, given_23, given_4, given_17, given_34]
                      have cut_5 : (2*m - th - loss) ≤ (-1:ℤ) := by omega
                      have cut_6_strict : (R + P + pb - g) < (2:ℤ) := by
                        linarith only [given_23, given_32, given_10, given_42, given_15, given_29, given_19, given_4, given_28, given_21, given_9, given_39, given_35, given_7, given_12, given_26, given_33, given_17, given_34, given_36, given_0, given_25]
                      have cut_6 : (R + P + pb - g) ≤ (1:ℤ) := by omega
                      have cut_7_strict : (2*th - m) < (2:ℤ) := by
                        linarith only [given_15, given_9, given_4, given_12, given_28, given_26, given_21, given_10, given_23, given_34, given_18, given_32, given_35, given_36, given_17, given_19, given_33, given_0, given_25, given_42, given_7, given_39]
                      have cut_7 : (2*th - m) ≤ (1:ℤ) := by omega
                      have cut_8_strict : (th) < (11:ℤ) := by
                        linarith only [cut_0, given_2, given_14, given_28, given_26, given_30, given_25, given_11, given_13, cut_1, given_42, given_1, given_7, given_36, given_19, given_16, given_18, given_23, given_35, given_4, given_34, given_9]
                      have cut_8 : (th) ≤ (10:ℤ) := by omega
                      have cut_9_strict : (R) < (-5:ℤ) := by
                        linarith only [given_12, given_15, cut_7, given_17, given_1, given_23, given_32, cut_6, given_36, given_10, given_31, cut_3, given_40, given_22, given_3, given_20]
                      have cut_9 : (R) ≤ (-6:ℤ) := by omega
                      have cut_10_strict : (0 - cost) < (-13:ℤ) := by
                        linarith only [given_17, given_31, given_9, cut_5, given_5, given_23, cut_7, given_32, cut_3, given_10, given_35, given_15, given_34, given_3, given_0, given_7, given_36, given_12]
                      have cut_10 : (0 - cost) ≤ (-14:ℤ) := by omega
                      have cut_11_strict : (0 - sc) < (4:ℤ) := by
                        linarith only [given_9, given_10, cut_0, given_12, given_35, given_19, given_4, given_15, given_36, given_26, given_29, given_31, given_2, given_28, given_42, given_25, given_17, given_7, given_21, given_23, cut_2, given_0, given_34, given_18]
                      have cut_11 : (0 - sc) ≤ (3:ℤ) := by omega
                      have cut_12_strict : (0 - j) < (12:ℤ) := by
                        linarith only [given_11, given_34, cut_1, cut_0, given_19, given_2, given_14, given_37, given_24, given_13, given_30, given_29, given_35, cut_4, given_18, given_17, given_4, given_25, given_6, given_0, given_9]
                      have cut_12 : (0 - j) ≤ (11:ℤ) := by omega
                      linarith only [cut_12, given_6, given_3, given_4, cut_10, cut_3, cut_8, given_1, given_16, cut_9, given_25, cut_11]
              · rw [max_eq_left (le_of_not_ge branch91)] at h22
                clear * - branch91 premise77 branch77 h23 h22 h9 h8
                omega
          · rw [min_eq_right (le_of_not_ge branch88)] at h21
            clear * - premise77 branch77 h32 h31 h30 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch78)] at h11
        clear * - branch78 branch77 h9 h8
        omega
    · clear h17
      by_cases branch94 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch94] at h11
        by_cases branch95 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch95] at h16
          by_cases branch96 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch96] at h21
            by_cases branch97 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch97] at h22
              by_cases branch98 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch98] at h22
                by_cases branch99 : (kap ≤ w)
                · rw [min_eq_left branch99] at h28
                  clear * - branch99 branch95 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch99)] at h28
                  by_cases branch100 : (kap ≤ j)
                  · rw [min_eq_left branch100] at h29
                    clear * - branch99 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch100)] at h29
                    clear * - branch77 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h4 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch98)] at h22
                clear * - branch98 branch95 branch94 h9 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch97)] at h22
              by_cases branch101 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch101] at h22
                by_cases branch102 : (kap ≤ w)
                · rw [min_eq_left branch102] at h28
                  clear * - branch102 branch97 branch95 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h6 h4 h3 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch102)] at h28
                  by_cases branch103 : (kap ≤ j)
                  · rw [min_eq_left branch103] at h29
                    clear * - branch102 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch103)] at h29
                    clear * - branch77 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h6 h4 h3 h1 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch101)] at h22
                clear * - branch101 branch97 branch95 branch94 h9 h3
                omega
          · rw [min_eq_right (le_of_not_ge branch96)] at h21
            by_cases branch104 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch104] at h22
              by_cases branch105 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch105] at h22
                clear * - branch95 branch94 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch105)] at h22
                clear * - branch105 branch95 branch94 h9 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch104)] at h22
              by_cases branch106 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch106] at h22
                clear * - branch104 branch95 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch106)] at h22
                clear * - branch106 branch104 branch95 branch94 h9 h3
                omega
        · rw [max_eq_left (le_of_not_ge branch95)] at h16
          by_cases branch107 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch107] at h21
            by_cases branch108 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch108] at h22
              by_cases branch109 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch109] at h22
                by_cases branch110 : (kap ≤ w)
                · rw [min_eq_left branch110] at h28
                  clear * - branch110 branch109 branch95 branch77 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch110)] at h28
                  by_cases branch111 : (kap ≤ j)
                  · rw [min_eq_left branch111] at h29
                    clear * - branch110 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch111)] at h29
                    clear * - branch109 branch108 branch95 branch77 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h6 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch109)] at h22
                by_cases branch112 : (kap ≤ w)
                · rw [min_eq_left branch112] at h28
                  clear * - branch112 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch112)] at h28
                  by_cases branch113 : (kap ≤ j)
                  · rw [min_eq_left branch113] at h29
                    clear * - branch112 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch113)] at h29
                    clear * - branch112 branch108 branch95 branch77 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h19 h18 h16 h15 h13 h11 h8 h7 h6 h0
                    omega
            · rw [max_eq_left (le_of_not_ge branch108)] at h22
              by_cases branch114 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch114] at h22
                by_cases branch115 : (kap ≤ w)
                · rw [min_eq_left branch115] at h28
                  clear * - branch115 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch115)] at h28
                  by_cases branch116 : (kap ≤ j)
                  · rw [min_eq_left branch116] at h29
                    clear * - branch115 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch116)] at h29
                    clear * - branch77 h32 h31 h30 h29 h27 h26 h25 h23 h22 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch114)] at h22
                by_cases branch117 : (kap ≤ w)
                · rw [min_eq_left branch117] at h28
                  clear * - branch117 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch117)] at h28
                  by_cases branch118 : (kap ≤ j)
                  · rw [min_eq_left branch118] at h29
                    clear * - branch117 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch118)] at h29
                    clear * - branch117 branch114 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h19 h18 h16 h15 h13 h11 h8 h7 h6 h0
                    omega
          · rw [min_eq_right (le_of_not_ge branch107)] at h21
            by_cases branch119 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch119] at h22
              by_cases branch120 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch120] at h22
                clear * - branch120 branch119 branch95 branch77 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch120)] at h22
                clear * - branch119 branch95 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch119)] at h22
              by_cases branch121 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch121] at h22
                clear * - h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch121)] at h22
                clear * - branch121 branch119 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h0
                omega
      · rw [max_eq_left (le_of_not_ge branch94)] at h11
        by_cases branch122 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch122] at h16
          by_cases branch123 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch123] at h21
            by_cases branch124 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch124] at h22
              by_cases branch125 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch125] at h22
                by_cases branch126 : (kap ≤ w)
                · rw [min_eq_left branch126] at h28
                  clear * - branch126 branch94 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch126)] at h28
                  by_cases branch127 : (kap ≤ j)
                  · rw [min_eq_left branch127] at h29
                    clear * - branch126 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch127)] at h29
                    clear * - branch126 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h21 h15 h14 h13 h11 h10 h9 h8 h6 h4 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch125)] at h22
                by_cases branch128 : (kap ≤ w)
                · rw [min_eq_left branch128] at h28
                  clear * - branch128 branch94 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch128)] at h28
                  by_cases branch129 : (kap ≤ j)
                  · rw [min_eq_left branch129] at h29
                    clear * - branch128 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch129)] at h29
                    clear * - branch128 branch125 branch124 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h21 h19 h18 h16 h15 h14 h13 h11 h9 h7 h6 h0
                    omega
            · rw [max_eq_left (le_of_not_ge branch124)] at h22
              by_cases branch130 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch130] at h22
                by_cases branch131 : (kap ≤ w)
                · rw [min_eq_left branch131] at h28
                  clear * - branch131 branch94 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch131)] at h28
                  by_cases branch132 : (kap ≤ j)
                  · rw [min_eq_left branch132] at h29
                    clear * - branch131 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch132)] at h29
                    clear * - branch94 h32 h31 h30 h29 h27 h26 h25 h23 h22 h21 h15 h14 h13 h11 h10 h9 h7 h6 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch130)] at h22
                by_cases branch133 : (kap ≤ w)
                · rw [min_eq_left branch133] at h28
                  clear * - branch133 branch130 branch124 branch122 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch133)] at h28
                  by_cases branch134 : (kap ≤ j)
                  · rw [min_eq_left branch134] at h29
                    clear * - branch133 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch134)] at h29
                    clear * - branch130 branch124 branch122 h32 h31 h30 h29 h27 h26 h25 h23 h22 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                    omega
          · rw [min_eq_right (le_of_not_ge branch123)] at h21
            by_cases branch135 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch135] at h22
              by_cases branch136 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch136] at h22
                clear * - h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch136)] at h22
                clear * - h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch135)] at h22
              by_cases branch137 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch137] at h22
                clear * - h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch137)] at h22
                clear * - branch137 branch135 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch122)] at h16
          by_cases branch138 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch138] at h21
            by_cases branch139 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch139] at h22
              by_cases branch140 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch140] at h22
                by_cases branch141 : (kap ≤ w)
                · rw [min_eq_left branch141] at h28
                  clear * - branch141 branch140 branch122 branch94 h32 h31 h30 h27 h26 h24 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h6 h1
                  omega
                · rw [min_eq_right (le_of_not_ge branch141)] at h28
                  by_cases branch142 : (kap ≤ j)
                  · rw [min_eq_left branch142] at h29
                    clear * - branch141 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch142)] at h29
                    clear * - branch141 branch140 branch139 branch122 branch94 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h19 h18 h16 h15 h13 h11 h9 h6 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch140)] at h22
                by_cases branch143 : (kap ≤ w)
                · rw [min_eq_left branch143] at h28
                  clear * - branch143 branch94 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch143)] at h28
                  by_cases branch144 : (kap ≤ j)
                  · rw [min_eq_left branch144] at h29
                    clear * - branch143 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch144)] at h29
                    clear * - branch143 branch139 branch122 branch94 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h19 h18 h16 h15 h13 h11 h9 h7 h6 h0
                    omega
            · rw [max_eq_left (le_of_not_ge branch139)] at h22
              by_cases branch145 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch145] at h22
                by_cases branch146 : (kap ≤ w)
                · rw [min_eq_left branch146] at h28
                  clear * - branch146 branch94 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch146)] at h28
                  by_cases branch147 : (kap ≤ j)
                  · rw [min_eq_left branch147] at h29
                    clear * - branch146 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch147)] at h29
                    clear * - branch146 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h21 h19 h18 h16 h15 h14 h13 h11 h10 h9 h3 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch145)] at h22
                by_cases branch148 : (kap ≤ w)
                · rw [min_eq_left branch148] at h28
                  clear * - branch148 branch94 h32 h31 h30 h27 h26 h24 h21 h15 h14 h13 h11 h10 h9 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch148)] at h28
                  by_cases branch149 : (kap ≤ j)
                  · rw [min_eq_left branch149] at h29
                    clear * - branch148 h29
                    omega
                  · rw [min_eq_right (le_of_not_ge branch149)] at h29
                    clear * - branch148 branch145 h32 h31 h30 h29 h27 h26 h25 h24 h23 h22 h19 h18 h16 h15 h13 h11 h7 h1 h0
                    omega
          · rw [min_eq_right (le_of_not_ge branch138)] at h21
            by_cases branch150 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch150] at h22
              by_cases branch151 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch151] at h22
                clear * - branch151 branch150 branch122 branch94 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h6 h5 h1
                omega
              · rw [max_eq_left (le_of_not_ge branch151)] at h22
                clear * - branch150 branch122 branch94 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch150)] at h22
              by_cases branch152 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch152] at h22
                clear * - branch122 branch94 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch152)] at h22
                clear * - branch152 branch122 branch94 h32 h31 h30 h23 h22 h21 h20 h19 h18 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h0
                omega

theorem term_low_fourth_den (o a m k loss R th ep g1 zz e2 wp zd kap fw x v sc en bn : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (m ≥ 0))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 2)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h7 : (zd ≥ 0))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : (k = (2 * kap)))
    (h10 : (fw = (wp + (R - g1))))
    (h11 : (x = (e2 + wp)))
    (h12 : (v = (kap - (2 * x))))
    (h13 : (sc = ((k + R) - g1)))
    (h14 : (en = (max 0 (g1 - (3 * x)))))
    (h15 : (bn = (max 0 (-v))))
    (h16 : (loss = (-(o + (2 * fw)))))
    (h17 : ((en - 2) > 0))
    : ((4 * (((en - 2) + 3) / 4)) ≤ (4 + ((4 * bn) + zd + a + (2 * (g1 - (3 * x))) + (2 * sc) + (-v)))) := by
  by_cases branch0 : (0 ≤ ((2 * m) - th))
  · rw [max_eq_right branch0] at h5
    by_cases branch1 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch1] at h14
      by_cases branch2 : (0 ≤ (-v))
      · rw [max_eq_right branch2] at h15
        clear * - branch2 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h15
        clear * - h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h14
      clear * - h17 h14
      omega
  · rw [max_eq_left (le_of_not_ge branch0)] at h5
    by_cases branch3 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch3] at h14
      by_cases branch4 : (0 ≤ (-v))
      · rw [max_eq_right branch4] at h15
        clear * - branch4 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch4)] at h15
        clear * - h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
        omega
    · rw [max_eq_left (le_of_not_ge branch3)] at h14
      clear * - h17 h14
      omega

theorem term_low_fourth_num (o a h yy m k P R ep g1 zz e2 wp Pi yd x v sc en bn : ℤ)
    (h0 : (o ≥ -1))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (m ≥ 0))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 2)))
    (h6 : ((yy = 0) ∨ (yy = 1)))
    (h7 : ((zz = 0) ∨ (zz = 1)))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : (P = (e2 + (2 * wp))))
    (h10 : (P ≥ 0))
    (h11 : (yd ≥ 0))
    (h12 : (Pi = (max (a + 3) (max ((4 * m) + 3) (((2 * m) + a + 2) - h)))))
    (h13 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h14 : (x = (e2 + wp)))
    (h15 : (sc = ((k + R) - g1)))
    (h16 : (en = (max 0 (g1 - (3 * x)))))
    (h17 : (bn = (max 0 (-v))))
    (h18 : ((en - 2) > 0))
    : ((4 * (((en - 2) + 3) / 4)) ≤ (4 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_cases branch0 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
  · rw [max_eq_right branch0] at h12
    by_cases branch1 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
    · rw [max_eq_right branch1] at h12
      by_cases branch2 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch2] at h16
        by_cases branch3 : (0 ≤ (-v))
        · rw [max_eq_right branch3] at h17
          clear * - branch3 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h17
          clear * - branch3 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h16
        clear * - h18 h16
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h12
      by_cases branch4 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch4] at h16
        by_cases branch5 : (0 ≤ (-v))
        · rw [max_eq_right branch5] at h17
          clear * - branch5 branch1 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch5)] at h17
          clear * - branch5 branch1 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch4)] at h16
        clear * - h18 h16
        omega
  · rw [max_eq_left (le_of_not_ge branch0)] at h12
    by_cases branch6 : ((a + 3) ≤ ((4 * m) + 3))
    · rw [max_eq_right branch6] at h12
      by_cases branch7 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch7] at h16
        by_cases branch8 : (0 ≤ (-v))
        · rw [max_eq_right branch8] at h17
          clear * - branch8 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h5 h4 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch8)] at h17
          clear * - branch8 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h5 h4 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h16
        clear * - h18 h16
        omega
    · rw [max_eq_left (le_of_not_ge branch6)] at h12
      by_cases branch9 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch9] at h16
        by_cases branch10 : (0 ≤ (-v))
        · rw [max_eq_right branch10] at h17
          clear * - branch10 branch6 branch0 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2
          omega
        · rw [max_eq_left (le_of_not_ge branch10)] at h17
          clear * - branch10 branch0 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch9)] at h16
        clear * - h18 h16
        omega

theorem term_low_log_near_first (o a h m k P loss R th ep g1 zz e2 wp zd kap fw x v sc cost : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ -1))
    (h2 : (h ≥ -1))
    (h3 : (m ≤ (2 * th)))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h6 : (zd ≥ 0))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h9 : (zz = (if (g1 > 0) then 1 else 0)))
    (h10 : (P = (e2 + (2 * wp))))
    (h11 : (P ≥ 0))
    (h12 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((1 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h13 : (k = (2 * kap)))
    (h14 : (fw = (wp + (R - g1))))
    (h15 : (x = (e2 + wp)))
    (h16 : (v = (kap - (2 * x))))
    (h17 : (sc = ((k + R) - g1)))
    (h18 : (cost = (loss - k)))
    (h19 : (loss = (-(o + (2 * fw)))))
    (h20 : ((11 + a + zz + (4 * sc)) ≥ 0))
    (h21 : (g1 > 0))
    : (((g1 + -7) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h8 branch0
    clear h8
    by_cases branch1 : (m > 0)
    · have premise1 := h12 branch1
      clear h12
      by_cases branch2 : (g1 > 0)
      · rw [if_pos branch2] at h9
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h5
          by_cases branch4 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
          · rw [min_eq_left branch4] at premise1
            by_cases branch5 : (0 ≤ ((1 + h) - (2 * m)))
            · rw [min_eq_left branch5] at premise1
              clear * - premise1 premise0 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h3 h1
              omega
            · rw [min_eq_right (le_of_not_ge branch5)] at premise1
              clear * - premise1 premise0 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h3 h2 h1
              omega
          · rw [min_eq_right (le_of_not_ge branch4)] at premise1
            by_cases branch6 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch6] at premise1
              clear * - premise1 premise0 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h3 h1
              omega
            · rw [min_eq_right (le_of_not_ge branch6)] at premise1
              clear * - premise1 premise0 h20 h19 h18 h17 h16 h15 h14 h13 h9 h7 h6 h5 h3 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h5
          clear * - h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h1 h0
          omega
      · rw [if_neg branch2] at h9
        clear * - branch2 h21
        omega
    · clear h12
      clear * - branch1 branch0 h4 h3
      omega
  · clear h8
    by_cases branch7 : (m > 0)
    · have premise7 := h12 branch7
      clear h12
      by_cases branch8 : (g1 > 0)
      · rw [if_pos branch8] at h9
        by_cases branch9 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch9] at h5
          by_cases branch10 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
          · rw [min_eq_left branch10] at premise7
            by_cases branch11 : (0 ≤ ((1 + h) - (2 * m)))
            · rw [min_eq_left branch11] at premise7
              clear * - premise7 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h4 h1 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch11)] at premise7
              clear * - premise7 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h4 h2 h1 h0
              omega
          · rw [min_eq_right (le_of_not_ge branch10)] at premise7
            by_cases branch12 : (0 ≤ (a + 3 + zz + (4 * (R - g1))))
            · rw [min_eq_left branch12] at premise7
              clear * - premise7 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h4 h1 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch12)] at premise7
              clear * - premise7 branch0 h21 h20 h18 h17 h16 h15 h13 h11 h10 h9 h7 h6 h5 h4 h1 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch9)] at h5
          clear * - h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h1 h0
          omega
      · rw [if_neg branch8] at h9
        clear * - branch8 h21
        omega
    · clear h12
      by_cases branch13 : (g1 > 0)
      · rw [if_pos branch13] at h9
        by_cases branch14 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch14] at h5
          clear * - branch7 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h3 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch14)] at h5
          clear * - h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h7 h6 h5 h1 h0
          omega
      · rw [if_neg branch13] at h9
        clear * - branch13 h21
        omega

theorem term_low_log_near_second (o a h yy m k P loss R th ep g1 zz e2 wp yd kap fw x sc cost : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (m ≤ (2 * th)))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 2)))
    (h6 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h7 : ((yy = 0) ∨ (yy = 1)))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : (zz = (if (g1 > 0) then 1 else 0)))
    (h10 : (P = (e2 + (2 * wp))))
    (h11 : (P ≥ 0))
    (h12 : (yd ≥ 0))
    (h13 : (k = (2 * kap)))
    (h14 : (fw = (wp + (R - g1))))
    (h15 : (x = (e2 + wp)))
    (h16 : (sc = ((k + R) - g1)))
    (h17 : (cost = (loss - k)))
    (h18 : (loss = (-(o + (2 * fw)))))
    (h19 : ((11 + a + zz + (4 * sc)) ≥ 0))
    : (((g1 + -7) - (3 * x) - (1 * (kap - cost))) ≤ ((g1 + yd) - wp)) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h9
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h6
      clear * - h17 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h6
      clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
      omega
  · rw [if_neg branch0] at h9
    by_cases branch2 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch2] at h6
      clear * - h17 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch2)] at h6
      clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
      omega

theorem term_low_log_zero_plus (o g a h yy m k P loss R th ep pb g1 zz e2 wp kap fw x sc cost : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h8 : ((yy = 0) ∨ (yy = 1)))
    (h9 : (o = ((2 * e2) + zz)))
    (h10 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h11 : (zz = (if (g1 > 0) then 1 else 0)))
    (h12 : (P = (e2 + (2 * wp))))
    (h13 : (P ≥ 0))
    (h14 : (P ≥ (g - 1 - R - pb)))
    (h15 : (k = (2 * kap)))
    (h16 : (fw = (wp + (R - g1))))
    (h17 : (x = (e2 + wp)))
    (h18 : (sc = ((k + R) - g1)))
    (h19 : (cost = (loss - k)))
    (h20 : (loss = (-(o + (2 * fw)))))
    (h21 : (g1 = 0))
    : ((((g1 + -7) - (3 * x) - (1 * (kap - cost))) + ((3 * kap) - (2 * x) - sc - zz)) ≤ 0) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h11
    clear * - branch0 h21
    omega
  · rw [if_neg branch0] at h11
    by_cases branch1 : (0 ≤ (th - ep - h - 1))
    · rw [max_eq_right branch1] at h10
      clear * - h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h4 h3 h2 h1 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h10
      clear * - h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      omega

theorem term_low_log_zero_minus (o a h yy m k P loss R ep g1 zz e2 wp kap fw x sc cost : ℤ)
    (h0 : (o ≥ -1))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (m ≥ 0))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 2)))
    (h6 : ((yy = 0) ∨ (yy = 1)))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : (zz = (if (g1 > 0) then 1 else 0)))
    (h9 : (P = (e2 + (2 * wp))))
    (h10 : (P ≥ 0))
    (h11 : (k = (2 * kap)))
    (h12 : (fw = (wp + (R - g1))))
    (h13 : (x = (e2 + wp)))
    (h14 : (sc = ((k + R) - g1)))
    (h15 : (cost = (loss - k)))
    (h16 : (loss = (-(o + (2 * fw)))))
    (h17 : ((11 + a + zz + (4 * sc)) ≥ 0))
    (h18 : (g1 = 0))
    : ((((g1 + -7) - (3 * x) - (1 * (kap - cost))) + (-((3 * kap) - (2 * x) - sc - zz))) ≤ 0) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h8
    clear * - branch0 h18
    omega
  · rw [if_neg branch0] at h8
    clear * - h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
    omega

theorem term_low_loss (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd kap fw x v sc cost az orderH charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ -1))
    (h2 : (h ≥ -1))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : ((g1 = 0) ∨ (zd = 0)))
    (h11 : (o = ((2 * e2) + zz)))
    (h12 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h14 : (wp ≥ 0))
    (h15 : (P = (e2 + (2 * wp))))
    (h16 : (P ≥ (g - 1 - R - pb)))
    (h17 : (yd ≥ 0))
    (h18 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h19 : (k = (2 * kap)))
    (h20 : (fw = (wp + (R - g1))))
    (h21 : (x = (e2 + wp)))
    (h22 : (v = (kap - (2 * x))))
    (h23 : (sc = ((k + R) - g1)))
    (h24 : (cost = (loss - k)))
    (h25 : (loss = (-(o + (2 * fw)))))
    (h26 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h27 : (charge ≥ 0))
    (h28 : (charge ≥ (g1 - orderH)))
    (h29 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h30 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h31 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 168)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h8
      by_cases branch2 : (0 ≤ (th - ep - h - 1))
      · rw [max_eq_right branch2] at h12
        by_cases branch3 : (wp ≤ (g1 + yd))
        · rw [min_eq_left branch3] at h18
          clear * - premise0 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h0
          omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h18
          clear * - branch0 h27 h25 h24 h21 h20 h18 h17 h16 h15 h12 h10 h8 h7 h6 h5 h3 h2 h1
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h12
        by_cases branch4 : (wp ≤ (g1 + yd))
        · rw [min_eq_left branch4] at h18
          clear * - premise0 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h0
          omega
        · rw [min_eq_right (le_of_not_ge branch4)] at h18
          clear * - branch4 branch0 h27 h25 h24 h21 h20 h17 h16 h15 h12 h11 h9 h8 h7 h6 h5 h3 h1
          omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h8
      clear * - branch1 branch0 h6 h5
      omega
  · clear h13
    by_cases branch5 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch5] at h8
      clear * - branch0 h27 h24 h21 h14 h11 h9 h8 h7 h6 h5 h1
      omega
    · rw [max_eq_left (le_of_not_ge branch5)] at h8
      clear * - h27 h24 h21 h14 h11 h9 h8 h7 h6 h4 h1
      omega


end B6407TerminalOrderArithmetic
