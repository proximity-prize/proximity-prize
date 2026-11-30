import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace B6407TerminalOrderArithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option Elab.async false

theorem term_high_small (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd fw x sc cost charge : ℤ)
    (h0 : (charge ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h2 : (g ≥ 0))
    (h3 : (o ≥ 0))
    (h4 : (h ≥ 0))
    (h5 : (th = (o + (2 * g))))
    (h6 : (m ≥ 0))
    (h7 : (ep = ((m + 1) / 2)))
    (h8 : (k ≥ ((2 * ep) - 0)))
    (h9 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h10 : ((g1 = 0) ∨ (zd = 0)))
    (h11 : (o = ((2 * e2) + zz)))
    (h12 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h14 : (zz = (if (g1 > 0) then 1 else 0)))
    (h15 : (wp ≥ 0))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h20 : (fw = (wp + (R - g1))))
    (h21 : (x = (e2 + wp)))
    (h22 : (sc = ((k + R) - g1)))
    (h23 : (cost = (loss - k)))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h25 : (a = 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h14
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h9
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h12
          clear * - branch3 premise0 h25 h24 h23 h22 h21 h20 h17 h16 h14 h12 h11 h9 h8 h7 h5 h4 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h12
          by_cases branch4 : (wp ≤ (g1 + yd))
          · rw [min_eq_left branch4] at h19
            clear * - branch1 premise0 h25 h24 h23 h22 h21 h20 h19 h17 h16 h14 h12 h11 h10 h9 h8 h7 h5 h1 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h19
            clear * - branch4 branch1 premise0 branch0 h25 h24 h23 h22 h21 h20 h19 h18 h14 h11 h10 h8 h7 h5 h3 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h9
        clear * - branch2 branch0 h7 h5 h3 h2
        omega
    · rw [if_neg branch1] at h14
      clear * - branch1 premise0 branch0 h25 h24 h23 h22 h21 h20 h15 h14 h11 h8 h7 h5 h3 h2 h0
      omega
  · clear h13
    by_cases branch5 : (g1 > 0)
    · rw [if_pos branch5] at h14
      by_cases branch6 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch6] at h9
        clear * - branch6 branch0 h24 h23 h22 h21 h20 h15 h14 h11 h9 h8 h7 h3 h0
        by_contra failed_goal
        have given_0 : (th - 2*m) ≤ (0:ℤ) := by omega
        have given_1 : (m + ep - th) ≤ (0:ℤ) := by omega
        have given_2 : (loss + o + 2*fw) ≤ (0:ℤ) := by omega
        have given_3 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by omega
        have given_4 : (cost + k - loss) ≤ (0:ℤ) := by omega
        have given_7 : (k + R - sc - g1) ≤ (0:ℤ) := by omega
        have given_9 : (e2 + wp - x) ≤ (0:ℤ) := by omega
        have given_10 : (fw + g1 - R - wp) ≤ (0:ℤ) := by omega
        have given_12 : (0 - wp) ≤ (0:ℤ) := by omega
        have given_13 : (zz) ≤ (1:ℤ) := by omega
        have given_14 : (0 - zz) ≤ (-1:ℤ) := by omega
        have given_15 : (o - 2*e2 - zz) ≤ (0:ℤ) := by omega
        have given_16 : (2*e2 + zz - o) ≤ (0:ℤ) := by omega
        have given_17 : (th + loss - 2*m) ≤ (0:ℤ) := by omega
        have given_18 : (2*ep - k) ≤ (0:ℤ) := by omega
        have given_20 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by omega
        have given_21 : (0 - o) ≤ (0:ℤ) := by omega
        have given_22 : (0 - charge) ≤ (0:ℤ) := by omega
        have given_23 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by omega
        have given_25 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by omega
        have cut_0_strict : (0 - loss) < (1:ℤ) := by
          linarith only [given_18, given_3, given_20, given_1, given_23, given_7, given_15, given_22, given_4, given_10, given_13, given_21, given_25, given_9, given_0, given_12]
        have cut_0 : (0 - loss) ≤ (0:ℤ) := by omega
        have cut_1_strict : (0 - fw) < (1:ℤ) := by
          linarith only [given_3, given_22, given_7, given_1, given_10, given_23, given_18, given_4, given_13, given_25, given_15, given_20, given_17, given_9, given_0, given_12]
        have cut_1 : (0 - fw) ≤ (0:ℤ) := by omega
        have cut_2_strict : (0 - e2) < (1:ℤ) := by
          linarith only [given_15, given_21, given_13]
        have cut_2 : (0 - e2) ≤ (0:ℤ) := by omega
        linarith only [given_2, given_16, given_14, cut_0, cut_1, cut_2]
      · rw [max_eq_left (le_of_not_ge branch6)] at h9
        clear * - h24 h23 h22 h21 h20 h15 h14 h11 h9 h8 h7 h6 h3 h0
        omega
    · rw [if_neg branch5] at h14
      by_cases branch7 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch7] at h9
        clear * - branch0 h24 h23 h22 h21 h20 h15 h14 h11 h9 h8 h7 h5 h3 h2 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h9
        clear * - h24 h23 h22 h21 h20 h15 h14 h11 h9 h8 h7 h6 h3 h0
        omega

theorem term_high_fourth_den (o a m k loss R th ep g1 zz e2 wp zd kap fw x v sc en bn : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (m ≥ 0))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h7 : (zd ≥ 0))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h10 : (k = (2 * kap)))
    (h11 : (fw = (wp + (R - g1))))
    (h12 : (x = (e2 + wp)))
    (h13 : (v = (kap - (2 * x))))
    (h14 : (sc = ((k + R) - g1)))
    (h15 : (en = (max 0 (g1 - (3 * x)))))
    (h16 : (bn = (max 0 (-v))))
    (h17 : (loss = (-(o + (2 * fw)))))
    (h18 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + zd + a + (2 * (g1 - (3 * x))) + (2 * sc) + (-v)))) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h9 branch0
    clear h9
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h5
      by_cases branch2 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch2] at h15
        by_cases branch3 : (0 ≤ (-v))
        · rw [max_eq_right branch3] at h16
          clear * - branch3 premise0 h18 h17 h15 h13 h12 h11 h10 h8 h6 h5 h4 h3 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h16
          clear * - premise0 h18 h17 h16 h15 h14 h13 h12 h11 h10 h8 h7 h6 h5 h4 h3 h2 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h15
        clear * - h18 h15
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h5
      clear * - branch1 branch0 h3 h2
      omega
  · clear h9
    by_cases branch4 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch4] at h5
      by_cases branch5 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch5] at h15
        by_cases branch6 : (0 ≤ (-v))
        · rw [max_eq_right branch6] at h16
          clear * - branch6 h18 h17 h16 h15 h14 h13 h12 h11 h10 h8 h7 h6 h5 h4 h3 h2 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch6)] at h16
          clear * - branch0 h18 h17 h16 h15 h14 h13 h12 h11 h10 h8 h7 h6 h5 h4 h3 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch5)] at h15
        clear * - h18 h15
        omega
    · rw [max_eq_left (le_of_not_ge branch4)] at h5
      by_cases branch7 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch7] at h15
        by_cases branch8 : (0 ≤ (-v))
        · rw [max_eq_right branch8] at h16
          clear * - branch8 h18 h17 h16 h15 h14 h13 h12 h11 h10 h8 h7 h6 h5 h4 h3 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch8)] at h16
          clear * - h18 h17 h16 h15 h14 h13 h12 h11 h10 h8 h7 h6 h5 h4 h3 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h15
        clear * - h18 h15
        omega

theorem term_high_fourth_num (o g a m k P loss R th ep g1 zz e2 wp yd kap j w fw x v sc en bn : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (a ≥ 0))
    (h2 : (o ≥ 0))
    (h3 : (m ≤ (2 * th)))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 0)))
    (h6 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h9 : (zz = (if (g1 > 0) then 1 else 0)))
    (h10 : (P = (e2 + (2 * wp))))
    (h11 : (P ≥ 0))
    (h12 : (yd ≥ 0))
    (h13 : (k = (2 * kap)))
    (h14 : (j = (a + (2 * R))))
    (h15 : (fw = (w - o - g)))
    (h16 : (fw = (wp + (R - g1))))
    (h17 : (kap ≥ (min j w)))
    (h18 : (x = (e2 + wp)))
    (h19 : (sc = ((k + R) - g1)))
    (h20 : (en = (max 0 (g1 - (3 * x)))))
    (h21 : (bn = (max 0 (-v))))
    (h22 : (loss = (-(o + (2 * fw)))))
    (h23 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h8 branch0
    clear h8
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h9
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h6
        by_cases branch3 : (j ≤ w)
        · rw [min_eq_left branch3] at h17
          by_cases branch4 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch4] at h20
            by_cases branch5 : (0 ≤ (-v))
            · rw [max_eq_right branch5] at h21
              clear * - branch5 premise0 h23 h22 h21 h20 h19 h18 h16 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
              omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h21
              clear * - branch5 premise0 h23 h22 h21 h20 h19 h18 h16 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h20
            clear * - h23 h20
            omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h17
          by_cases branch6 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch6] at h20
            by_cases branch7 : (0 ≤ (-v))
            · rw [max_eq_right branch7] at h21
              clear * - branch7 premise0 h23 h22 h21 h20 h19 h18 h16 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
              omega
            · rw [max_eq_left (le_of_not_ge branch7)] at h21
              clear * - branch7 premise0 h23 h22 h21 h20 h19 h18 h16 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch6)] at h20
            clear * - h23 h20
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h6
        clear * - branch2 branch0 h4 h3
        omega
    · rw [if_neg branch1] at h9
      by_cases branch8 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch8] at h6
        by_cases branch9 : (j ≤ w)
        · rw [min_eq_left branch9] at h17
          by_cases branch10 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch10] at h20
            clear * - branch1 h23 h20 h18 h11 h10 h9 h7 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch10)] at h20
            clear * - h23 h20
            omega
        · rw [min_eq_right (le_of_not_ge branch9)] at h17
          by_cases branch11 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch11] at h20
            clear * - branch1 h23 h20 h18 h11 h10 h9 h7 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch11)] at h20
            clear * - h23 h20
            omega
      · rw [max_eq_left (le_of_not_ge branch8)] at h6
        clear * - branch8 branch0 h4 h3
        omega
  · clear h8
    by_cases branch12 : (g1 > 0)
    · rw [if_pos branch12] at h9
      by_cases branch13 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch13] at h6
        by_cases branch14 : (j ≤ w)
        · rw [min_eq_left branch14] at h17
          by_cases branch15 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch15] at h20
            by_cases branch16 : (0 ≤ (-v))
            · rw [max_eq_right branch16] at h21
              clear * - branch16 branch0 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h2 h1
              omega
            · rw [max_eq_left (le_of_not_ge branch16)] at h21
              clear * - branch16 branch0 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch15)] at h20
            clear * - h23 h20
            omega
        · rw [min_eq_right (le_of_not_ge branch14)] at h17
          by_cases branch17 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch17] at h20
            by_cases branch18 : (0 ≤ (-v))
            · rw [max_eq_right branch18] at h21
              clear * - branch18 branch0 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h2 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch18)] at h21
              clear * - branch18 branch0 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h2 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch17)] at h20
            clear * - h23 h20
            omega
      · rw [max_eq_left (le_of_not_ge branch13)] at h6
        by_cases branch19 : (j ≤ w)
        · rw [min_eq_left branch19] at h17
          by_cases branch20 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch20] at h20
            by_cases branch21 : (0 ≤ (-v))
            · rw [max_eq_right branch21] at h21
              clear * - branch21 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h7 h6 h2 h1
              omega
            · rw [max_eq_left (le_of_not_ge branch21)] at h21
              clear * - branch21 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h7 h6 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch20)] at h20
            clear * - h23 h20
            omega
        · rw [min_eq_right (le_of_not_ge branch19)] at h17
          by_cases branch22 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch22] at h20
            by_cases branch23 : (0 ≤ (-v))
            · rw [max_eq_right branch23] at h21
              clear * - branch23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h10 h9 h7 h6 h2 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch23)] at h21
              clear * - branch23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h10 h9 h7 h6 h2 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch22)] at h20
            clear * - h23 h20
            omega
    · rw [if_neg branch12] at h9
      by_cases branch24 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch24] at h6
        by_cases branch25 : (j ≤ w)
        · rw [min_eq_left branch25] at h17
          by_cases branch26 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch26] at h20
            clear * - branch12 h23 h20 h18 h11 h10 h9 h7 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch26)] at h20
            clear * - h23 h20
            omega
        · rw [min_eq_right (le_of_not_ge branch25)] at h17
          by_cases branch27 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch27] at h20
            clear * - branch12 h23 h20 h18 h11 h10 h9 h7 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch27)] at h20
            clear * - h23 h20
            omega
      · rw [max_eq_left (le_of_not_ge branch24)] at h6
        by_cases branch28 : (j ≤ w)
        · rw [min_eq_left branch28] at h17
          by_cases branch29 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch29] at h20
            clear * - branch12 h23 h20 h18 h11 h10 h9 h7 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch29)] at h20
            clear * - h23 h20
            omega
        · rw [min_eq_right (le_of_not_ge branch28)] at h17
          by_cases branch30 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch30] at h20
            clear * - branch12 h23 h20 h18 h11 h10 h9 h7 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch30)] at h20
            clear * - h23 h20
            omega

theorem term_high_log_near_first (o g a m k P loss R th ep g1 zz e2 wp zd yd kap fw x v sc cost : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (th = (o + (2 * g))))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : (zd ≥ 0))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h9 : (zz = (if (g1 > 0) then 1 else 0)))
    (h10 : (P = (e2 + (2 * wp))))
    (h11 : (P ≥ 0))
    (h12 : (yd ≥ 0))
    (h13 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h14 : (k = (2 * kap)))
    (h15 : (fw = (wp + (R - g1))))
    (h16 : (x = (e2 + wp)))
    (h17 : (v = (kap - (2 * x))))
    (h18 : (sc = ((k + R) - g1)))
    (h19 : (cost = (loss - k)))
    (h20 : (loss = (-(o + (2 * fw)))))
    (h21 : (a = 0))
    (h22 : ((11 + a + zz + (4 * sc)) ≥ 11))
    (h23 : (g1 > 0))
    : (((g1 + 0) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h8 branch0
    clear h8
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h9
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h5
        by_cases branch3 : ((g + zd) ≤ (g1 + yd))
        · rw [min_eq_left branch3] at h13
          clear * - premise0 h21 h19 h18 h17 h16 h14 h13 h9 h7 h6 h5 h4 h3 h2 h1
          omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h13
          clear * - branch3 premise0 branch0 h23 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h9 h7 h4 h3 h2 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h5
        clear * - h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h0
        omega
    · rw [if_neg branch1] at h9
      clear * - branch1 h23
      omega
  · clear h8
    by_cases branch4 : (g1 > 0)
    · rw [if_pos branch4] at h9
      by_cases branch5 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch5] at h5
        clear * - branch0 h23 h21 h20 h19 h18 h17 h16 h15 h14 h9 h7 h6 h5 h4 h3 h2
        omega
      · rw [max_eq_left (le_of_not_ge branch5)] at h5
        clear * - h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h0
        omega
    · rw [if_neg branch4] at h9
      clear * - branch4 h23
      omega

theorem term_high_log_near_second (o m k P loss th ep g1 zz e2 wp yd kap x cost : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (m ≥ 0))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : (o = ((2 * e2) + zz)))
    (h7 : (zz = (if (g1 > 0) then 1 else 0)))
    (h8 : (P = (e2 + (2 * wp))))
    (h9 : (P ≥ 0))
    (h10 : (yd ≥ 0))
    (h11 : (k = (2 * kap)))
    (h12 : (x = (e2 + wp)))
    (h13 : (cost = (loss - k)))
    : (((g1 + 0) - (3 * x) - (1 * (kap - cost))) ≤ ((g1 + yd) - wp)) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h7
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h5
      clear * - h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h5
      clear * - h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
      omega
  · rw [if_neg branch0] at h7
    by_cases branch2 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch2] at h5
      clear * - h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch2)] at h5
      clear * - h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
      omega

theorem term_high_log_zero_plus (o g a k loss R g1 zz e2 wp kap j w fw x sc cost : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (o = ((2 * e2) + zz)))
    (h3 : (zz = (if (g1 > 0) then 1 else 0)))
    (h4 : (wp ≥ 0))
    (h5 : (k = (2 * kap)))
    (h6 : (j = (a + (2 * R))))
    (h7 : (fw = (w - o - g)))
    (h8 : (fw = (wp + (R - g1))))
    (h9 : (j ≥ (min kap w)))
    (h10 : (x = (e2 + wp)))
    (h11 : (sc = ((k + R) - g1)))
    (h12 : (cost = (loss - k)))
    (h13 : (loss = (-(o + (2 * fw)))))
    (h14 : (a = 0))
    (h15 : ((11 + a + zz + (4 * sc)) ≥ 11))
    (h16 : (g1 = 0))
    : ((((g1 + 0) - (3 * x) - (1 * (kap - cost))) + ((3 * kap) - (2 * x) - sc - zz)) ≤ 0) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h3
    clear * - branch0 h16
    omega
  · rw [if_neg branch0] at h3
    by_cases branch1 : (kap ≤ w)
    · rw [min_eq_left branch1] at h9
      clear * - h16 h15 h14 h13 h12 h11 h10 h9 h8 h6 h5 h4 h3 h2 h1
      omega
    · rw [min_eq_right (le_of_not_ge branch1)] at h9
      clear * - h16 h15 h14 h13 h12 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      omega

theorem term_high_log_zero_minus (o a m k P loss R ep g1 zz e2 wp kap fw x sc cost : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (m ≥ 0))
    (h2 : (ep = ((m + 1) / 2)))
    (h3 : (k ≥ ((2 * ep) - 0)))
    (h4 : (o = ((2 * e2) + zz)))
    (h5 : (zz = (if (g1 > 0) then 1 else 0)))
    (h6 : (P = (e2 + (2 * wp))))
    (h7 : (P ≥ 0))
    (h8 : (k = (2 * kap)))
    (h9 : (fw = (wp + (R - g1))))
    (h10 : (x = (e2 + wp)))
    (h11 : (sc = ((k + R) - g1)))
    (h12 : (cost = (loss - k)))
    (h13 : (loss = (-(o + (2 * fw)))))
    (h14 : (a = 0))
    (h15 : ((11 + a + zz + (4 * sc)) ≥ 11))
    (h16 : (g1 = 0))
    : ((((g1 + 0) - (3 * x) - (1 * (kap - cost))) + (-((3 * kap) - (2 * x) - sc - zz))) ≤ 0) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h5
    clear * - branch0 h16
    omega
  · rw [if_neg branch0] at h5
    clear * - h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
    omega

theorem term_high_loss (o g a m k loss R th ep g1 zz e2 wp zd yd kap fw x v sc cost az orderH charge : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (th = (o + (2 * g))))
    (h2 : (m ≥ 0))
    (h3 : (m ≤ (2 * th)))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 0)))
    (h6 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h7 : (zd ≥ 0))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h10 : (zz = (if (g1 > 0) then 1 else 0)))
    (h11 : (wp ≥ 0))
    (h12 : (yd ≥ 0))
    (h13 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h14 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h15 : (k = (2 * kap)))
    (h16 : (fw = (wp + (R - g1))))
    (h17 : (x = (e2 + wp)))
    (h18 : (v = (kap - (2 * x))))
    (h19 : (sc = ((k + R) - g1)))
    (h20 : (cost = (loss - k)))
    (h21 : (loss = (-(o + (2 * fw)))))
    (h22 : (a = 0))
    (h23 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h24 : (charge ≥ 0))
    (h25 : (charge ≥ (g1 - orderH)))
    (h26 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h27 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h28 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h9 branch0
    clear h9
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h10
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h6
        by_cases branch3 : ((g + zd) ≤ (g1 + yd))
        · rw [min_eq_left branch3] at h13
          by_cases branch4 : (wp ≤ (g1 + yd))
          · rw [min_eq_left branch4] at h14
            clear * - premise0 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h10 h8 h7 h6 h5 h4 h3 h1
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h14
            clear * - branch1 premise0 h24 h22 h21 h20 h17 h16 h14 h13 h12 h10 h8 h6 h5 h4 h3 h0
            omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h13
          clear * - branch1 premise0 h24 h22 h21 h20 h17 h16 h13 h12 h10 h8 h6 h5 h4 h3 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h6
        clear * - branch0 h24 h20 h17 h11 h10 h8 h6 h5 h4 h3 h0
        omega
    · rw [if_neg branch1] at h10
      clear * - branch1 premise0 branch0 h24 h22 h21 h20 h17 h16 h11 h10 h8 h5 h4 h3 h0
      omega
  · clear h9
    by_cases branch5 : (g1 > 0)
    · rw [if_pos branch5] at h10
      by_cases branch6 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch6] at h6
        clear * - branch6 branch0 h24 h20 h17 h11 h10 h8 h6 h5 h4 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch6)] at h6
        clear * - h24 h20 h17 h11 h10 h8 h6 h5 h4 h2 h0
        omega
    · rw [if_neg branch5] at h10
      by_cases branch7 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch7] at h6
        clear * - branch0 h24 h20 h17 h11 h10 h8 h6 h5 h4 h3 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h6
        clear * - h24 h20 h17 h11 h10 h8 h6 h5 h4 h2 h0
        omega


end B6407TerminalOrderArithmetic
