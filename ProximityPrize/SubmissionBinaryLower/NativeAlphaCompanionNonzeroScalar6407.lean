import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

theorem alpha_companion_exterior_nonzero (o g a h yy m k P Q loss R T th ep pb pa g1 zz e2 wp Z Pi zd : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : ((yy = 0) ∨ (yy = 1)))
    (h10 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (zd ≥ 0))
    (h12 : (o = ((2 * e2) + zz)))
    (h13 : (Q = (e2 + (2 * g1))))
    (h14 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h15 : (pa = (((max 0 (th - ep - a)) + 1) / 2)))
    (h16 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h17 : (Q ≥ ((o + g) - a - R - pa)))
    (h18 : (wp ≥ 0))
    (h19 : (P = (e2 + (2 * wp))))
    (h20 : (P ≥ (g - 0 - R - pb)))
    (h21 : (Pi = (max a (max (4 * m) (((2 * m) + a) - h)))))
    (h22 : ((4 * T) ≥ (-(Pi + 1))))
    (h23 : ((Z > 0) → ((Z ≤ (max (-(zd + R)) (-(g1 + T)))) ∧ ((4 * Z) ≤ (max (Pi - (4 * zd)) (-(zz + (4 * T))))))))
    : (((2 * loss) + (2 * Z)) ≤ ((4 * k) + P + e2 + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h16 branch0
    clear h16
    by_cases branch1 : (Z > 0)
    · obtain ⟨premise1_0,premise1_1⟩ := h23 branch1
      clear h23
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h8
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h14
          by_cases branch4 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch4] at h15
            by_cases branch5 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch5] at h21
              clear * - branch5 branch4 branch0 h1 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h21
              by_cases branch6 : (a ≤ (4 * m))
              · rw [max_eq_right branch6] at h21
                by_cases branch7 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch7] at premise1_0
                  clear * - branch3 premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h3 h1 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch7)] at premise1_0
                  clear * - branch4 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h21
                clear * - branch6 branch4 branch3 branch0 h1
                omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h15
            by_cases branch8 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch8] at h21
              by_cases branch9 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch9] at h21
                by_cases branch10 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch10] at premise1_0
                  by_cases branch11 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch11] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch11)] at premise1_1
                    clear * - branch10 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch10)] at premise1_0
                  by_cases branch12 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch12] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch12)] at premise1_1
                    clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch9)] at h21
                clear * - branch9 branch3 branch0 h1
                omega
            · rw [max_eq_left (le_of_not_ge branch8)] at h21
              by_cases branch13 : (a ≤ (4 * m))
              · rw [max_eq_right branch13] at h21
                by_cases branch14 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch14] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch14)] at premise1_0
                  clear * - branch8 premise1_0 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                  omega
              · rw [max_eq_left (le_of_not_ge branch13)] at h21
                clear * - branch13 branch8 branch3 branch0 h1
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h14
          by_cases branch15 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch15] at h15
            by_cases branch16 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch16] at h21
              clear * - branch16 branch15 branch3 branch0 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch16)] at h21
              by_cases branch17 : (a ≤ (4 * m))
              · rw [max_eq_right branch17] at h21
                by_cases branch18 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch18] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch18)] at premise1_0
                  clear * - branch15 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch17)] at h21
                clear * - branch17 branch15 branch0 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch15)] at h15
            by_cases branch19 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch19] at h21
              by_cases branch20 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch20] at h21
                by_cases branch21 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch21] at premise1_0
                  by_cases branch22 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch22] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch22)] at premise1_1
                    clear * - branch21 branch3 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch21)] at premise1_0
                  by_cases branch23 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch23] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch23)] at premise1_1
                    clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch20)] at h21
                by_cases branch24 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch24] at premise1_0
                  by_cases branch25 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch25] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch25)] at premise1_1
                    clear * - branch24 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch24)] at premise1_0
                  by_cases branch26 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch26] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch26)] at premise1_1
                    clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
            · rw [max_eq_left (le_of_not_ge branch19)] at h21
              by_cases branch27 : (a ≤ (4 * m))
              · rw [max_eq_right branch27] at h21
                by_cases branch28 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch28] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                  omega
                · rw [max_eq_left (le_of_not_ge branch28)] at premise1_0
                  by_cases branch29 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch29] at premise1_1
                    clear * - branch29 branch15 premise1_1 premise1_0 premise0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch29)] at premise1_1
                    clear * - premise1_1 premise1_0 branch1 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch27)] at h21
                by_cases branch30 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch30] at premise1_0
                  clear * - branch19 premise1_0 premise0 branch0 h22 h21 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch30)] at premise1_0
                  by_cases branch31 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch31] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch31)] at premise1_1
                    clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h8
        clear * - branch2 branch0 h6 h5
        omega
    · clear h23
      by_cases branch32 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch32] at h8
        clear * - branch1 branch0 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch32)] at h8
        clear * - branch32 branch0 h6 h5
        omega
  · clear h16
    by_cases branch33 : (Z > 0)
    · obtain ⟨premise33_0,premise33_1⟩ := h23 branch33
      clear h23
      by_cases branch34 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch34] at h8
        by_cases branch35 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch35] at h14
          by_cases branch36 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch36] at h15
            by_cases branch37 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch37] at h21
              by_cases branch38 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch38] at h21
                by_cases branch39 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch39] at premise33_0
                  by_cases branch40 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch40] at premise33_1
                    clear * - branch37 branch36 branch34 premise33_1 branch33 h22 h21 h10 h6 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch40)] at premise33_1
                    clear * - branch37 branch36 branch34 premise33_1 branch33 h21 h11 h6 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch39)] at premise33_0
                  by_cases branch41 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch41] at premise33_1
                    clear * - branch36 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch41)] at premise33_1
                    clear * - branch37 branch36 branch34 premise33_1 branch33 h21 h11 h6 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch38)] at h21
                clear * - branch38 branch35 branch34 h6 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch37)] at h21
              by_cases branch42 : (a ≤ (4 * m))
              · rw [max_eq_right branch42] at h21
                by_cases branch43 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch43] at premise33_0
                  by_cases branch44 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch44] at premise33_1
                    clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch44)] at premise33_1
                    clear * - premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch43)] at premise33_0
                  by_cases branch45 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch45] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch45)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch42)] at h21
                clear * - branch42 branch37 branch35 branch34 h6 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch36)] at h15
            by_cases branch46 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch46] at h21
              by_cases branch47 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch47] at h21
                by_cases branch48 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch48] at premise33_0
                  by_cases branch49 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch49] at premise33_1
                    clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch49)] at premise33_1
                    clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch48)] at premise33_0
                  by_cases branch50 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch50] at premise33_1
                    clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch50)] at premise33_1
                    clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch47)] at h21
                clear * - branch47 branch35 branch34 h6 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch46)] at h21
              by_cases branch51 : (a ≤ (4 * m))
              · rw [max_eq_right branch51] at h21
                by_cases branch52 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch52] at premise33_0
                  by_cases branch53 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch53] at premise33_1
                    clear * - branch46 branch36 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch53)] at premise33_1
                    clear * - branch46 branch36 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch52)] at premise33_0
                  by_cases branch54 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch54] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch54)] at premise33_1
                    clear * - branch46 branch36 premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch51)] at h21
                clear * - branch51 branch46 branch36 branch35 branch34 h6
                omega
        · rw [max_eq_left (le_of_not_ge branch35)] at h14
          by_cases branch55 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch55] at h15
            by_cases branch56 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch56] at h21
              clear * - branch56 branch55 branch35 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch56)] at h21
              by_cases branch57 : (a ≤ (4 * m))
              · rw [max_eq_right branch57] at h21
                by_cases branch58 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch58] at premise33_0
                  by_cases branch59 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch59] at premise33_1
                    clear * - branch35 premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch59)] at premise33_1
                    clear * - branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch58)] at premise33_0
                  by_cases branch60 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch60] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch60)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch57)] at h21
                clear * - branch57 branch55 branch34 h6 h4
                omega
          · rw [max_eq_left (le_of_not_ge branch55)] at h15
            by_cases branch61 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch61] at h21
              by_cases branch62 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch62] at h21
                by_cases branch63 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch63] at premise33_0
                  by_cases branch64 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch64] at premise33_1
                    clear * - branch62 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch64)] at premise33_1
                    clear * - branch62 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch63)] at premise33_0
                  by_cases branch65 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch65] at premise33_1
                    clear * - branch62 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch65)] at premise33_1
                    clear * - branch62 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
              · rw [max_eq_left (le_of_not_ge branch62)] at h21
                by_cases branch66 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch66] at premise33_0
                  by_cases branch67 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch67] at premise33_1
                    clear * - branch62 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch67)] at premise33_1
                    clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch66)] at premise33_0
                  by_cases branch68 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch68] at premise33_1
                    clear * - branch62 branch34 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch68)] at premise33_1
                    clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch61)] at h21
              by_cases branch69 : (a ≤ (4 * m))
              · rw [max_eq_right branch69] at h21
                by_cases branch70 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch70] at premise33_0
                  by_cases branch71 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch71] at premise33_1
                    clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch71)] at premise33_1
                    clear * - branch55 branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch70)] at premise33_0
                  by_cases branch72 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch72] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch72)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch69)] at h21
                by_cases branch73 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch73] at premise33_0
                  by_cases branch74 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch74] at premise33_1
                    clear * - branch61 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch74)] at premise33_1
                    clear * - branch61 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch73)] at premise33_0
                  by_cases branch75 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch75] at premise33_1
                    clear * - branch61 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch75)] at premise33_1
                    clear * - branch61 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
                    omega
      · rw [max_eq_left (le_of_not_ge branch34)] at h8
        by_cases branch76 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch76] at h14
          by_cases branch77 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch77] at h15
            by_cases branch78 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch78] at h21
              by_cases branch79 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch79] at h21
                by_cases branch80 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch80] at premise33_0
                  by_cases branch81 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch81] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch81)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch80)] at premise33_0
                  by_cases branch82 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch82] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch82)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch79)] at h21
                by_cases branch83 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch83] at premise33_0
                  by_cases branch84 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch84] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch84)] at premise33_1
                    clear * - branch79 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch83)] at premise33_0
                  by_cases branch85 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch85] at premise33_1
                    clear * - branch79 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch85)] at premise33_1
                    clear * - branch79 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch78)] at h21
              by_cases branch86 : (a ≤ (4 * m))
              · rw [max_eq_right branch86] at h21
                by_cases branch87 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch87] at premise33_0
                  by_cases branch88 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch88] at premise33_1
                    clear * - premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch88)] at premise33_1
                    clear * - premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch87)] at premise33_0
                  by_cases branch89 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch89] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch89)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch86)] at h21
                by_cases branch90 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch90] at premise33_0
                  by_cases branch91 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch91] at premise33_1
                    clear * - branch78 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch91)] at premise33_1
                    clear * - branch78 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch90)] at premise33_0
                  by_cases branch92 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch92] at premise33_1
                    clear * - branch78 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch92)] at premise33_1
                    clear * - branch78 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
                    omega
          · rw [max_eq_left (le_of_not_ge branch77)] at h15
            by_cases branch93 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch93] at h21
              by_cases branch94 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch94] at h21
                by_cases branch95 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch95] at premise33_0
                  by_cases branch96 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch96] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch96)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch95)] at premise33_0
                  by_cases branch97 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch97] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch97)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch94)] at h21
                by_cases branch98 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch98] at premise33_0
                  by_cases branch99 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch99] at premise33_1
                    clear * - branch94 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch99)] at premise33_1
                    clear * - branch94 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch98)] at premise33_0
                  by_cases branch100 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch100] at premise33_1
                    clear * - branch94 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch100)] at premise33_1
                    clear * - branch94 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch93)] at h21
              by_cases branch101 : (a ≤ (4 * m))
              · rw [max_eq_right branch101] at h21
                by_cases branch102 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch102] at premise33_0
                  by_cases branch103 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch103] at premise33_1
                    clear * - branch93 branch77 branch76 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch103)] at premise33_1
                    clear * - branch93 branch77 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch102)] at premise33_0
                  by_cases branch104 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch104] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch104)] at premise33_1
                    clear * - branch93 branch77 branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch101)] at h21
                by_cases branch105 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch105] at premise33_0
                  by_cases branch106 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch106] at premise33_1
                    clear * - branch93 branch77 branch76 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch106)] at premise33_1
                    clear * - branch101 branch93 branch77 branch76 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch105)] at premise33_0
                  by_cases branch107 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch107] at premise33_1
                    clear * - branch93 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch107)] at premise33_1
                    clear * - branch101 branch93 branch77 branch76 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
        · rw [max_eq_left (le_of_not_ge branch76)] at h14
          by_cases branch108 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch108] at h15
            by_cases branch109 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch109] at h21
              clear * - branch109 branch108 branch76 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch109)] at h21
              by_cases branch110 : (a ≤ (4 * m))
              · rw [max_eq_right branch110] at h21
                by_cases branch111 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch111] at premise33_0
                  by_cases branch112 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch112] at premise33_1
                    clear * - branch76 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch112)] at premise33_1
                    clear * - branch76 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch111)] at premise33_0
                  by_cases branch113 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch113] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch113)] at premise33_1
                    clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch110)] at h21
                by_cases branch114 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch114] at premise33_0
                  by_cases branch115 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch115] at premise33_1
                    clear * - branch108 branch76 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch115)] at premise33_1
                    clear * - branch108 branch76 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch114)] at premise33_0
                  by_cases branch116 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch116] at premise33_1
                    clear * - branch108 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch116)] at premise33_1
                    clear * - branch108 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
                    omega
          · rw [max_eq_left (le_of_not_ge branch108)] at h15
            by_cases branch117 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch117] at h21
              by_cases branch118 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch118] at h21
                by_cases branch119 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch119] at premise33_0
                  by_cases branch120 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch120] at premise33_1
                    clear * - branch118 branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch120)] at premise33_1
                    clear * - branch118 branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch119)] at premise33_0
                  by_cases branch121 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch121] at premise33_1
                    clear * - branch118 branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch121)] at premise33_1
                    clear * - branch118 branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
              · rw [max_eq_left (le_of_not_ge branch118)] at h21
                by_cases branch122 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch122] at premise33_0
                  by_cases branch123 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch123] at premise33_1
                    clear * - branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch123)] at premise33_1
                    clear * - branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch122)] at premise33_0
                  by_cases branch124 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch124] at premise33_1
                    clear * - branch76 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch124)] at premise33_1
                    clear * - branch76 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch117)] at h21
              by_cases branch125 : (a ≤ (4 * m))
              · rw [max_eq_right branch125] at h21
                by_cases branch126 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch126] at premise33_0
                  by_cases branch127 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch127] at premise33_1
                    clear * - branch125 branch108 branch76 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch127)] at premise33_1
                    clear * - branch108 branch76 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch126)] at premise33_0
                  by_cases branch128 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch128] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch128)] at premise33_1
                    clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch125)] at h21
                by_cases branch129 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch129] at premise33_0
                  by_cases branch130 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch130] at premise33_1
                    clear * - branch117 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch130)] at premise33_1
                    clear * - branch117 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch129)] at premise33_0
                  by_cases branch131 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch131] at premise33_1
                    clear * - branch117 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch131)] at premise33_1
                    clear * - branch117 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
    · clear h23
      by_cases branch132 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch132] at h8
        clear * - branch132 branch33 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch132)] at h8
        clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1 h0
        omega

theorem alpha_companion_high_nonzero (o g a h yy m k P Q loss R T th ep pb pa g1 zz e2 wp Z Pi zd : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 0)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : ((yy = 0) ∨ (yy = 1)))
    (h10 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (zd ≥ 0))
    (h12 : (o = ((2 * e2) + zz)))
    (h13 : (Q = (e2 + (2 * g1))))
    (h14 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h15 : (pa = (((max 0 (th - ep - a)) + 1) / 2)))
    (h16 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h17 : (Q ≥ ((o + g) - a - R - pa)))
    (h18 : (wp ≥ 0))
    (h19 : (P = (e2 + (2 * wp))))
    (h20 : (P ≥ (g - 0 - R - pb)))
    (h21 : (Pi = (max a (max ((4 * m) - 1) (((2 * m) + a) - h)))))
    (h22 : ((4 * T) ≥ (-(Pi + 1))))
    (h23 : ((Z > 0) → ((Z ≤ (max (-(zd + R)) (-(g1 + T)))) ∧ ((4 * Z) ≤ (max (Pi - (4 * zd)) (-(zz + (4 * T))))))))
    : (((2 * loss) + (2 * Z)) ≤ ((4 * k) + P + e2 + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h16 branch0
    clear h16
    by_cases branch1 : (Z > 0)
    · obtain ⟨premise1_0,premise1_1⟩ := h23 branch1
      clear h23
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h8
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h14
          by_cases branch4 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch4] at h15
            by_cases branch5 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch5] at h21
              clear * - branch5 branch4 branch0 h1 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h21
              by_cases branch6 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch6] at h21
                by_cases branch7 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch7] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch7)] at premise1_0
                  clear * - branch4 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h21
                clear * - branch6 branch4 branch3 branch0 h1
                omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h15
            by_cases branch8 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch8] at h21
              by_cases branch9 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch9] at h21
                by_cases branch10 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch10] at premise1_0
                  by_cases branch11 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch11] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch11)] at premise1_1
                    clear * - branch10 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch10)] at premise1_0
                  by_cases branch12 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch12] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch12)] at premise1_1
                    clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch9)] at h21
                clear * - branch9 branch3 branch0 h1
                omega
            · rw [max_eq_left (le_of_not_ge branch8)] at h21
              by_cases branch13 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch13] at h21
                by_cases branch14 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch14] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch14)] at premise1_0
                  clear * - branch8 premise1_0 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                  omega
              · rw [max_eq_left (le_of_not_ge branch13)] at h21
                clear * - branch13 branch8 branch4 branch3 branch0
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h14
          by_cases branch15 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch15] at h15
            by_cases branch16 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch16] at h21
              clear * - branch16 branch15 branch3 branch0 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch16)] at h21
              by_cases branch17 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch17] at h21
                by_cases branch18 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch18] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch18)] at premise1_0
                  clear * - branch15 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch17)] at h21
                clear * - branch17 branch15 branch0 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch15)] at h15
            by_cases branch19 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch19] at h21
              by_cases branch20 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch20] at h21
                by_cases branch21 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch21] at premise1_0
                  by_cases branch22 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch22] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch22)] at premise1_1
                    clear * - branch21 branch3 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch21)] at premise1_0
                  by_cases branch23 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch23] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch23)] at premise1_1
                    clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch20)] at h21
                by_cases branch24 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch24] at premise1_0
                  by_cases branch25 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch25] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch25)] at premise1_1
                    clear * - branch24 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch24)] at premise1_0
                  by_cases branch26 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch26] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch26)] at premise1_1
                    clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
            · rw [max_eq_left (le_of_not_ge branch19)] at h21
              by_cases branch27 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch27] at h21
                by_cases branch28 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch28] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                  omega
                · rw [max_eq_left (le_of_not_ge branch28)] at premise1_0
                  by_cases branch29 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch29] at premise1_1
                    clear * - branch29 branch15 premise1_1 premise1_0 premise0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch29)] at premise1_1
                    clear * - premise1_1 premise1_0 branch1 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch27)] at h21
                by_cases branch30 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch30] at premise1_0
                  clear * - branch19 premise1_0 premise0 branch0 h22 h21 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch30)] at premise1_0
                  by_cases branch31 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch31] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch31)] at premise1_1
                    clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h8
        clear * - branch2 branch0 h6 h5
        omega
    · clear h23
      by_cases branch32 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch32] at h8
        clear * - branch1 branch0 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch32)] at h8
        clear * - branch32 branch0 h6 h5
        omega
  · clear h16
    by_cases branch33 : (Z > 0)
    · obtain ⟨premise33_0,premise33_1⟩ := h23 branch33
      clear h23
      by_cases branch34 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch34] at h8
        by_cases branch35 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch35] at h14
          by_cases branch36 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch36] at h15
            by_cases branch37 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch37] at h21
              by_cases branch38 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch38] at h21
                by_cases branch39 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch39] at premise33_0
                  by_cases branch40 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch40] at premise33_1
                    clear * - branch36 premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch40)] at premise33_1
                    clear * - branch36 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch39)] at premise33_0
                  by_cases branch41 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch41] at premise33_1
                    clear * - branch36 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch41)] at premise33_1
                    clear * - branch36 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch38)] at h21
                clear * - branch38 branch35 branch34 h6 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch37)] at h21
              by_cases branch42 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch42] at h21
                by_cases branch43 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch43] at premise33_0
                  by_cases branch44 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch44] at premise33_1
                    clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch44)] at premise33_1
                    clear * - premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch43)] at premise33_0
                  by_cases branch45 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch45] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch45)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch42)] at h21
                clear * - branch42 branch37 branch35 branch34 h6 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch36)] at h15
            by_cases branch46 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch46] at h21
              by_cases branch47 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch47] at h21
                by_cases branch48 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch48] at premise33_0
                  by_cases branch49 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch49] at premise33_1
                    clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch49)] at premise33_1
                    clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch48)] at premise33_0
                  by_cases branch50 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch50] at premise33_1
                    clear * - premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch50)] at premise33_1
                    clear * - premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch47)] at h21
                clear * - branch47 branch35 branch34 h6 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch46)] at h21
              by_cases branch51 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch51] at h21
                by_cases branch52 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch52] at premise33_0
                  by_cases branch53 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch53] at premise33_1
                    clear * - branch46 branch36 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch53)] at premise33_1
                    clear * - branch46 branch36 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch52)] at premise33_0
                  by_cases branch54 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch54] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch54)] at premise33_1
                    clear * - branch46 branch36 branch35 premise33_1 premise33_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch51)] at h21
                clear * - branch51 branch46 branch36 branch35 branch34 h6
                omega
        · rw [max_eq_left (le_of_not_ge branch35)] at h14
          by_cases branch55 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch55] at h15
            by_cases branch56 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch56] at h21
              by_cases branch57 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch57] at h21
                clear * - branch57 branch56 branch55 branch35 branch0
                omega
              · rw [max_eq_left (le_of_not_ge branch57)] at h21
                by_cases branch58 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch58] at premise33_0
                  by_cases branch59 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch59] at premise33_1
                    clear * - branch56 branch55 branch35 branch34 premise33_1 branch33 h22 h21 h10 h6
                    omega
                  · rw [max_eq_left (le_of_not_ge branch59)] at premise33_1
                    clear * - branch56 branch55 branch35 branch34 premise33_1 branch33 h21 h11 h6
                    omega
                · rw [max_eq_left (le_of_not_ge branch58)] at premise33_0
                  by_cases branch60 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch60] at premise33_1
                    clear * - branch55 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch60)] at premise33_1
                    clear * - branch56 branch55 branch35 branch34 premise33_1 branch33 h21 h11 h6
                    omega
            · rw [max_eq_left (le_of_not_ge branch56)] at h21
              by_cases branch61 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch61] at h21
                by_cases branch62 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch62] at premise33_0
                  by_cases branch63 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch63] at premise33_1
                    clear * - branch35 premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch63)] at premise33_1
                    clear * - branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch62)] at premise33_0
                  by_cases branch64 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch64] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch64)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch61)] at h21
                by_cases branch65 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch65] at premise33_0
                  by_cases branch66 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch66] at premise33_1
                    clear * - branch61 branch55 branch34 premise33_1 branch33 h22 h21 h10 h6
                    omega
                  · rw [max_eq_left (le_of_not_ge branch66)] at premise33_1
                    clear * - branch61 branch55 branch34 premise33_1 branch33 h21 h11 h6
                    omega
                · rw [max_eq_left (le_of_not_ge branch65)] at premise33_0
                  by_cases branch67 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch67] at premise33_1
                    clear * - branch55 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch67)] at premise33_1
                    clear * - branch61 branch55 branch34 premise33_1 branch33 h21 h11 h6
                    omega
          · rw [max_eq_left (le_of_not_ge branch55)] at h15
            by_cases branch68 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch68] at h21
              by_cases branch69 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch69] at h21
                by_cases branch70 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch70] at premise33_0
                  by_cases branch71 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch71] at premise33_1
                    clear * - branch69 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch71)] at premise33_1
                    clear * - branch69 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch70)] at premise33_0
                  by_cases branch72 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch72] at premise33_1
                    clear * - branch69 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch72)] at premise33_1
                    clear * - branch69 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
              · rw [max_eq_left (le_of_not_ge branch69)] at h21
                by_cases branch73 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch73] at premise33_0
                  by_cases branch74 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch74] at premise33_1
                    clear * - branch69 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch74)] at premise33_1
                    clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch73)] at premise33_0
                  by_cases branch75 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch75] at premise33_1
                    clear * - branch69 branch34 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch75)] at premise33_1
                    clear * - branch35 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch68)] at h21
              by_cases branch76 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch76] at h21
                by_cases branch77 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch77] at premise33_0
                  by_cases branch78 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch78] at premise33_1
                    clear * - premise33_1 branch33 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch78)] at premise33_1
                    clear * - branch55 branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch77)] at premise33_0
                  by_cases branch79 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch79] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch79)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch76)] at h21
                by_cases branch80 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch80] at premise33_0
                  by_cases branch81 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch81] at premise33_1
                    clear * - branch68 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch81)] at premise33_1
                    clear * - branch68 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch80)] at premise33_0
                  by_cases branch82 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch82] at premise33_1
                    clear * - branch68 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch82)] at premise33_1
                    clear * - branch68 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
                    omega
      · rw [max_eq_left (le_of_not_ge branch34)] at h8
        by_cases branch83 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch83] at h14
          by_cases branch84 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch84] at h15
            by_cases branch85 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch85] at h21
              by_cases branch86 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch86] at h21
                by_cases branch87 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch87] at premise33_0
                  by_cases branch88 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch88] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch88)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch87)] at premise33_0
                  by_cases branch89 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch89] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch89)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch86)] at h21
                by_cases branch90 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch90] at premise33_0
                  by_cases branch91 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch91] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch91)] at premise33_1
                    clear * - branch86 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch90)] at premise33_0
                  by_cases branch92 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch92] at premise33_1
                    clear * - branch86 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch92)] at premise33_1
                    clear * - branch86 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch85)] at h21
              by_cases branch93 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch93] at h21
                by_cases branch94 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch94] at premise33_0
                  by_cases branch95 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch95] at premise33_1
                    clear * - branch85 premise33_1 branch33 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch95)] at premise33_1
                    clear * - premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch94)] at premise33_0
                  by_cases branch96 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch96] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch96)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch93)] at h21
                by_cases branch97 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch97] at premise33_0
                  by_cases branch98 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch98] at premise33_1
                    clear * - branch85 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch98)] at premise33_1
                    clear * - branch85 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch97)] at premise33_0
                  by_cases branch99 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch99] at premise33_1
                    clear * - branch85 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch99)] at premise33_1
                    clear * - branch85 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
                    omega
          · rw [max_eq_left (le_of_not_ge branch84)] at h15
            by_cases branch100 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch100] at h21
              by_cases branch101 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch101] at h21
                by_cases branch102 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch102] at premise33_0
                  by_cases branch103 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch103] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch103)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch102)] at premise33_0
                  by_cases branch104 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch104] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch104)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch101)] at h21
                by_cases branch105 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch105] at premise33_0
                  by_cases branch106 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch106] at premise33_1
                    clear * - branch101 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch106)] at premise33_1
                    clear * - branch101 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch105)] at premise33_0
                  by_cases branch107 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch107] at premise33_1
                    clear * - branch101 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch107)] at premise33_1
                    clear * - branch101 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch100)] at h21
              by_cases branch108 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch108] at h21
                by_cases branch109 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch109] at premise33_0
                  by_cases branch110 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch110] at premise33_1
                    clear * - branch100 branch84 branch83 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch110)] at premise33_1
                    clear * - branch100 branch84 branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch109)] at premise33_0
                  by_cases branch111 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch111] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch111)] at premise33_1
                    clear * - branch100 branch84 branch83 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch108)] at h21
                by_cases branch112 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch112] at premise33_0
                  by_cases branch113 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch113] at premise33_1
                    clear * - branch100 branch84 branch83 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch113)] at premise33_1
                    clear * - branch108 branch100 branch84 branch83 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch112)] at premise33_0
                  by_cases branch114 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch114] at premise33_1
                    clear * - branch100 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch114)] at premise33_1
                    clear * - branch108 branch100 branch84 branch83 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
        · rw [max_eq_left (le_of_not_ge branch83)] at h14
          by_cases branch115 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch115] at h15
            by_cases branch116 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch116] at h21
              by_cases branch117 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch117] at h21
                clear * - branch117 branch116 branch115 branch83 branch34 h6
                omega
              · rw [max_eq_left (le_of_not_ge branch117)] at h21
                by_cases branch118 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch118] at premise33_0
                  by_cases branch119 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch119] at premise33_1
                    clear * - branch115 branch83 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch119)] at premise33_1
                    clear * - branch115 branch83 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch118)] at premise33_0
                  by_cases branch120 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch120] at premise33_1
                    clear * - branch115 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch120)] at premise33_1
                    clear * - branch115 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
                    omega
            · rw [max_eq_left (le_of_not_ge branch116)] at h21
              by_cases branch121 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch121] at h21
                by_cases branch122 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch122] at premise33_0
                  by_cases branch123 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch123] at premise33_1
                    clear * - branch121 branch83 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch123)] at premise33_1
                    clear * - branch83 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch122)] at premise33_0
                  by_cases branch124 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch124] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch124)] at premise33_1
                    clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch121)] at h21
                by_cases branch125 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch125] at premise33_0
                  by_cases branch126 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch126] at premise33_1
                    clear * - branch116 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch126)] at premise33_1
                    clear * - branch116 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch125)] at premise33_0
                  by_cases branch127 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch127] at premise33_1
                    clear * - branch115 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch127)] at premise33_1
                    clear * - branch115 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
                    omega
          · rw [max_eq_left (le_of_not_ge branch115)] at h15
            by_cases branch128 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch128] at h21
              by_cases branch129 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch129] at h21
                by_cases branch130 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch130] at premise33_0
                  by_cases branch131 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch131] at premise33_1
                    clear * - branch129 branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch131)] at premise33_1
                    clear * - branch129 branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch130)] at premise33_0
                  by_cases branch132 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch132] at premise33_1
                    clear * - branch129 branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch132)] at premise33_1
                    clear * - branch129 branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
              · rw [max_eq_left (le_of_not_ge branch129)] at h21
                by_cases branch133 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch133] at premise33_0
                  by_cases branch134 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch134] at premise33_1
                    clear * - branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch134)] at premise33_1
                    clear * - branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch133)] at premise33_0
                  by_cases branch135 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch135] at premise33_1
                    clear * - branch83 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch135)] at premise33_1
                    clear * - branch83 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch128)] at h21
              by_cases branch136 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch136] at h21
                by_cases branch137 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch137] at premise33_0
                  by_cases branch138 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch138] at premise33_1
                    clear * - branch136 branch128 branch115 branch34 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch138)] at premise33_1
                    clear * - branch115 branch83 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch137)] at premise33_0
                  by_cases branch139 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch139] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch139)] at premise33_1
                    clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch136)] at h21
                by_cases branch140 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch140] at premise33_0
                  by_cases branch141 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch141] at premise33_1
                    clear * - branch128 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch141)] at premise33_1
                    clear * - branch128 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch140)] at premise33_0
                  by_cases branch142 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch142] at premise33_1
                    clear * - branch128 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch142)] at premise33_1
                    clear * - branch128 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
    · clear h23
      by_cases branch143 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch143] at h8
        clear * - branch143 branch33 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch143)] at h8
        clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1 h0
        omega

theorem alpha_companion_low_nonzero (o g a h yy m k P Q loss R T th ep pb pa g1 zz e2 wp Z Pi zd : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h9 : ((yy = 0) ∨ (yy = 1)))
    (h10 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (zd ≥ 0))
    (h12 : (o = ((2 * e2) + zz)))
    (h13 : (Q = (e2 + (2 * g1))))
    (h14 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h15 : (pa = (((max 0 (th - ep - a)) + 1) / 2)))
    (h16 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h17 : (Q ≥ ((o + g) - a - R - pa)))
    (h18 : (wp ≥ 0))
    (h19 : (P = (e2 + (2 * wp))))
    (h20 : (P ≥ (g - 1 - R - pb)))
    (h21 : (Pi = (max (a + 3) (max ((4 * m) + 3) (((2 * m) + a + 2) - h)))))
    (h22 : ((4 * T) ≥ (-(Pi + 1))))
    (h23 : ((Z > 0) → ((Z ≤ (max (-(zd + R)) (-(g1 + T)))) ∧ ((4 * Z) ≤ (max (Pi - (4 * zd)) (-(zz + (4 * T))))))))
    : (((2 * loss) + (2 * Z)) ≤ ((4 * k) + P + e2 + 14)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h16 branch0
    clear h16
    by_cases branch1 : (Z > 0)
    · obtain ⟨premise1_0,premise1_1⟩ := h23 branch1
      clear h23
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h8
        by_cases branch3 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch3] at h14
          by_cases branch4 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch4] at h15
            by_cases branch5 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch5] at h21
              clear * - branch5 branch4 branch0 h1 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h21
              by_cases branch6 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch6] at h21
                by_cases branch7 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch7] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch7)] at premise1_0
                  clear * - branch4 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h21
                clear * - branch6 branch4 branch3 branch0 h1
                omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h15
            by_cases branch8 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch8] at h21
              by_cases branch9 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch9] at h21
                by_cases branch10 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch10] at premise1_0
                  by_cases branch11 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch11] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch11)] at premise1_1
                    clear * - branch10 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch10)] at premise1_0
                  by_cases branch12 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch12] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch12)] at premise1_1
                    clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch9)] at h21
                clear * - branch9 branch3 branch0 h1
                omega
            · rw [max_eq_left (le_of_not_ge branch8)] at h21
              by_cases branch13 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch13] at h21
                by_cases branch14 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch14] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch14)] at premise1_0
                  clear * - branch8 premise1_0 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                  omega
              · rw [max_eq_left (le_of_not_ge branch13)] at h21
                clear * - branch13 branch8 branch3 branch0 h1
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h14
          by_cases branch15 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch15] at h15
            by_cases branch16 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch16] at h21
              clear * - branch16 branch15 branch0 h1 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch16)] at h21
              by_cases branch17 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch17] at h21
                by_cases branch18 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch18] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch18)] at premise1_0
                  clear * - branch15 premise1_0 branch1 premise0 h20 h14 h12 h11 h10 h8 h7 h6 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch17)] at h21
                clear * - branch17 branch15 branch0 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch15)] at h15
            by_cases branch19 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch19] at h21
              by_cases branch20 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch20] at h21
                by_cases branch21 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch21] at premise1_0
                  by_cases branch22 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch22] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch22)] at premise1_1
                    clear * - branch21 branch3 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch21)] at premise1_0
                  by_cases branch23 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch23] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch23)] at premise1_1
                    clear * - branch3 premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch20)] at h21
                by_cases branch24 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch24] at premise1_0
                  by_cases branch25 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch25] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch25)] at premise1_1
                    clear * - branch24 premise1_1 premise0 branch0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch24)] at premise1_0
                  by_cases branch26 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch26] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch26)] at premise1_1
                    clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
            · rw [max_eq_left (le_of_not_ge branch19)] at h21
              by_cases branch27 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch27] at h21
                by_cases branch28 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch28] at premise1_0
                  clear * - premise1_0 premise0 h22 h21 h20 h17 h15 h14 h13 h8 h7 h6 h5 h3
                  omega
                · rw [max_eq_left (le_of_not_ge branch28)] at premise1_0
                  by_cases branch29 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch29] at premise1_1
                    clear * - branch29 branch15 premise1_1 premise1_0 premise0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch29)] at premise1_1
                    clear * - premise1_1 premise1_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch27)] at h21
                by_cases branch30 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch30] at premise1_0
                  clear * - branch19 premise1_0 premise0 branch0 h22 h21 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch30)] at premise1_0
                  by_cases branch31 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch31] at premise1_1
                    clear * - premise1_1 premise0 branch0 h22 h21 h20 h14 h12 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch31)] at premise1_1
                    clear * - premise1_1 premise0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h5 h3
                    omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h8
        clear * - branch2 branch0 h6 h5
        omega
    · clear h23
      by_cases branch32 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch32] at h8
        clear * - branch1 branch0 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch32)] at h8
        clear * - branch32 branch0 h6 h5
        omega
  · clear h16
    by_cases branch33 : (Z > 0)
    · obtain ⟨premise33_0,premise33_1⟩ := h23 branch33
      clear h23
      by_cases branch34 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch34] at h8
        by_cases branch35 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch35] at h14
          by_cases branch36 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch36] at h15
            by_cases branch37 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch37] at h21
              clear * - branch37 branch36 branch34 h9 h6 h3 h2 h1 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch37)] at h21
              by_cases branch38 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch38] at h21
                by_cases branch39 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch39] at premise33_0
                  by_cases branch40 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch40] at premise33_1
                    clear * - branch34 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch40)] at premise33_1
                    clear * - branch34 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch39)] at premise33_0
                  by_cases branch41 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch41] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch41)] at premise33_1
                    clear * - branch37 branch35 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1 h0
                    omega
              · rw [max_eq_left (le_of_not_ge branch38)] at h21
                clear * - branch38 branch37 branch35 branch34 h6 h0
                omega
          · rw [max_eq_left (le_of_not_ge branch36)] at h15
            by_cases branch42 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch42] at h21
              by_cases branch43 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch43] at h21
                by_cases branch44 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch44] at premise33_0
                  by_cases branch45 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch45] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch45)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch44)] at premise33_0
                  by_cases branch46 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch46] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch46)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch43)] at h21
                clear * - branch43 branch35 branch34 h6 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch42)] at h21
              by_cases branch47 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch47] at h21
                by_cases branch48 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch48] at premise33_0
                  by_cases branch49 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch49] at premise33_1
                    clear * - branch42 branch36 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch49)] at premise33_1
                    clear * - branch42 branch36 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch48)] at premise33_0
                  by_cases branch50 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch50] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch50)] at premise33_1
                    clear * - branch42 branch36 branch35 premise33_1 premise33_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch47)] at h21
                clear * - branch47 branch42 branch36 branch35 branch34 h6
                omega
        · rw [max_eq_left (le_of_not_ge branch35)] at h14
          by_cases branch51 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch51] at h15
            by_cases branch52 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch52] at h21
              clear * - branch52 branch51 branch35 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch52)] at h21
              by_cases branch53 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch53] at h21
                by_cases branch54 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch54] at premise33_0
                  by_cases branch55 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch55] at premise33_1
                    clear * - branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch55)] at premise33_1
                    clear * - branch35 premise33_1 branch33 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch54)] at premise33_0
                  by_cases branch56 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch56] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch56)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch53)] at h21
                clear * - branch53 branch51 branch34 h6 h4
                omega
          · rw [max_eq_left (le_of_not_ge branch51)] at h15
            by_cases branch57 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch57] at h21
              by_cases branch58 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch58] at h21
                by_cases branch59 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch59] at premise33_0
                  by_cases branch60 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch60] at premise33_1
                    clear * - branch58 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch60)] at premise33_1
                    clear * - branch58 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch59)] at premise33_0
                  by_cases branch61 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch61] at premise33_1
                    clear * - branch58 branch35 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch61)] at premise33_1
                    clear * - branch58 branch35 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
              · rw [max_eq_left (le_of_not_ge branch58)] at h21
                by_cases branch62 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch62] at premise33_0
                  by_cases branch63 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch63] at premise33_1
                    clear * - branch35 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch63)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch62)] at premise33_0
                  by_cases branch64 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch64] at premise33_1
                    clear * - branch35 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch64)] at premise33_1
                    clear * - branch35 branch34 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch57)] at h21
              by_cases branch65 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch65] at h21
                by_cases branch66 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch66] at premise33_0
                  by_cases branch67 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch67] at premise33_1
                    clear * - branch65 branch57 branch51 premise33_1 branch0 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch67)] at premise33_1
                    clear * - branch65 branch57 branch51 premise33_1 branch0 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch66)] at premise33_0
                  by_cases branch68 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch68] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 branch0 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch68)] at premise33_1
                    clear * - branch65 branch51 premise33_1 premise33_0 branch0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch65)] at h21
                by_cases branch69 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch69] at premise33_0
                  by_cases branch70 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch70] at premise33_1
                    clear * - branch57 premise33_1 branch33 h22 h21 h19 h18 h12 h9 h8 h7 h6 h5 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch70)] at premise33_1
                    clear * - branch57 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h5 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch69)] at premise33_0
                  by_cases branch71 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch71] at premise33_1
                    clear * - branch57 premise33_1 premise33_0 h22 h21 h20 h19 h18 h14 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch71)] at premise33_1
                    clear * - branch57 premise33_1 premise33_0 h21 h20 h19 h18 h14 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2
                    omega
      · rw [max_eq_left (le_of_not_ge branch34)] at h8
        by_cases branch72 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch72] at h14
          by_cases branch73 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch73] at h15
            by_cases branch74 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch74] at h21
              by_cases branch75 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch75] at h21
                by_cases branch76 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch76] at premise33_0
                  by_cases branch77 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch77] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch77)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch76)] at premise33_0
                  by_cases branch78 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch78] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch78)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch75)] at h21
                by_cases branch79 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch79] at premise33_0
                  by_cases branch80 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch80] at premise33_1
                    clear * - branch75 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch80)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch79)] at premise33_0
                  by_cases branch81 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch81] at premise33_1
                    clear * - branch75 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch81)] at premise33_1
                    clear * - branch75 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch74)] at h21
              by_cases branch82 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch82] at h21
                by_cases branch83 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch83] at premise33_0
                  by_cases branch84 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch84] at premise33_1
                    clear * - branch74 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch84)] at premise33_1
                    clear * - premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch83)] at premise33_0
                  by_cases branch85 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch85] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch85)] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch82)] at h21
                by_cases branch86 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch86] at premise33_0
                  by_cases branch87 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch87] at premise33_1
                    clear * - branch82 branch74 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch87)] at premise33_1
                    clear * - branch74 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch86)] at premise33_0
                  by_cases branch88 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch88] at premise33_1
                    clear * - branch74 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch88)] at premise33_1
                    clear * - branch74 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
                    omega
          · rw [max_eq_left (le_of_not_ge branch73)] at h15
            by_cases branch89 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch89] at h21
              by_cases branch90 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch90] at h21
                by_cases branch91 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch91] at premise33_0
                  by_cases branch92 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch92] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch92)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch91)] at premise33_0
                  by_cases branch93 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch93] at premise33_1
                    clear * - premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch93)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch90)] at h21
                by_cases branch94 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch94] at premise33_0
                  by_cases branch95 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch95] at premise33_1
                    clear * - branch90 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch95)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch94)] at premise33_0
                  by_cases branch96 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch96] at premise33_1
                    clear * - branch90 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch96)] at premise33_1
                    clear * - premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2 h1
                    omega
            · rw [max_eq_left (le_of_not_ge branch89)] at h21
              by_cases branch97 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch97] at h21
                by_cases branch98 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch98] at premise33_0
                  by_cases branch99 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch99] at premise33_1
                    clear * - branch89 branch73 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch99)] at premise33_1
                    clear * - branch89 branch73 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch98)] at premise33_0
                  by_cases branch100 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch100] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch100)] at premise33_1
                    clear * - branch89 branch73 branch72 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch97)] at h21
                by_cases branch101 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch101] at premise33_0
                  by_cases branch102 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch102] at premise33_1
                    clear * - branch97 branch89 branch73 branch72 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch102)] at premise33_1
                    clear * - branch97 branch89 branch73 branch72 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch101)] at premise33_0
                  by_cases branch103 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch103] at premise33_1
                    clear * - branch89 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch103)] at premise33_1
                    clear * - branch97 branch89 branch73 branch72 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
        · rw [max_eq_left (le_of_not_ge branch72)] at h14
          by_cases branch104 : (0 ≤ (th - ep - a))
          · rw [max_eq_right branch104] at h15
            by_cases branch105 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch105] at h21
              clear * - branch105 branch104 branch72 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch105)] at h21
              by_cases branch106 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch106] at h21
                by_cases branch107 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch107] at premise33_0
                  by_cases branch108 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch108] at premise33_1
                    clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch108)] at premise33_1
                    clear * - branch72 branch34 premise33_1 branch33 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch107)] at premise33_0
                  by_cases branch109 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch109] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch109)] at premise33_1
                    clear * - branch34 premise33_1 premise33_0 branch33 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch106)] at h21
                by_cases branch110 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch110] at premise33_0
                  by_cases branch111 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch111] at premise33_1
                    clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch111)] at premise33_1
                    clear * - branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch110)] at premise33_0
                  by_cases branch112 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch112] at premise33_1
                    clear * - branch104 premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch112)] at premise33_1
                    clear * - branch104 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h4 h3
                    omega
          · rw [max_eq_left (le_of_not_ge branch104)] at h15
            by_cases branch113 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
            · rw [max_eq_right branch113] at h21
              by_cases branch114 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
              · rw [max_eq_right branch114] at h21
                by_cases branch115 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch115] at premise33_0
                  by_cases branch116 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch116] at premise33_1
                    clear * - branch114 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch116)] at premise33_1
                    clear * - branch114 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch115)] at premise33_0
                  by_cases branch117 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch117] at premise33_1
                    clear * - branch114 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch117)] at premise33_1
                    clear * - branch114 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
              · rw [max_eq_left (le_of_not_ge branch114)] at h21
                by_cases branch118 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch118] at premise33_0
                  by_cases branch119 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch119] at premise33_1
                    clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch119)] at premise33_1
                    clear * - branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch118)] at premise33_0
                  by_cases branch120 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch120] at premise33_1
                    clear * - branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch120)] at premise33_1
                    clear * - branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch113)] at h21
              by_cases branch121 : ((a + 3) ≤ ((4 * m) + 3))
              · rw [max_eq_right branch121] at h21
                by_cases branch122 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch122] at premise33_0
                  by_cases branch123 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch123] at premise33_1
                    clear * - branch121 branch104 branch72 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch123)] at premise33_1
                    clear * - branch121 branch104 branch72 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch122)] at premise33_0
                  by_cases branch124 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch124] at premise33_1
                    clear * - premise33_1 premise33_0 branch33 h22 h21 h20 h14 h12 h11 h8 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch124)] at premise33_1
                    clear * - branch121 branch104 branch34 premise33_1 premise33_0 h21 h20 h14 h12 h11 h10 h8 h7 h6 h3
                    omega
              · rw [max_eq_left (le_of_not_ge branch121)] at h21
                by_cases branch125 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch125] at premise33_0
                  by_cases branch126 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch126] at premise33_1
                    clear * - branch113 branch104 branch34 premise33_1 h22 h21 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch126)] at premise33_1
                    clear * - branch113 branch104 branch34 premise33_1 h21 h19 h18 h12 h11 h10 h9 h8 h7 h6 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch125)] at premise33_0
                  by_cases branch127 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch127] at premise33_1
                    clear * - branch127 branch113 branch34 premise33_1 premise33_0 h22 h21 h20 h19 h18 h14 h12 h10 h9 h8 h7 h6 h4 h3 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch127)] at premise33_1
                    clear * - branch113 branch34 premise33_1 premise33_0 h21 h20 h19 h18 h14 h12 h11 h10 h9 h8 h7 h6 h4 h3 h2
                    omega
    · clear h23
      by_cases branch128 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch128] at h8
        clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h5 h4 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch128)] at h8
        clear * - branch33 h19 h18 h12 h10 h9 h8 h7 h6 h4 h2 h1 h0
        omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
