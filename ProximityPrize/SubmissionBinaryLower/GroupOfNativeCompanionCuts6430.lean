import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionNonzeroScalar6407

-- Source unit NativeAlphaCompanionZeroScalar6407.lean
section UnitOfNativeAlphaCompanionZeroScalar6407
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

theorem alpha_companion_exterior_zero (o g a h yy m k Q loss R T th ep pa g1 zz e2 Z Pi zd : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h8 : ((zz = 0) ∨ (zz = 1)))
    (h9 : (zd ≥ 0))
    (h10 : (o = ((2 * e2) + zz)))
    (h11 : (Q = (e2 + (2 * g1))))
    (h12 : (pa = (((max 0 (th - ep - a)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h14 : ((a + (2 * R)) ≥ ((min ep (th - m)) - 0)))
    (h15 : (Q ≥ ((o + g) - a - R - pa)))
    (h16 : (g = g1))
    (h17 : (yy = zz))
    (h18 : (Pi = (max a (max (4 * m) (((2 * m) + a) - h)))))
    (h19 : ((4 * T) ≥ (-(Pi + 1))))
    (h20 : ((Z > 0) → ((Z ≤ (max (-(zd + R)) (-(g1 + T)))) ∧ ((4 * Z) ≤ (max (Pi - (4 * zd)) (-(zz + (4 * T))))))))
    : (((3 * loss) + (18 * Z)) ≤ ((18 * k) + (4 * a) + (6 * e2) + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (Z > 0)
    · obtain ⟨premise1_0,premise1_1⟩ := h20 branch1
      clear h20
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h7
        by_cases branch3 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch3] at h12
          by_cases branch4 : (ep ≤ (th - m))
          · rw [min_eq_left branch4] at h14
            clear * - branch4 branch0
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h14
            by_cases branch5 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch5] at h18
              clear * - branch5 branch3 branch0 h1 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h18
              by_cases branch6 : (a ≤ (4 * m))
              · rw [max_eq_right branch6] at h18
                by_cases branch7 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch7] at premise1_0
                  clear * - premise1_0 premise0 h19 h18 h17 h16 h15 h12 h11 h10 h8 h7 h6 h5 h3 h2 h1 h0
                  have tB : -m≤ T := by
                    clear * - h18 h19
                    omega
                  have qB : m+ep-1≤2*e2+6*g := by
                    clear * - premise0 h15 h12 h11 h16 h3
                    omega
                  by_cases e0 : e2=0
                  · by_cases z0 : zz=0
                    · have am : a=0 := by
                        clear * - h10 h2 h1 h0 h17 e0 z0
                        omega
                      have mE : m=2*(g-R) := by
                        clear * - premise0 h3 h10 e0 z0 am
                        omega
                      have cB : m+ep≤6*g := by
                        clear * - mE h5 qB e0
                        omega
                      omega
                    · by_cases am : a=0
                      · have odd : m%2=1 := by
                          clear * - premise0 h3 h10 h8 e0 z0 am h17 h2 h0 h1
                          omega
                        omega
                      · omega
                  · omega
                · rw [max_eq_left (le_of_not_ge branch7)] at premise1_0
                  clear * - branch3 premise1_0 branch1 h17 h14 h10 h9 h8 h7 h6 h5 h2 h1 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h18
                clear * - branch6 branch3 branch0 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h12
          by_cases branch8 : (ep ≤ (th - m))
          · rw [min_eq_left branch8] at h14
            clear * - branch8 branch0
            omega
          · rw [min_eq_right (le_of_not_ge branch8)] at h14
            by_cases branch9 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch9] at h18
              by_cases branch10 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch10] at h18
                by_cases branch11 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch11] at premise1_0
                  by_cases branch12 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch12] at premise1_1
                    clear * - premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch12)] at premise1_1
                    clear * - branch11 premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch11)] at premise1_0
                  by_cases branch13 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch13] at premise1_1
                    clear * - premise1_1 premise1_0 branch1 premise0 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h9 h7 h6 h5 h3 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch13)] at premise1_1
                    clear * - premise1_1 branch1 premise0 branch0 h18 h17 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch10)] at h18
                clear * - branch10 premise0 branch0 h17 h16 h15 h12 h11 h10 h5 h3 h2
                omega
            · rw [max_eq_left (le_of_not_ge branch9)] at h18
              by_cases branch14 : (a ≤ (4 * m))
              · rw [max_eq_right branch14] at h18
                by_cases branch15 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch15] at premise1_0
                  clear * - branch3 premise1_0 premise0 h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch15)] at premise1_0
                  clear * - branch9 premise1_0 branch1 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                  omega
              · rw [max_eq_left (le_of_not_ge branch14)] at h18
                clear * - branch14 branch9 premise0 branch0 h17 h16 h15 h12 h11 h10 h5 h3 h2
                omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h7
        clear * - branch2 branch0 h5 h4
        omega
    · clear h20
      by_cases branch16 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch16] at h7
        by_cases branch17 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch17] at h12
          clear * - branch17 branch1 branch0 h17 h10 h8 h7 h6 h5 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch17)] at h12
          clear * - branch17 branch1 premise0 branch0 h17 h16 h15 h12 h11 h10 h8 h7 h6 h5 h3 h2 h1
          omega
      · rw [max_eq_left (le_of_not_ge branch16)] at h7
        clear * - branch16 branch0 h5 h4
        omega
  · clear h13
    by_cases branch18 : (Z > 0)
    · obtain ⟨premise18_0,premise18_1⟩ := h20 branch18
      clear h20
      by_cases branch19 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch19] at h7
        by_cases branch20 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch20] at h12
          by_cases branch21 : (ep ≤ (th - m))
          · rw [min_eq_left branch21] at h14
            by_cases branch22 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch22] at h18
              by_cases branch23 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch23] at h18
                by_cases branch24 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch24] at premise18_0
                  clear * - branch20 premise18_0 branch18 h19 h18 h17 h16 h10 h8 h7 h6 h5 h3 h2 h1 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch24)] at premise18_0
                  clear * - branch22 branch20 branch19 premise18_0 branch18 h14 h9 h5 h1
                  omega
              · rw [max_eq_left (le_of_not_ge branch23)] at h18
                clear * - branch23 branch22 branch20 branch19 h5 h4
                omega
            · rw [max_eq_left (le_of_not_ge branch22)] at h18
              by_cases branch25 : (a ≤ (4 * m))
              · rw [max_eq_right branch25] at h18
                by_cases branch26 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch26] at premise18_0
                  by_cases branch27 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch27] at premise18_1
                    clear * - premise18_1 premise18_0 branch18 branch0 h19 h18 h16 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch27)] at premise18_1
                    clear * - premise18_1 premise18_0 branch18 branch0 h19 h18 h16 h10 h9 h8 h7 h6 h5 h3 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch26)] at premise18_0
                  clear * - branch20 branch19 premise18_0 branch18 h17 h14 h10 h9 h8 h7 h6 h5 h2 h1
                  omega
              · rw [max_eq_left (le_of_not_ge branch25)] at h18
                clear * - branch25 branch20 branch19 h5 h4
                omega
          · rw [min_eq_right (le_of_not_ge branch21)] at h14
            clear * - branch21 branch0
            omega
        · rw [max_eq_left (le_of_not_ge branch20)] at h12
          by_cases branch28 : (ep ≤ (th - m))
          · rw [min_eq_left branch28] at h14
            by_cases branch29 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch29] at h18
              by_cases branch30 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch30] at h18
                by_cases branch31 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch31] at premise18_0
                  by_cases branch32 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch32] at premise18_1
                    clear * - premise18_1 branch18 branch0 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch32)] at premise18_1
                    clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch31)] at premise18_0
                  by_cases branch33 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch33] at premise18_1
                    clear * - branch31 premise18_1 branch18 h19 h18 h17 h16 h15 h14 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch33)] at premise18_1
                    clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch30)] at h18
                by_cases branch34 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch34] at premise18_0
                  by_cases branch35 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch35] at premise18_1
                    clear * - branch30 premise18_1 branch18 branch0 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch35)] at premise18_1
                    clear * - premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch34)] at premise18_0
                  by_cases branch36 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch36] at premise18_1
                    clear * - branch30 premise18_1 premise18_0 branch18 branch0 h19 h18 h17 h16 h15 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch36)] at premise18_1
                    clear * - branch30 premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch29)] at h18
              by_cases branch37 : (a ≤ (4 * m))
              · rw [max_eq_right branch37] at h18
                by_cases branch38 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch38] at premise18_0
                  by_cases branch39 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch39] at premise18_1
                    clear * - branch20 premise18_1 branch0 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch39)] at premise18_1
                    clear * - branch20 premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch38)] at premise18_0
                  clear * - branch29 branch19 premise18_0 branch18 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch37)] at h18
                by_cases branch40 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch40] at premise18_0
                  by_cases branch41 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch41] at premise18_1
                    clear * - branch29 branch20 premise18_1 branch0 h19 h18 h17 h10 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch41)] at premise18_1
                    clear * - branch29 premise18_1 branch18 branch0 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch40)] at premise18_0
                  clear * - branch37 branch29 branch19 premise18_0 branch18 h17 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2
                  omega
          · rw [min_eq_right (le_of_not_ge branch28)] at h14
            clear * - branch28 branch0
            omega
      · rw [max_eq_left (le_of_not_ge branch19)] at h7
        by_cases branch42 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch42] at h12
          by_cases branch43 : (ep ≤ (th - m))
          · rw [min_eq_left branch43] at h14
            by_cases branch44 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch44] at h18
              by_cases branch45 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch45] at h18
                by_cases branch46 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch46] at premise18_0
                  clear * - branch42 branch19 premise18_0 h19 h18 h17 h16 h10 h7 h6 h5 h4 h3 h2 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch46)] at premise18_0
                  by_cases branch47 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch47] at premise18_1
                    clear * - premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch47)] at premise18_1
                    clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch45)] at h18
                by_cases branch48 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch48] at premise18_0
                  clear * - branch44 branch42 premise18_0 branch18 h19 h18 h17 h16 h10 h8 h7 h6 h5 h4 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch48)] at premise18_0
                  by_cases branch49 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch49] at premise18_1
                    clear * - branch45 premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch49)] at premise18_1
                    clear * - branch45 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch44)] at h18
              by_cases branch50 : (a ≤ (4 * m))
              · rw [max_eq_right branch50] at h18
                by_cases branch51 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch51] at premise18_0
                  by_cases branch52 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch52] at premise18_1
                    clear * - branch19 premise18_1 premise18_0 branch18 h19 h18 h16 h10 h8 h7 h6 h5 h3 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch52)] at premise18_1
                    clear * - premise18_1 h18 h17 h10 h9 h8 h7 h6 h5 h2 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch51)] at premise18_0
                  clear * - branch50 branch44 premise18_0 branch18 h17 h14 h10 h9 h8 h7 h6 h5 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch50)] at h18
                by_cases branch53 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch53] at premise18_0
                  by_cases branch54 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch54] at premise18_1
                    clear * - branch50 branch44 premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch54)] at premise18_1
                    clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch53)] at premise18_0
                  by_cases branch55 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch55] at premise18_1
                    clear * - branch44 premise18_1 premise18_0 branch18 h19 h18 h17 h14 h10 h9 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch55)] at premise18_1
                    clear * - branch44 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
          · rw [min_eq_right (le_of_not_ge branch43)] at h14
            clear * - branch43 branch0
            omega
        · rw [max_eq_left (le_of_not_ge branch42)] at h12
          by_cases branch56 : (ep ≤ (th - m))
          · rw [min_eq_left branch56] at h14
            by_cases branch57 : ((4 * m) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch57] at h18
              by_cases branch58 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch58] at h18
                by_cases branch59 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch59] at premise18_0
                  by_cases branch60 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch60] at premise18_1
                    clear * - premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch60)] at premise18_1
                    clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch59)] at premise18_0
                  by_cases branch61 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch61] at premise18_1
                    clear * - premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch61)] at premise18_1
                    clear * - premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch58)] at h18
                by_cases branch62 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch62] at premise18_0
                  by_cases branch63 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch63] at premise18_1
                    clear * - branch58 premise18_1 branch18 h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch63)] at premise18_1
                    clear * - branch58 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch62)] at premise18_0
                  by_cases branch64 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch64] at premise18_1
                    clear * - branch62 branch58 branch42 premise18_1 branch18 h19 h18 h17 h16 h14 h10 h9 h7 h6 h5 h4 h3 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch64)] at premise18_1
                    clear * - branch58 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch57)] at h18
              by_cases branch65 : (a ≤ (4 * m))
              · rw [max_eq_right branch65] at h18
                by_cases branch66 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch66] at premise18_0
                  by_cases branch67 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch67] at premise18_1
                    clear * - branch42 premise18_1 branch0 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch67)] at premise18_1
                    clear * - branch42 branch19 premise18_1 premise18_0 branch18 h19 h18 h16 h10 h9 h8 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch66)] at premise18_0
                  clear * - branch65 branch57 premise18_0 branch18 h17 h14 h10 h9 h8 h7 h6 h5 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch65)] at h18
                by_cases branch68 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch68] at premise18_0
                  by_cases branch69 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch69] at premise18_1
                    clear * - branch57 branch42 branch19 premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch69)] at premise18_1
                    clear * - branch57 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch68)] at premise18_0
                  by_cases branch70 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch70] at premise18_1
                    clear * - branch57 premise18_1 premise18_0 branch18 h19 h18 h17 h14 h10 h9 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch70)] at premise18_1
                    clear * - branch57 premise18_1 branch18 h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
          · rw [min_eq_right (le_of_not_ge branch56)] at h14
            clear * - branch56 branch0
            omega
    · clear h20
      by_cases branch71 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch71] at h7
        clear * - branch18 branch0 h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch71)] at h7
        clear * - branch18 h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
        omega

theorem alpha_companion_high_zero (o g a h yy m k Q loss R T th ep pa g1 zz e2 Z Pi zd : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h8 : ((yy = 0) ∨ (yy = 1)))
    (h9 : ((zz = 0) ∨ (zz = 1)))
    (h10 : (zd ≥ 0))
    (h11 : (o = ((2 * e2) + zz)))
    (h12 : (Q = (e2 + (2 * g1))))
    (h13 : (pa = (((max 0 (th - ep - a)) + 1) / 2)))
    (h14 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h15 : ((a + (2 * R)) ≥ ((min ep (th - m)) - 0)))
    (h16 : (Q ≥ ((o + g) - a - R - pa)))
    (h17 : (g = g1))
    (h18 : (Pi = (max a (max ((4 * m) - 1) (((2 * m) + a) - h)))))
    (h19 : ((4 * T) ≥ (-(Pi + 1))))
    (h20 : ((Z > 0) → ((Z ≤ (max (-(zd + R)) (-(g1 + T)))) ∧ ((4 * Z) ≤ (max (Pi - (4 * zd)) (-(zz + (4 * T))))))))
    : (((3 * loss) + (18 * Z)) ≤ ((18 * k) + (4 * a) + (6 * e2) + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h14 branch0
    clear h14
    by_cases branch1 : (Z > 0)
    · obtain ⟨premise1_0,premise1_1⟩ := h20 branch1
      clear h20
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h7
        by_cases branch3 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch3] at h13
          by_cases branch4 : (ep ≤ (th - m))
          · rw [min_eq_left branch4] at h15
            clear * - branch4 branch0
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h15
            by_cases branch5 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch5] at h18
              clear * - branch5 branch3 branch0 h1 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h18
              by_cases branch6 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch6] at h18
                by_cases branch7 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch7] at premise1_0
                  clear * - branch3 premise1_0 premise0 h19 h18 h17 h16 h13 h12 h7 h6 h5 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch7)] at premise1_0
                  clear * - branch3 premise1_0 branch1 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2 h1 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h18
                clear * - branch6 branch3 branch0 h0
                omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h13
          by_cases branch8 : (ep ≤ (th - m))
          · rw [min_eq_left branch8] at h15
            clear * - branch8 branch0
            omega
          · rw [min_eq_right (le_of_not_ge branch8)] at h15
            by_cases branch9 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch9] at h18
              by_cases branch10 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch10] at h18
                by_cases branch11 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch11] at premise1_0
                  by_cases branch12 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch12] at premise1_1
                    clear * - premise1_1 branch1 premise0 branch0 h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch12)] at premise1_1
                    clear * - branch11 premise1_1 branch1 premise0 branch0 h19 h18 h17 h16 h13 h12 h10 h7 h6 h5 h3 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch11)] at premise1_0
                  by_cases branch13 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch13] at premise1_1
                    clear * - premise1_1 branch1 premise0 branch0 h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch13)] at premise1_1
                    clear * - premise1_1 branch1 premise0 branch0 h18 h17 h16 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch10)] at h18
                clear * - branch10 premise0 branch0 h17 h16 h13 h12 h11 h9 h8 h5 h3 h2
                omega
            · rw [max_eq_left (le_of_not_ge branch9)] at h18
              by_cases branch14 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch14] at h18
                by_cases branch15 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch15] at premise1_0
                  clear * - branch3 premise1_0 premise0 h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch15)] at premise1_0
                  clear * - branch9 premise1_0 branch1 h17 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                  omega
              · rw [max_eq_left (le_of_not_ge branch14)] at h18
                clear * - branch14 branch9 premise0 branch0 h17 h16 h13 h12 h11 h9 h8 h5 h3 h2
                omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h7
        clear * - branch2 branch0 h5 h4
        omega
    · clear h20
      by_cases branch16 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch16] at h7
        by_cases branch17 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch17] at h13
          clear * - branch17 branch1 premise0 branch0 h17 h16 h13 h12 h8 h7 h6 h5 h3 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch17)] at h13
          clear * - branch1 premise0 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch16)] at h7
        clear * - branch16 branch0 h5 h4
        omega
  · clear h14
    by_cases branch18 : (Z > 0)
    · obtain ⟨premise18_0,premise18_1⟩ := h20 branch18
      clear h20
      by_cases branch19 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch19] at h7
        by_cases branch20 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch20] at h13
          by_cases branch21 : (ep ≤ (th - m))
          · rw [min_eq_left branch21] at h15
            by_cases branch22 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch22] at h18
              by_cases branch23 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch23] at h18
                by_cases branch24 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch24] at premise18_0
                  clear * - branch22 branch20 branch19 premise18_0 branch18 h19 h18 h17 h8 h5 h3 h2 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch24)] at premise18_0
                  clear * - branch20 branch19 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2 h1
                  omega
              · rw [max_eq_left (le_of_not_ge branch23)] at h18
                by_cases branch25 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch25] at premise18_0
                  clear * - branch22 branch20 branch19 premise18_0 branch18 h19 h18 h17 h8 h5 h4 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch25)] at premise18_0
                  clear * - branch23 branch22 branch20 branch19 premise18_0 branch18 h15 h10 h5
                  omega
            · rw [max_eq_left (le_of_not_ge branch22)] at h18
              by_cases branch26 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch26] at h18
                by_cases branch27 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch27] at premise18_0
                  by_cases branch28 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch28] at premise18_1
                    clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch28)] at premise18_1
                    clear * - premise18_1 premise18_0 branch18 branch0 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch27)] at premise18_0
                  clear * - branch22 branch20 branch19 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch26)] at h18
                by_cases branch29 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch29] at premise18_0
                  by_cases branch30 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch30] at premise18_1
                    clear * - branch26 branch20 branch19 premise18_1 branch18 h19 h18 h9 h5
                    omega
                  · rw [max_eq_left (le_of_not_ge branch30)] at premise18_1
                    clear * - branch26 branch20 branch19 premise18_1 branch18 h18 h10 h5
                    omega
                · rw [max_eq_left (le_of_not_ge branch29)] at premise18_0
                  clear * - branch26 branch20 branch19 premise18_0 branch18 h15 h10 h5
                  omega
          · rw [min_eq_right (le_of_not_ge branch21)] at h15
            clear * - branch21 branch0
            omega
        · rw [max_eq_left (le_of_not_ge branch20)] at h13
          by_cases branch31 : (ep ≤ (th - m))
          · rw [min_eq_left branch31] at h15
            by_cases branch32 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch32] at h18
              by_cases branch33 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch33] at h18
                by_cases branch34 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch34] at premise18_0
                  by_cases branch35 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch35] at premise18_1
                    clear * - premise18_1 branch18 branch0 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch35)] at premise18_1
                    clear * - premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch34)] at premise18_0
                  by_cases branch36 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch36] at premise18_1
                    clear * - branch36 branch34 branch19 premise18_1 premise18_0 h18 h17 h15 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch36)] at premise18_1
                    clear * - premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch33)] at h18
                by_cases branch37 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch37] at premise18_0
                  by_cases branch38 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch38] at premise18_1
                    clear * - branch33 premise18_1 branch18 branch0 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch38)] at premise18_1
                    clear * - branch33 premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch37)] at premise18_0
                  by_cases branch39 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch39] at premise18_1
                    clear * - branch39 branch37 branch33 branch32 branch19 premise18_1 h18 h17 h15 h11 h10 h9 h8 h7 h6 h5 h3 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch39)] at premise18_1
                    clear * - branch33 premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch32)] at h18
              by_cases branch40 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch40] at h18
                by_cases branch41 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch41] at premise18_0
                  by_cases branch42 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch42] at premise18_1
                    clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch42)] at premise18_1
                    clear * - branch20 premise18_1 premise18_0 branch18 branch0 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch41)] at premise18_0
                  clear * - branch40 branch32 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch40)] at h18
                by_cases branch43 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch43] at premise18_0
                  by_cases branch44 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch44] at premise18_1
                    clear * - branch32 premise18_1 branch18 branch0 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch44)] at premise18_1
                    clear * - branch32 premise18_1 branch18 branch0 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch43)] at premise18_0
                  clear * - branch32 premise18_0 branch18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h4 h3 h2
                  omega
          · rw [min_eq_right (le_of_not_ge branch31)] at h15
            clear * - branch31 branch0
            omega
      · rw [max_eq_left (le_of_not_ge branch19)] at h7
        by_cases branch45 : (0 ≤ (th - ep - a))
        · rw [max_eq_right branch45] at h13
          by_cases branch46 : (ep ≤ (th - m))
          · rw [min_eq_left branch46] at h15
            by_cases branch47 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch47] at h18
              by_cases branch48 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch48] at h18
                by_cases branch49 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch49] at premise18_0
                  clear * - branch45 branch19 premise18_0 branch18 h19 h18 h17 h11 h9 h8 h7 h6 h5 h3 h2 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch49)] at premise18_0
                  by_cases branch50 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch50] at premise18_1
                    clear * - premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch50)] at premise18_1
                    clear * - premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch48)] at h18
                by_cases branch51 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch51] at premise18_0
                  clear * - branch47 branch45 premise18_0 branch18 h19 h18 h17 h11 h9 h8 h7 h6 h5 h4 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch51)] at premise18_0
                  by_cases branch52 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch52] at premise18_1
                    clear * - branch48 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch52)] at premise18_1
                    clear * - branch48 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch47)] at h18
              by_cases branch53 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch53] at h18
                by_cases branch54 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch54] at premise18_0
                  by_cases branch55 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch55] at premise18_1
                    clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch55)] at premise18_1
                    clear * - branch19 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch54)] at premise18_0
                  clear * - branch53 branch47 premise18_0 branch18 h15 h11 h10 h9 h8 h7 h6 h5 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch53)] at h18
                by_cases branch56 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch56] at premise18_0
                  by_cases branch57 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch57] at premise18_1
                    clear * - branch45 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h9 h7 h6 h5 h4 h3
                    omega
                  · rw [max_eq_left (le_of_not_ge branch57)] at premise18_1
                    clear * - branch45 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h10 h9 h7 h6 h5 h4 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch56)] at premise18_0
                  by_cases branch58 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch58] at premise18_1
                    clear * - branch47 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch58)] at premise18_1
                    clear * - branch47 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
          · rw [min_eq_right (le_of_not_ge branch46)] at h15
            clear * - branch46 branch0
            omega
        · rw [max_eq_left (le_of_not_ge branch45)] at h13
          by_cases branch59 : (ep ≤ (th - m))
          · rw [min_eq_left branch59] at h15
            by_cases branch60 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch60] at h18
              by_cases branch61 : (a ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch61] at h18
                by_cases branch62 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch62] at premise18_0
                  by_cases branch63 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch63] at premise18_1
                    clear * - premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch63)] at premise18_1
                    clear * - premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch62)] at premise18_0
                  by_cases branch64 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch64] at premise18_1
                    clear * - premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
                  · rw [max_eq_left (le_of_not_ge branch64)] at premise18_1
                    clear * - premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
                    omega
              · rw [max_eq_left (le_of_not_ge branch61)] at h18
                by_cases branch65 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch65] at premise18_0
                  by_cases branch66 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch66] at premise18_1
                    clear * - branch61 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch66)] at premise18_1
                    clear * - branch61 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch65)] at premise18_0
                  by_cases branch67 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch67] at premise18_1
                    clear * - branch61 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch67)] at premise18_1
                    clear * - branch61 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
            · rw [max_eq_left (le_of_not_ge branch60)] at h18
              by_cases branch68 : (a ≤ ((4 * m) - 1))
              · rw [max_eq_right branch68] at h18
                by_cases branch69 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch69] at premise18_0
                  by_cases branch70 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch70] at premise18_1
                    clear * - premise18_1 premise18_0 branch0 h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch70)] at premise18_1
                    clear * - branch45 branch19 premise18_1 premise18_0 branch18 h19 h18 h17 h11 h10 h9 h7 h6 h5 h3
                    omega
                · rw [max_eq_left (le_of_not_ge branch69)] at premise18_0
                  clear * - branch68 branch60 branch45 branch19 premise18_0 h15 h11 h10 h9 h8 h7 h6 h5 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch68)] at h18
                by_cases branch71 : ((-(zd + R)) ≤ (-(g1 + T)))
                · rw [max_eq_right branch71] at premise18_0
                  by_cases branch72 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch72] at premise18_1
                    clear * - branch60 premise18_1 branch18 h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
                    omega
                  · rw [max_eq_left (le_of_not_ge branch72)] at premise18_1
                    clear * - branch60 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch71)] at premise18_0
                  by_cases branch73 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                  · rw [max_eq_right branch73] at premise18_1
                    clear * - branch71 branch60 branch45 premise18_1 h19 h18 h17 h16 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h0
                    omega
                  · rw [max_eq_left (le_of_not_ge branch73)] at premise18_1
                    clear * - branch60 premise18_1 branch18 h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
                    omega
          · rw [min_eq_right (le_of_not_ge branch59)] at h15
            clear * - branch59 branch0
            omega
    · clear h20
      by_cases branch74 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch74] at h7
        clear * - branch18 branch0 h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch74)] at h7
        clear * - branch18 h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
        omega

theorem alpha_companion_low_zero (o g a h yy m k Q loss R T th ep pa g1 zz e2 Z Pi zd : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 2)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h8 : (zd ≥ 0))
    (h9 : (o = ((2 * e2) + zz)))
    (h10 : (Q = (e2 + (2 * g1))))
    (h11 : (pa = (((max 0 (th - ep - a)) + 1) / 2)))
    (h12 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h13 : ((a + (2 * R)) ≥ ((min ep (th - m)) - 1)))
    (h14 : (Q ≥ ((o + g) - a - R - pa)))
    (h15 : (yy = (if (g > 0) then 1 else 0)))
    (h16 : (zz = (if (g1 > 0) then 1 else 0)))
    (h17 : (g = g1))
    (h18 : (Pi = (max (a + 3) (max ((4 * m) + 3) (((2 * m) + a + 2) - h)))))
    (h19 : ((4 * T) ≥ (-(Pi + 1))))
    (h20 : ((Z > 0) → ((Z ≤ (max (-(zd + R)) (-(g1 + T)))) ∧ ((4 * Z) ≤ (max (Pi - (4 * zd)) (-(zz + (4 * T))))))))
    : (((3 * loss) + (18 * Z)) ≤ ((18 * k) + (4 * a) + (6 * e2) + 60)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h12 branch0
    clear h12
    by_cases branch1 : (Z > 0)
    · obtain ⟨premise1_0,premise1_1⟩ := h20 branch1
      clear h20
      by_cases branch2 : (g > 0)
      · rw [if_pos branch2] at h15
        by_cases branch3 : (g1 > 0)
        · rw [if_pos branch3] at h16
          by_cases branch4 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch4] at h7
            by_cases branch5 : (0 ≤ (th - ep - a))
            · rw [max_eq_right branch5] at h11
              by_cases branch6 : (ep ≤ (th - m))
              · rw [min_eq_left branch6] at h13
                clear * - branch6 branch0
                omega
              · rw [min_eq_right (le_of_not_ge branch6)] at h13
                by_cases branch7 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch7] at h18
                  clear * - branch7 branch5 branch2 branch0 h15 h5 h3 h2 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch7)] at h18
                  by_cases branch8 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch8] at h18
                    by_cases branch9 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch9] at premise1_0
                      clear * - branch5 premise1_0 premise0 h19 h18 h17 h14 h11 h10 h7 h6 h5 h3 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch9)] at premise1_0
                      clear * - branch2 premise1_0 branch0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2 h1 h0
                      omega
                  · rw [max_eq_left (le_of_not_ge branch8)] at h18
                    clear * - branch8 branch2 branch0 h15 h5 h3 h2 h1 h0
                    omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h11
              by_cases branch10 : (ep ≤ (th - m))
              · rw [min_eq_left branch10] at h13
                clear * - branch10 branch0
                omega
              · rw [min_eq_right (le_of_not_ge branch10)] at h13
                by_cases branch11 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch11] at h18
                  by_cases branch12 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
                  · rw [max_eq_right branch12] at h18
                    by_cases branch13 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch13] at premise1_0
                      clear * - branch3 branch2 premise1_0 branch0 h19 h18 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch13)] at premise1_0
                      clear * - branch2 premise1_0 branch0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2 h1 h0
                      omega
                  · rw [max_eq_left (le_of_not_ge branch12)] at h18
                    clear * - branch12 branch11 branch2 branch0 h15 h5 h3 h2 h1
                    omega
                · rw [max_eq_left (le_of_not_ge branch11)] at h18
                  by_cases branch14 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch14] at h18
                    by_cases branch15 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch15] at premise1_0
                      clear * - premise1_0 premise0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch15)] at premise1_0
                      clear * - branch2 premise1_0 branch0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2 h1 h0
                      omega
                  · rw [max_eq_left (le_of_not_ge branch14)] at h18
                    clear * - branch14 branch5 branch2 branch0 h15 h5 h3 h2 h1
                    omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h7
            clear * - branch4 branch2 branch0 h15 h5 h3 h2 h1 h0
            omega
        · rw [if_neg branch3] at h16
          clear * - branch3 branch2 h17
          omega
      · rw [if_neg branch2] at h15
        by_cases branch16 : (g1 > 0)
        · rw [if_pos branch16] at h16
          clear * - branch16 branch2 h17
          omega
        · rw [if_neg branch16] at h16
          by_cases branch17 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch17] at h7
            by_cases branch18 : (0 ≤ (th - ep - a))
            · rw [max_eq_right branch18] at h11
              clear * - branch2 premise0 branch0 h17 h16 h14 h11 h10 h9 h3
              omega
            · rw [max_eq_left (le_of_not_ge branch18)] at h11
              by_cases branch19 : (ep ≤ (th - m))
              · rw [min_eq_left branch19] at h13
                clear * - branch19 branch0
                omega
              · rw [min_eq_right (le_of_not_ge branch19)] at h13
                by_cases branch20 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch20] at h18
                  by_cases branch21 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
                  · rw [max_eq_right branch21] at h18
                    by_cases branch22 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch22] at premise1_0
                      by_cases branch23 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch23] at premise1_1
                        clear * - premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch23)] at premise1_1
                        clear * - branch2 premise1_1 premise0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                        omega
                    · rw [max_eq_left (le_of_not_ge branch22)] at premise1_0
                      by_cases branch24 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch24] at premise1_1
                        clear * - premise1_1 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch24)] at premise1_1
                        clear * - premise1_1 premise1_0 premise0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                        omega
                  · rw [max_eq_left (le_of_not_ge branch21)] at h18
                    clear * - branch21 premise0 branch0 h17 h16 h15 h14 h11 h10 h9 h5 h3 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch20)] at h18
                  by_cases branch25 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch25] at h18
                    by_cases branch26 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch26] at premise1_0
                      clear * - branch16 premise1_0 premise0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1
                      omega
                    · rw [max_eq_left (le_of_not_ge branch26)] at premise1_0
                      clear * - branch20 branch2 premise1_0 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
                      omega
                  · rw [max_eq_left (le_of_not_ge branch25)] at h18
                    clear * - branch25 branch20 premise0 branch0 h17 h16 h15 h14 h11 h10 h9 h5 h3 h2
                    omega
          · rw [max_eq_left (le_of_not_ge branch17)] at h7
            clear * - branch17 branch0 h5 h4
            omega
    · clear h20
      by_cases branch27 : (g > 0)
      · rw [if_pos branch27] at h15
        by_cases branch28 : (g1 > 0)
        · rw [if_pos branch28] at h16
          by_cases branch29 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch29] at h7
            clear * - branch27 branch1 branch0 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch29)] at h7
            clear * - branch27 branch1 branch0 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
            omega
        · rw [if_neg branch28] at h16
          clear * - branch28 branch27 h17
          omega
      · rw [if_neg branch27] at h15
        by_cases branch30 : (g1 > 0)
        · rw [if_pos branch30] at h16
          clear * - branch30 branch27 h17
          omega
        · rw [if_neg branch30] at h16
          by_cases branch31 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch31] at h7
            by_cases branch32 : (0 ≤ (th - ep - a))
            · rw [max_eq_right branch32] at h11
              clear * - branch27 premise0 branch0 h17 h16 h14 h11 h10 h9 h3
              omega
            · rw [max_eq_left (le_of_not_ge branch32)] at h11
              clear * - branch27 branch1 premise0 branch0 h17 h16 h15 h14 h11 h10 h9 h7 h6 h5 h3 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch31)] at h7
            clear * - branch1 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
            omega
  · clear h12
    by_cases branch33 : (Z > 0)
    · obtain ⟨premise33_0,premise33_1⟩ := h20 branch33
      clear h20
      by_cases branch34 : (g > 0)
      · rw [if_pos branch34] at h15
        by_cases branch35 : (g1 > 0)
        · rw [if_pos branch35] at h16
          by_cases branch36 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch36] at h7
            by_cases branch37 : (0 ≤ (th - ep - a))
            · rw [max_eq_right branch37] at h11
              by_cases branch38 : (ep ≤ (th - m))
              · rw [min_eq_left branch38] at h13
                by_cases branch39 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch39] at h18
                  clear * - branch39 branch37 branch36 branch34 h15 h5 h3 h2 h1
                  omega
                · rw [max_eq_left (le_of_not_ge branch39)] at h18
                  by_cases branch40 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch40] at h18
                    by_cases branch41 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch41] at premise33_0
                      clear * - branch35 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch41)] at premise33_0
                      clear * - branch36 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h3 h2 h1
                      omega
                  · rw [max_eq_left (le_of_not_ge branch40)] at h18
                    clear * - branch40 branch36 branch34 h15 h3 h2 h1
                    omega
              · rw [min_eq_right (le_of_not_ge branch38)] at h13
                clear * - branch38 branch0
                omega
            · rw [max_eq_left (le_of_not_ge branch37)] at h11
              by_cases branch42 : (ep ≤ (th - m))
              · rw [min_eq_left branch42] at h13
                by_cases branch43 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch43] at h18
                  by_cases branch44 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
                  · rw [max_eq_right branch44] at h18
                    by_cases branch45 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch45] at premise33_0
                      clear * - branch35 branch34 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch45)] at premise33_0
                      clear * - branch36 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h3 h2 h1
                      omega
                  · rw [max_eq_left (le_of_not_ge branch44)] at h18
                    clear * - branch44 branch43 branch37 branch36 branch34 h15 h5 h3 h2
                    omega
                · rw [max_eq_left (le_of_not_ge branch43)] at h18
                  by_cases branch46 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch46] at h18
                    by_cases branch47 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch47] at premise33_0
                      clear * - branch35 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch47)] at premise33_0
                      clear * - branch36 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h3 h2 h1
                      omega
                  · rw [max_eq_left (le_of_not_ge branch46)] at h18
                    clear * - branch46 branch43 branch37 branch36 branch34 h15 h5 h3 h2
                    omega
              · rw [min_eq_right (le_of_not_ge branch42)] at h13
                clear * - branch42 branch0
                omega
          · rw [max_eq_left (le_of_not_ge branch36)] at h7
            by_cases branch48 : (0 ≤ (th - ep - a))
            · rw [max_eq_right branch48] at h11
              by_cases branch49 : (ep ≤ (th - m))
              · rw [min_eq_left branch49] at h13
                by_cases branch50 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch50] at h18
                  by_cases branch51 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
                  · rw [max_eq_right branch51] at h18
                    by_cases branch52 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch52] at premise33_0
                      clear * - branch48 branch36 premise33_0 branch33 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2 h1
                      omega
                    · rw [max_eq_left (le_of_not_ge branch52)] at premise33_0
                      by_cases branch53 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch53] at premise33_1
                        clear * - premise33_1 branch33 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch53)] at premise33_1
                        clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                  · rw [max_eq_left (le_of_not_ge branch51)] at h18
                    by_cases branch54 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch54] at premise33_0
                      clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch54)] at premise33_0
                      by_cases branch55 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch55] at premise33_1
                        clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch55)] at premise33_1
                        clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                · rw [max_eq_left (le_of_not_ge branch50)] at h18
                  by_cases branch56 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch56] at h18
                    by_cases branch57 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch57] at premise33_0
                      clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch57)] at premise33_0
                      clear * - branch56 branch50 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2
                      omega
                  · rw [max_eq_left (le_of_not_ge branch56)] at h18
                    by_cases branch58 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch58] at premise33_0
                      clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch58)] at premise33_0
                      by_cases branch59 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch59] at premise33_1
                        clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch59)] at premise33_1
                        clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
              · rw [min_eq_right (le_of_not_ge branch49)] at h13
                clear * - branch49 branch0
                omega
            · rw [max_eq_left (le_of_not_ge branch48)] at h11
              by_cases branch60 : (ep ≤ (th - m))
              · rw [min_eq_left branch60] at h13
                by_cases branch61 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch61] at h18
                  by_cases branch62 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
                  · rw [max_eq_right branch62] at h18
                    by_cases branch63 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch63] at premise33_0
                      clear * - branch35 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
                      omega
                    · rw [max_eq_left (le_of_not_ge branch63)] at premise33_0
                      by_cases branch64 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch64] at premise33_1
                        clear * - branch48 branch34 premise33_1 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch64)] at premise33_1
                        clear * - branch48 branch34 premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h3 h2 h1
                        omega
                  · rw [max_eq_left (le_of_not_ge branch62)] at h18
                    by_cases branch65 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch65] at premise33_0
                      clear * - branch62 branch48 branch35 branch34 premise33_0 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2
                      omega
                    · rw [max_eq_left (le_of_not_ge branch65)] at premise33_0
                      by_cases branch66 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch66] at premise33_1
                        clear * - branch62 branch48 branch34 premise33_1 h19 h18 h16 h15 h9 h7 h6 h5 h4 h3 h2
                        omega
                      · rw [max_eq_left (le_of_not_ge branch66)] at premise33_1
                        clear * - branch62 branch48 branch34 premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h3 h2
                        omega
                · rw [max_eq_left (le_of_not_ge branch61)] at h18
                  by_cases branch67 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch67] at h18
                    by_cases branch68 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch68] at premise33_0
                      clear * - branch61 branch48 branch36 branch35 premise33_0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2
                      omega
                    · rw [max_eq_left (le_of_not_ge branch68)] at premise33_0
                      clear * - branch67 branch61 branch48 branch34 premise33_0 h16 h15 h13 h9 h8 h7 h6 h5 h3 h2
                      omega
                  · rw [max_eq_left (le_of_not_ge branch67)] at h18
                    by_cases branch69 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch69] at premise33_0
                      clear * - branch67 branch61 branch48 branch35 premise33_0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h3 h2
                      omega
                    · rw [max_eq_left (le_of_not_ge branch69)] at premise33_0
                      by_cases branch70 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch70] at premise33_1
                        clear * - branch61 branch48 branch34 premise33_1 h19 h18 h16 h15 h9 h7 h6 h5 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch70)] at premise33_1
                        clear * - branch67 branch61 branch48 branch34 premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h3 h2
                        omega
              · rw [min_eq_right (le_of_not_ge branch60)] at h13
                clear * - branch60 branch0
                omega
        · rw [if_neg branch35] at h16
          clear * - branch35 branch34 h17
          omega
      · rw [if_neg branch34] at h15
        by_cases branch71 : (g1 > 0)
        · rw [if_pos branch71] at h16
          clear * - branch71 branch34 h17
          omega
        · rw [if_neg branch71] at h16
          by_cases branch72 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch72] at h7
            by_cases branch73 : (0 ≤ (th - ep - a))
            · rw [max_eq_right branch73] at h11
              by_cases branch74 : (ep ≤ (th - m))
              · rw [min_eq_left branch74] at h13
                by_cases branch75 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch75] at h18
                  clear * - branch75 branch73 branch34 h15 h5 h4 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch75)] at h18
                  by_cases branch76 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch76] at h18
                    by_cases branch77 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch77] at premise33_0
                      by_cases branch78 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch78] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
                        omega
                      · rw [max_eq_left (le_of_not_ge branch78)] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h9 h8 h7 h6 h5 h4 h3 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch77)] at premise33_0
                      clear * - branch72 premise33_0 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
                      omega
                  · rw [max_eq_left (le_of_not_ge branch76)] at h18
                    clear * - branch76 branch73 branch72 h5 h4
                    omega
              · rw [min_eq_right (le_of_not_ge branch74)] at h13
                clear * - branch74 branch0
                omega
            · rw [max_eq_left (le_of_not_ge branch73)] at h11
              by_cases branch79 : (ep ≤ (th - m))
              · rw [min_eq_left branch79] at h13
                by_cases branch80 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch80] at h18
                  by_cases branch81 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
                  · rw [max_eq_right branch81] at h18
                    by_cases branch82 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch82] at premise33_0
                      by_cases branch83 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch83] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch83)] at premise33_1
                        clear * - premise33_1 branch0 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch82)] at premise33_0
                      by_cases branch84 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch84] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch84)] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
                        omega
                  · rw [max_eq_left (le_of_not_ge branch81)] at h18
                    by_cases branch85 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch85] at premise33_0
                      by_cases branch86 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch86] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch86)] at premise33_1
                        clear * - branch73 premise33_1 branch0 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                    · rw [max_eq_left (le_of_not_ge branch85)] at premise33_0
                      by_cases branch87 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch87] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch87)] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
                        omega
                · rw [max_eq_left (le_of_not_ge branch80)] at h18
                  by_cases branch88 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch88] at h18
                    by_cases branch89 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch89] at premise33_0
                      by_cases branch90 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch90] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
                        omega
                      · rw [max_eq_left (le_of_not_ge branch90)] at premise33_1
                        clear * - branch90 premise33_1 premise33_0 branch0 h18 h17 h16 h9 h8 h7 h6 h5 h4 h3 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch89)] at premise33_0
                      clear * - branch80 premise33_0 h17 h15 h14 h13 h11 h10 h8 h7 h6 h5 h4 h3 h2 h0
                      omega
                  · rw [max_eq_left (le_of_not_ge branch88)] at h18
                    by_cases branch91 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch91] at premise33_0
                      by_cases branch92 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch92] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch92)] at premise33_1
                        clear * - branch80 branch73 premise33_1 branch0 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2
                        omega
                    · rw [max_eq_left (le_of_not_ge branch91)] at premise33_0
                      clear * - branch80 premise33_0 h17 h15 h14 h13 h11 h10 h8 h7 h6 h5 h4 h3 h2 h0
                      omega
              · rw [min_eq_right (le_of_not_ge branch79)] at h13
                clear * - branch79 branch0
                omega
          · rw [max_eq_left (le_of_not_ge branch72)] at h7
            by_cases branch93 : (0 ≤ (th - ep - a))
            · rw [max_eq_right branch93] at h11
              by_cases branch94 : (ep ≤ (th - m))
              · rw [min_eq_left branch94] at h13
                by_cases branch95 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch95] at h18
                  clear * - branch95 branch93 branch34 h15 h5 h4 h3 h2
                  omega
                · rw [max_eq_left (le_of_not_ge branch95)] at h18
                  by_cases branch96 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch96] at h18
                    by_cases branch97 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch97] at premise33_0
                      by_cases branch98 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch98] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
                        omega
                      · rw [max_eq_left (le_of_not_ge branch98)] at premise33_1
                        clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h2 h1 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch97)] at premise33_0
                      clear * - branch96 branch72 branch34 premise33_0 branch33 h16 h13 h9 h8 h7 h6 h5 h3
                      omega
                  · rw [max_eq_left (le_of_not_ge branch96)] at h18
                    by_cases branch99 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch99] at premise33_0
                      by_cases branch100 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch100] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch100)] at premise33_1
                        clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch99)] at premise33_0
                      by_cases branch101 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch101] at premise33_1
                        clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch101)] at premise33_1
                        clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
              · rw [min_eq_right (le_of_not_ge branch94)] at h13
                clear * - branch94 branch0
                omega
            · rw [max_eq_left (le_of_not_ge branch93)] at h11
              by_cases branch102 : (ep ≤ (th - m))
              · rw [min_eq_left branch102] at h13
                by_cases branch103 : (((4 * m) + 3) ≤ (((2 * m) + a + 2) - h))
                · rw [max_eq_right branch103] at h18
                  by_cases branch104 : ((a + 3) ≤ (((2 * m) + a + 2) - h))
                  · rw [max_eq_right branch104] at h18
                    by_cases branch105 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch105] at premise33_0
                      by_cases branch106 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch106] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch106)] at premise33_1
                        clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch105)] at premise33_0
                      by_cases branch107 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch107] at premise33_1
                        clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch107)] at premise33_1
                        clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
                        omega
                  · rw [max_eq_left (le_of_not_ge branch104)] at h18
                    by_cases branch108 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch108] at premise33_0
                      by_cases branch109 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch109] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch109)] at premise33_1
                        clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch108)] at premise33_0
                      by_cases branch110 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch110] at premise33_1
                        clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch110)] at premise33_1
                        clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                · rw [max_eq_left (le_of_not_ge branch103)] at h18
                  by_cases branch111 : ((a + 3) ≤ ((4 * m) + 3))
                  · rw [max_eq_right branch111] at h18
                    by_cases branch112 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch112] at premise33_0
                      by_cases branch113 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch113] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h9 h7 h6 h5 h4 h3 h0
                        omega
                      · rw [max_eq_left (le_of_not_ge branch113)] at premise33_1
                        clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h2 h1 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch112)] at premise33_0
                      clear * - branch111 branch72 branch34 premise33_0 h16 h13 h9 h8 h7 h6 h5 h3 h0
                      omega
                  · rw [max_eq_left (le_of_not_ge branch111)] at h18
                    by_cases branch114 : ((-(zd + R)) ≤ (-(g1 + T)))
                    · rw [max_eq_right branch114] at premise33_0
                      by_cases branch115 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch115] at premise33_1
                        clear * - premise33_1 premise33_0 branch0 h19 h18 h17 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch115)] at premise33_1
                        clear * - premise33_1 h18 h16 h15 h9 h8 h7 h6 h5 h4 h2 h1 h0
                        omega
                    · rw [max_eq_left (le_of_not_ge branch114)] at premise33_0
                      by_cases branch116 : ((Pi - (4 * zd)) ≤ (-(zz + (4 * T))))
                      · rw [max_eq_right branch116] at premise33_1
                        clear * - premise33_1 premise33_0 h19 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
                      · rw [max_eq_left (le_of_not_ge branch116)] at premise33_1
                        clear * - premise33_1 premise33_0 h18 h16 h15 h13 h9 h8 h7 h6 h5 h4 h2 h1
                        omega
              · rw [min_eq_right (le_of_not_ge branch102)] at h13
                clear * - branch102 branch0
                omega
    · clear h20
      by_cases branch117 : (g > 0)
      · rw [if_pos branch117] at h15
        by_cases branch118 : (g1 > 0)
        · rw [if_pos branch118] at h16
          by_cases branch119 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch119] at h7
            clear * - branch117 branch33 h16 h15 h9 h7 h6 h5 h4 h3 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch119)] at h7
            clear * - branch33 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
            omega
        · rw [if_neg branch118] at h16
          clear * - branch118 branch117 h17
          omega
      · rw [if_neg branch117] at h15
        by_cases branch120 : (g1 > 0)
        · rw [if_pos branch120] at h16
          clear * - branch120 branch117 h17
          omega
        · rw [if_neg branch120] at h16
          by_cases branch121 : (0 ≤ ((2 * m) - th))
          · rw [max_eq_right branch121] at h7
            clear * - branch117 branch33 branch0 h16 h9 h7 h6 h5 h4 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch121)] at h7
            clear * - branch33 h16 h15 h9 h7 h6 h5 h4 h2 h1 h0
            omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaCompanionZeroScalar6407

-- Source unit NativeAlphaCompanionScalar6407.lean
section UnitOfNativeAlphaCompanionScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 1800000

structure AlphaCompanionOrderRows (o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e : ℤ) : Prop where
  site : (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)
  parity37 : 0 < m → a+e-i < m → (a+e-i-m)%2=0
  leading : 0 ≤ a
  middle : -i ≤ h
  factor : a+h=2*o+y
  wronskian : θ=o+2*g
  plane : 0 ≤ m
  plane_upper : m ≤ 2*θ
  determinant : 2*((m+1)/2)-2*i ≤ k
  companion : loss ≤ max 0 (2*m-θ)+2*i
  source : y=0 ∨ y=1
  second_source : z=0 ∨ z=1
  denominator : 0 ≤ zd
  second_factor : o=2*d₂+z
  second_wronskian : Q=d₂+2*g₁
  polar : θ-m<(m+1)/2 → θ-m-i-a=2*R
  polar_lower : min ((m+1)/2) (θ-m)-i ≤ a+2*R
  leading_odd : o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2 ≤ Q
  quartic : piBound=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
  fourth : -(piBound+1) ≤ 4*T
  second_companion : 0 < Z →
    Z ≤ max (-(zd+R)) (-(g₁+T)) ∧ 4*Z ≤ max (piBound-4*zd) (-z-4*T)

namespace AlphaCompanionOrderRows

variable {o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e : ℤ}

theorem nonzero_cross (data : AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
    (P wp : ℤ) (wp0 : 0 ≤ wp) (cross : P=d₂+2*wp)
    (middle_odd : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P) :
    2*loss+2*Z ≤ 4*k+P+d₂+14*i := by
  let ep := (m+1)/2
  let pa := (max 0 (θ-ep-a)+1)/2
  let pb := (max 0 (θ-ep-h-i)+1)/2
  have ZB : 0 < Z → Z ≤ max (-(zd+R)) (-(g₁+T)) ∧ 4*Z ≤ max (piBound-4*zd) (-(z+4*T)) := by
    simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
  rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have b := alpha_companion_exterior_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      data.plane_upper rfl data.determinant data.companion data.source data.second_source
      data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
      wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have b := alpha_companion_high_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      data.plane_upper rfl data.determinant data.companion data.source data.second_source
      data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
      wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have pi : piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)) := by
      simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
    exact alpha_companion_low_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
      data.leading data.middle data.factor data.wronskian data.plane data.plane_upper rfl
      data.determinant data.companion data.source data.second_source data.denominator data.second_factor
      data.second_wronskian rfl rfl data.polar data.leading_odd wp0 cross middle_odd pi data.fourth ZB

theorem zero_cross (data : AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
    (G_eq : g=g₁) (Y_eq : y=z)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ z=(if 0< g₁ then 1 else 0)) :
    3*loss+18*Z ≤ 18*k+4*a+6*d₂+60*i := by
  let ep := (m+1)/2
  let pa := (max 0 (θ-ep-a)+1)/2
  have ZB : 0 < Z → Z ≤ max (-(zd+R)) (-(g₁+T)) ∧ 4*Z ≤ max (piBound-4*zd) (-(z+4*T)) := by
    simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
  rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have b := alpha_companion_exterior_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      rfl data.determinant data.companion data.second_source data.denominator data.second_factor
      data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq Y_eq
      (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have b := alpha_companion_high_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      rfl data.determinant data.companion data.source data.second_source data.denominator data.second_factor
      data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq
      (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have pi : piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)) := by
      simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
    obtain ⟨hy,hz⟩ := at_node rfl
    exact alpha_companion_low_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
      data.leading data.middle data.factor data.wronskian data.plane rfl data.determinant data.companion
      data.denominator data.second_factor data.second_wronskian rfl data.polar data.polar_lower
      data.leading_odd hy hz G_eq pi data.fourth ZB

end AlphaCompanionOrderRows

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaCompanionScalar6407

-- Source unit NativeCompanionCuts6430.lean
section UnitOfNativeCompanionCuts6430
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.AlphaCompanionOrderRows
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem split6430 (p : Rows) (z : 0 < Z) :
    4*(Z-i) ≤ a-i+1-j ∨
    ((Z-i ≤ m) ∧ (Z ≤ -R ∨ Z-i ≤ m-G)) ∨
    4*(Z-i) ≤ 2*m+a-h-2*i+1-j := by
  have hp := p.quartic
  have hz := p.denominator
  have hj := p.second_source
  have hs := p.site
  have ft := p.fourth
  obtain ⟨u,v⟩ := p.second_companion z
  have z4 : 4*Z ≤ π₀+1-j := by omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by omega
  rcases cc with eq|eq|eq
  · left; omega
  · have ht : -m-i ≤ T := by omega
    right; left; omega
  · right; right; omega

private theorem polar6430 (p : Rows) (low : θ-m < (m+1)/2) :
    θ-m-i-a=2*R ∧ j+m+i-a-2*((max 0 (θ-(m+1)/2-a)+1)/2) ≤ 4*G := by
  have hr := p.polar low
  exact ⟨hr, by linarith only [hr,p.wronskian,p.second_factor,p.second_wronskian,p.leading_odd]⟩

theorem nonzero_cross_add6430 (p : Rows) (par : l%2 = j) :
    l+2*Z+j ≤ 3*k+10*i+a-a%2 := by
  have si := p.site
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hj := p.second_source
  have ho := p.second_factor
  have hθ := p.wronskian
  let r := (m+1)/2
  have cap : l-2*i+j ≤ max 0 (2*m-θ+j) := by omega
  have c4 : l-2*i+j ≤ 4*r := by dsimp [r]; omega
  by_cases z : 0 < Z
  · rcases split6430 p z with hA | ⟨wm,br⟩ | hC
    · have strict : 2*(Z-i) ≤ 2*r+a-a%2 := by
        dsimp [r]; by_cases tiny : a≤1 <;> omega
      dsimp [r] at c4 strict; omega
    · by_cases hi : m+j ≤ θ
      · omega
      have ml : 0 < m := by omega
      have pos : 1 ≤ θ := by omega
      obtain ⟨eq,g4⟩ := polar6430 p (by omega)
      rcases br with hR|hG
      · omega
      · let pa := (max 0 (θ-r-a)+1)/2
        have g4' : j+m+i-a-2*pa ≤ 4*G := g4
        have δ : 0 ≤ 2*r-m ∧ 2*r-m ≤ 1 := by dsimp [r]; omega
        have rx : r ≤ θ := by omega
        have aux : j+2*(a%2)+2*pa ≤ 2*(θ-r)+a+i+7*(2*r-m) ∨
            (θ=r ∧ i=0 ∧ 2*r=m ∧ a=1 ∧ j=1 ∧ pa=0) := by
          dsimp [pa]
          by_cases hx : θ-r > a
          · have hp : 2*((max 0 (θ-r-a)+1)/2) ≤ θ-r-a+1 := by omega
            omega
          · have hp : (max 0 (θ-r-a)+1)/2=0 := by omega
            by_cases tiny : a≤1 <;> omega
        have kr : 2*r ≤ k+2*i := sub_le_iff_le_add.mp kd
        rcases aux with aux | ⟨x0,i0,m0,a1,j1,p0⟩
        · omega
        · have gr : r+1 ≤ 2*G := by omega
          omega
    · have strict : 2*(Z-i) ≤ 2*r+a-a%2 := by
        dsimp [r]; by_cases tiny : a≤1 <;> omega
      dsimp [r] at c4 strict; omega
  · omega

theorem zero_cross_add6430 (p : Rows) (b : ℤ) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (rel : l≤2*Z-o)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k) :
    3*l+18*Z+max (4*b) (b+3*(a%2)) ≤ 18*k+4*a+6*d+60*i := by
  have si := p.site
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have ha := p.leading
  have hh := p.middle
  have hy := p.source
  have ht := p.factor
  have ho := p.second_factor
  have hθ := p.wronskian
  by_cases no : b=0 ∧ a%2=0
  · have old := p.zero_cross gg yy at_node
    omega
  let w := Z-i
  let u := k+2*i
  let D := 18*u+4*a+12*d+3*y-24*w
  let s := max (4*b) (b+3*(a%2))
  have kb : m ≤ u := by dsimp [u]; omega
  have k2 : 2*((m+1)/2) ≤ u := sub_le_iff_le_add.mp kd
  have plus : a=0 → m+1 ≤ u := fun ax => boost (by omega) ax
  have su : s ≤ 4 := by dsimp [s]; omega
  have sb : b=0 → s=3 := by dsimp [s]; omega
  have fac : a+h=4*d+3*y := by omega
  suffices good : s ≤ D by
    dsimp [D,u,w,s] at good
    omega
  have lo : -1 ≤ d := by omega
  by_cases z : 0 < Z
  · have split := split6430 p z
    by_cases neg : d=-1
    · have si1 : i=1 ∧ a=0 ∧ h = -1 ∧ y=1 := by omega
      have k1 := plus si1.2.1
      have pl := p.polar_lower
      dsimp [D,w,u] at *
      rcases split with ac|⟨wm,hr|hg⟩|ac <;> omega
    have dp : 0 ≤ d := by omega
    by_cases wp : 1 ≤ w
    · have first (aa : 4*w ≤ a-i+1-y) : s ≤ D := by
        have d0 : 18*u+a+3*h+6*i-6 ≤ D := by dsimp [D]; omega
        by_cases up : 1 ≤ u
        · omega
        have eq : u=0 ∧ m=0 := by omega
        by_cases ii : i=1
        · by_cases hh0 : h = -1
          · by_cases al : a≤6
            · dsimp [D]; omega
            · omega
          · omega
        have i0 : i=0 := by omega
        have b0 : b=0 := by omega
        have save := sb b0
        have odd : a%2=1 := by omega
        by_cases small : a+3*h<9
        · have opt : (a=7 ∧ h=0 ∧ y=1 ∧ w=1) ∨ (a=3 ∧ h=1 ∧ y=0 ∧ w=1) := by omega
          rcases opt with opt|opt
          · dsimp [D]; omega
          · have bound := tiny i0 eq.2 opt.1 opt.2.1 (by dsimp [w] at opt; omega)
            dsimp [u] at eq; omega
        · omega
      rcases split with ac|⟨wm,br⟩|ac
      · apply first; dsimp [w]; omega
      · have wm' : w≤ m := wm
        have mp : 0< m := by omega
        have pos : 1 ≤ θ := by omega
        rcases br with hr|hg
        · have pl := p.polar_lower
          have bound : 2*w ≤ a-i-min ((m+1)/2) (θ-m) := by dsimp [w]; omega
          by_cases high : (m+1)/2 ≤ θ-m
          · have d0 : 18*(u-m)+a+12*d+3*y+3*i+3*((m+1)/2) ≤ D := by dsimp [D]; omega
            by_cases a0 : a=0
            · have := plus a0; omega
            · omega
          · have d0 : 18*(u-m)+6*θ+a+3*h+6*i-6*y ≤ D := by dsimp [D]; omega
            by_cases ii : i=1
            · omega
            · have save := sb (by omega); omega
        · have wg : w ≤ m-g := by dsimp [w]; omega
          by_cases large : 3*m ≤ 2*θ
          · have d0 : 18*(u-m)+4*a+4*d-y+8*g ≤ D := by dsimp [D]; omega
            by_cases a0 : a=0
            · have := plus a0; omega
            by_cases bb : b=1
            · have hhg := (at_node (by omega)).1
              by_cases gp : 0< g <;> omega
            · have save := sb (by omega); omega
          obtain ⟨eq,g4⟩ := polar6430 p (by omega)
          by_cases pa : θ-(m+1)/2 ≤ a
          · have d0 : 18*(u-m)+a+3*h+6*i ≤ D := by dsimp [D]; omega
            by_cases a0 : a=0
            · have := plus a0; omega
            by_cases ii : i=1
            · omega
            · have save := sb (by omega); omega
          · have g6 : m+(m+1)/2+i-2*d-1 ≤ 6*g := by omega
            have d0 : 18*(u-m)+4*a+4*d+3*y+4*i-4 ≤ D := by dsimp [D]; omega
            by_cases a0 : a=0
            · have := plus a0; omega
            by_cases ii : i=1
            · omega
            · have save := sb (by omega); omega
      · by_cases mn : m=0
        · apply first; dsimp [w]; omega
        have d0 : 18*u-12*m+a+9*h+12*i-6 ≤ D := by dsimp [D,w]; omega
        omega
    · dsimp [D]
      by_cases a0 : a=0
      · have := plus a0; omega
      · omega
  · dsimp [D,w]
    by_cases a0 : a=0
    · have := plus a0; omega
    · omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.AlphaCompanionOrderRows
end UnitOfNativeCompanionCuts6430
