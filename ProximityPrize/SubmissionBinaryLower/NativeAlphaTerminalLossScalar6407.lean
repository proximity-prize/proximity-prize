import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
set_option Elab.async false

theorem terminal_high_signed_cost (o g a h m k P loss R th ep pb zz e2 : ℤ)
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
    (h10 : (o = ((2 * e2) + zz)))
    (h11 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h12 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h13 : (P ≥ 0))
    (h14 : (P ≥ (g - 0 - R - pb)))
    : (loss ≤ (k + P + e2 + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h12 branch0
    clear h12
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h8
      by_cases branch2 : (0 ≤ (th - ep - h - 0))
      · rw [max_eq_right branch2] at h11
        clear * - premise0 h14 h11 h10 h9 h8 h7 h6 h5 h3 h2 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h11
        clear * - premise0 h14 h11 h10 h9 h8 h7 h6 h5 h3 h0
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h8
      clear * - branch1 branch0 h6 h5
      omega
  · clear h12
    by_cases branch3 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch3] at h8
      clear * - branch0 h13 h10 h9 h8 h7 h6 h5 h1
      omega
    · rw [max_eq_left (le_of_not_ge branch3)] at h8
      clear * - h13 h10 h9 h8 h7 h6 h4 h1
      omega


theorem terminal_low_signed_cost (o g a h yy m k P loss R th ep g1 zz e2 wp zd yd : ℤ)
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
    (h13 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h14 : (P = (e2 + (2 * wp))))
    (h15 : (P ≥ 0))
    (h16 : (yd ≥ 0))
    (h17 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h18 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((1 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    : (loss ≤ (k + P + e2 + 5)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (m > 0)
    · have premise1 := h18 branch1
      clear h18
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h8
        by_cases branch3 : ((g + zd) ≤ (g1 + yd))
        · rw [min_eq_left branch3] at h17
          clear * - h17 h14 h12 h11 h10 h8 h7 h6 h5 h3
          omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h17
          by_cases branch4 : (((1 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
          · rw [min_eq_left branch4] at premise1
            by_cases branch5 : (0 ≤ ((1 + h) - (2 * m)))
            · rw [min_eq_left branch5] at premise1
              clear * - branch5 premise1 branch1 h15 h12 h10 h9 h8 h7 h6 h5 h2
              omega
            · rw [min_eq_right (le_of_not_ge branch5)] at premise1
              clear * - premise1 h15 h12 h10 h9 h8 h7 h6 h5 h2 h1
              omega
          · rw [min_eq_right (le_of_not_ge branch4)] at premise1
            clear * - branch4 premise0 h17 h16 h14 h12 h10 h9 h8 h7 h6 h5 h2
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h8
        clear * - branch2 branch1 branch0 h6
        omega
    · clear h18
      clear * - branch1 branch0 h6 h5
      omega
  · clear h13
    by_cases branch6 : (m > 0)
    · have premise6 := h18 branch6
      clear h18
      by_cases branch7 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch7] at h8
        clear * - branch6 branch0 h15 h12 h10 h9 h8 h7 h6 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h8
        clear * - branch6 h15 h12 h10 h9 h8 h7 h6 h2 h1 h0
        omega
    · clear h18
      by_cases branch8 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch8] at h8
        clear * - branch6 h15 h12 h10 h9 h8 h7 h6 h5 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch8)] at h8
        clear * - h15 h12 h10 h9 h8 h7 h6 h4 h2 h1 h0
        omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
