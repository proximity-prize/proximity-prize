import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace B6407TerminalOrderArithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem term_exception_small_cut_8 (o g a m k P loss R th ep pb g1 zz e2 wp Pi j w fw x sc cost charge : ℤ)
    (premise0 : ((th - m - 0 - a) = (2 * R)))
    (h31 : (a ≥ 1))
    (h30 : ((g1 % 8) = 0))
    (h29 : (cost = (loss - k)))
    (h28 : (sc = ((k + R) - g1)))
    (h27 : (x = (e2 + wp)))
    (h26 : (j ≥ w))
    (h25 : (fw = (wp + (R - g1))))
    (h24 : (fw = (w - o - g)))
    (h23 : (j = (a + (2 * R))))
    (h21 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h20 : (Pi = ((4 * m) - 1)))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h16 : (P = (e2 + (2 * wp))))
    (h15 : (zz = 1))
    (h12 : (pb = ((0 + 1) / 2)))
    (h11 : (o = ((2 * e2) + zz)))
    (h9 : (loss ≤ (((2 * m) - th) + 0)))
    (h8 : (k ≥ ((2 * ep) - 0)))
    (h7 : (ep = ((m + 1) / 2)))
    (h5 : (th = (o + (2 * g))))
    (h1 : (charge ≥ (g1 - 16)))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have given_0 : (th - m - a - 2*R) ≤ (0:ℤ) := by
    clear * - premise0
    omega
  have given_1 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise0
    omega
  have given_2 : (0 - a) ≤ (-1:ℤ) := by
    clear * - h31
    omega
  have given_3 : (g1 - 8*(g1 / 8)) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have given_4 : (8*(g1 / 8) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have given_5 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have given_7 : (g1 + sc - R - k) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_8 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_10 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have given_11 : (w - j) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_14 : (fw + o + g - w) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_15 : (w - fw - o - g) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_16 : (j - a - 2*R) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_17 : (a + 2*R - j) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_18 : (4*g1 - 4*R - zz - Pi) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_19 : (Pi - 4*m) ≤ (-1:ℤ) := by
    clear * - h20
    omega
  have given_21 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_22 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have given_23 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have given_24 : (zz) ≤ (1:ℤ) := by
    clear * - h15
    omega
  have given_26 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_27 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_28 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have given_29 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have given_30 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have given_31 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_33 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_34 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_35 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_36 : (g1 - charge) ≤ (16:ℤ) := by
    clear * - h1
    omega
  have given_37 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_38 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have given_40 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
    clear * - failed_goal
    omega
  have given_41 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - failed_goal
    omega
  have given_43 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : ((g1 / 8)) < (4:ℤ) := by
    linarith only [given_19, given_8, given_33, given_26, given_43, given_22, given_18, given_2, given_29, given_30, given_36, given_1, given_21, given_24, given_11, given_10, given_5, given_4, given_40, given_31, given_38, given_14, given_34, given_16, given_13]
  have cut_0 : ((g1 / 8)) ≤ (3:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (pb) < (1:ℤ) := by
    linarith only [given_40, given_26]
  have cut_1 : (pb) ≤ (0:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (((0 + 1) / 2)) < (1:ℤ) := by
    linarith only [given_40]
  have cut_2 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (R + P + pb - g) < (1:ℤ) := by
    linarith only [given_8, given_11, given_31, given_19, given_40, given_38, given_10, given_1, given_16, given_5, given_36, given_26, given_24, given_33, given_22, given_14, given_34, given_43, given_2, given_30, given_13, given_18, given_29, given_37]
  have cut_3 : (R + P + pb - g) ≤ (0:ℤ) := by
    clear * - cut_3_strict
    omega
  have cut_4_strict : (j - w) < (1:ℤ) := by
    linarith only [given_8, given_22, given_36, given_40, given_24, given_19, given_14, given_29, given_34, given_31, given_26, given_18, given_38, given_43, given_5, given_33, given_10, given_16, given_30, given_1, given_2, given_13, given_21, given_37]
  have cut_4 : (j - w) ≤ (0:ℤ) := by
    clear * - cut_4_strict
    omega
  have cut_5_strict : (a) < (2:ℤ) := by
    linarith only [given_37, given_26, given_36, given_5, given_33, given_30, given_22, given_29, given_34, cut_2, given_24, given_31, given_38, given_1, given_21, given_19, given_18, given_16, given_14, given_13, given_11, given_10, given_8, given_43]
  have cut_5 : (a) ≤ (1:ℤ) := by
    clear * - cut_5_strict
    omega
  have cut_6_strict : ((g1 / 8)) < (3:ℤ) := by
    linarith only [given_31, given_30, given_10, given_11, given_29, given_16, given_21, given_4, given_18, given_2, cut_2, given_26, given_22, given_13, given_38, given_14, given_19, given_34, given_8, given_5, given_43, given_1, given_36, given_24, given_33]
  have cut_6 : ((g1 / 8)) ≤ (2:ℤ) := by
    clear * - cut_6_strict
    omega
  have cut_7_strict : (sc) < (1:ℤ) := by
    linarith only [given_18, given_21, given_13, given_26, cut_0, given_11, given_7, given_38, given_3, given_10, given_29, given_30, given_34, given_2, given_5, given_37, given_16, given_19, given_14, cut_2, given_22, given_1, given_24]
  have cut_7 : (sc) ≤ (0:ℤ) := by
    clear * - cut_7_strict
    omega
  have cut_8_strict : (0 - (g1 / 8)) < (-1:ℤ) := by
    linarith only [given_26, given_16, given_2, given_24, given_31, cut_2, given_8, given_19, given_11, given_10, given_33, given_13, given_3, given_22, given_5, given_30, given_43, given_21, given_37, given_18, given_38, given_29, given_1, given_14, given_34]
  have cut_8 : (0 - (g1 / 8)) ≤ (-2:ℤ) := by
    clear * - cut_8_strict
    omega
  have cut_9_strict : (th) < (12:ℤ) := by
    linarith only [cut_7, given_33, given_8, given_43, given_28, given_23, given_12, given_31, given_27, cut_5, cut_4, given_24, cut_3, given_3, cut_6, given_41, given_35, given_17, given_15, given_0]
  have cut_9 : (th) ≤ (11:ℤ) := by
    clear * - cut_9_strict
    omega
  have cut_10_strict : (0 - th) < (-11:ℤ) := by
    linarith only [given_29, given_21, given_13, given_4, given_34, given_19, given_18, given_11, cut_1, cut_8, given_1, given_16, given_22, given_24, given_2, given_14]
  have cut_10 : (0 - th) ≤ (-12:ℤ) := by
    clear * - cut_10_strict
    omega
  linarith only [cut_9, cut_10]

private theorem term_exception_small_cut_32 (o g a m k P loss R th ep pb g1 zz e2 wp Pi j w fw x sc cost charge : ℤ)
    (premise0 : ((th - m - 0 - a) = (2 * R)))
    (h31 : (a ≥ 1))
    (h30 : ((g1 % 8) = 0))
    (h29 : (cost = (loss - k)))
    (h28 : (sc = ((k + R) - g1)))
    (h27 : (x = (e2 + wp)))
    (h26 : (j ≥ w))
    (h25 : (fw = (wp + (R - g1))))
    (h24 : (fw = (w - o - g)))
    (h23 : (j = (a + (2 * R))))
    (h21 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h20 : (Pi = ((4 * m) - 1)))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h16 : (P = (e2 + (2 * wp))))
    (h15 : (zz = 1))
    (h12 : (pb = ((0 + 1) / 2)))
    (h11 : (o = ((2 * e2) + zz)))
    (h9 : (loss ≤ (((2 * m) - th) + 0)))
    (h8 : (k ≥ ((2 * ep) - 0)))
    (h7 : (ep = ((m + 1) / 2)))
    (h5 : (th = (o + (2 * g))))
    (h1 : (charge ≥ (g1 - 16)))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have given_0 : (th - m - a - 2*R) ≤ (0:ℤ) := by
    clear * - premise0
    omega
  have given_1 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise0
    omega
  have given_2 : (0 - a) ≤ (-1:ℤ) := by
    clear * - h31
    omega
  have given_3 : (g1 - 8*(g1 / 8)) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have given_4 : (8*(g1 / 8) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have given_5 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have given_7 : (g1 + sc - R - k) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_8 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_10 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have given_11 : (w - j) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_14 : (fw + o + g - w) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_15 : (w - fw - o - g) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_16 : (j - a - 2*R) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_17 : (a + 2*R - j) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_18 : (4*g1 - 4*R - zz - Pi) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_19 : (Pi - 4*m) ≤ (-1:ℤ) := by
    clear * - h20
    omega
  have given_21 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_22 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have given_23 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have given_24 : (zz) ≤ (1:ℤ) := by
    clear * - h15
    omega
  have given_26 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_27 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_28 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have given_29 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have given_30 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have given_31 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_33 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_34 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_35 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_36 : (g1 - charge) ≤ (16:ℤ) := by
    clear * - h1
    omega
  have given_37 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_38 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have given_40 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
    clear * - failed_goal
    omega
  have given_41 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - failed_goal
    omega
  have given_43 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : ((g1 / 8)) < (4:ℤ) := by
    linarith only [given_19, given_26, given_16, given_14, given_2, given_18, given_21, given_38, given_43, given_11, given_33, given_30, given_29, given_34, given_22, given_5, given_10, given_31, given_36, given_8, given_13, given_1, given_24, given_4, given_40]
  have cut_0 : ((g1 / 8)) ≤ (3:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (pb) < (1:ℤ) := by
    linarith only [given_26, given_40]
  have cut_1 : (pb) ≤ (0:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (((0 + 1) / 2)) < (1:ℤ) := by
    linarith only [given_40]
  have cut_2 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (R + P + pb - g) < (1:ℤ) := by
    linarith only [given_37, given_38, given_13, given_24, given_19, given_36, given_29, given_43, given_18, given_11, given_5, given_16, given_1, given_30, given_40, given_22, given_14, given_2, given_34, given_33, given_8, given_31, given_26, given_10]
  have cut_3 : (R + P + pb - g) ≤ (0:ℤ) := by
    clear * - cut_3_strict
    omega
  have cut_4_strict : (j - w) < (1:ℤ) := by
    linarith only [given_10, given_43, given_18, given_24, given_19, given_5, given_37, given_13, given_40, given_26, given_29, given_1, given_38, given_16, given_22, given_31, given_2, given_34, given_33, given_30, given_14, given_8, given_36, given_21]
  have cut_4 : (j - w) ≤ (0:ℤ) := by
    clear * - cut_4_strict
    omega
  have cut_5_strict : (a) < (2:ℤ) := by
    linarith only [given_31, cut_2, given_19, given_21, given_34, given_43, given_29, given_18, given_30, given_22, given_10, given_16, given_33, given_1, given_11, given_36, given_37, given_24, given_5, given_38, given_8, given_26, given_13, given_14]
  have cut_5 : (a) ≤ (1:ℤ) := by
    clear * - cut_5_strict
    omega
  have cut_6_strict : ((g1 / 8)) < (3:ℤ) := by
    linarith only [given_38, given_10, given_19, cut_2, given_16, given_5, given_34, given_13, given_26, given_1, given_2, given_24, given_18, given_22, given_11, given_36, given_33, given_30, given_4, given_14, given_29, given_43, given_8, given_31, given_21]
  have cut_6 : ((g1 / 8)) ≤ (2:ℤ) := by
    clear * - cut_6_strict
    omega
  have cut_7_strict : (sc) < (1:ℤ) := by
    linarith only [given_22, given_37, given_24, given_13, given_26, given_5, given_34, given_18, given_30, given_10, given_7, given_21, given_14, given_3, cut_2, given_16, given_11, given_19, cut_0, given_38, given_29, given_2, given_1]
  have cut_7 : (sc) ≤ (0:ℤ) := by
    clear * - cut_7_strict
    omega
  have cut_8_strict : (0 - (g1 / 8)) < (-1:ℤ) := by
    linarith only [given_2, given_38, given_3, given_11, given_8, given_29, cut_2, given_26, given_30, given_43, given_34, given_21, given_19, given_33, given_22, given_18, given_5, given_13, given_31, given_16, given_10, given_1, given_14, given_24, given_37]
  have cut_8 : (0 - (g1 / 8)) ≤ (-2:ℤ) := by
    clear * - cut_8_strict
    omega
  have cut_9_strict : (th) < (12:ℤ) := by
    linarith only [given_23, given_28, given_15, given_12, given_41, given_43, given_35, given_33, cut_7, given_31, given_8, given_24, cut_5, given_3, given_0, given_17, cut_6, given_27, cut_4, cut_3]
  have cut_9 : (th) ≤ (11:ℤ) := by
    clear * - cut_9_strict
    omega
  have cut_10_strict : (0 - th) < (-11:ℤ) := by
    linarith only [given_16, cut_8, given_19, given_1, given_24, given_21, given_11, given_13, cut_1, given_18, given_2, given_4, given_14, given_22, given_34, given_29]
  have cut_10 : (0 - th) ≤ (-12:ℤ) := by
    clear * - cut_10_strict
    omega
  linarith only [cut_10, cut_9]

theorem term_exception_small (o g a h yy m k P loss R th ep pb g1 zz e2 wp Pi zd yd kap j w fw x sc cost charge : ℤ)
    (h0 : (charge ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h2 : (g ≥ 0))
    (h3 : (h ≥ 0))
    (h4 : ((a + h) = ((2 * o) + yy)))
    (h5 : (th = (o + (2 * g))))
    (h6 : (m ≥ 0))
    (h7 : (ep = ((m + 1) / 2)))
    (h8 : (k ≥ ((2 * ep) - 0)))
    (h9 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h10 : (zd ≥ 0))
    (h11 : (o = ((2 * e2) + zz)))
    (h12 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h13 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h14 : (yy = (if (g > 0) then 1 else 0)))
    (h15 : (zz = (if (g1 > 0) then 1 else 0)))
    (h16 : (P = (e2 + (2 * wp))))
    (h17 : (P ≥ (g - 0 - R - pb)))
    (h18 : (yd ≥ 0))
    (h19 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h20 : (Pi = (max a (max ((4 * m) - 1) (((2 * m) + a) - h)))))
    (h21 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h22 : (k = (2 * kap)))
    (h23 : (j = (a + (2 * R))))
    (h24 : (fw = (w - o - g)))
    (h25 : (fw = (wp + (R - g1))))
    (h26 : (j ≥ (min kap w)))
    (h27 : (x = (e2 + wp)))
    (h28 : (sc = ((k + R) - g1)))
    (h29 : (cost = (loss - k)))
    (h30 : ((g1 % 8) = 0))
    (h31 : (a ≥ 1))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h13 branch0
    clear h13
    by_cases branch1 : (g > 0)
    · rw [if_pos branch1] at h14
      by_cases branch2 : (g1 > 0)
      · rw [if_pos branch2] at h15
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h9
          by_cases branch4 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch4] at h12
            by_cases branch5 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch5] at h19
              by_cases branch6 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch6] at h20
                by_cases branch7 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch7] at h20
                  clear * - branch4 branch1 premise0 h31 h29 h28 h27 h21 h20 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch7)] at h20
                  clear * - branch2 branch1 premise0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h20
                by_cases branch8 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch8] at h20
                  by_cases branch9 : (kap ≤ w)
                  · rw [min_eq_left branch9] at h26
                    clear * - branch1 premise0 h31 h29 h28 h27 h26 h23 h22 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch9)] at h26
                    clear * - premise0 h31 h30 h29 h28 h27 h26 h25 h24 h23 h21 h20 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h1 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch8)] at h20
                  clear * - branch2 branch1 premise0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch5)] at h19
              clear * - branch4 branch1 premise0 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h12
            by_cases branch10 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch10] at h19
              by_cases branch11 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch11] at h20
                clear * - branch11 branch4 branch1 h14 h7 h6 h5 h4
                omega
              · rw [max_eq_left (le_of_not_ge branch11)] at h20
                by_cases branch12 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch12] at h20
                  by_cases branch13 : (kap ≤ w)
                  · rw [min_eq_left branch13] at h26
                    clear * - branch1 premise0 h31 h29 h28 h27 h26 h23 h22 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch13)] at h26
                    clear * - premise0 h31 h30 h29 h28 h27 h26 h25 h24 h23 h21 h20 h17 h16 h15 h12 h11 h9 h8 h7 h5 h1 h0
                    exact term_exception_small_cut_8 o g a m k P loss R th ep pb g1 zz e2 wp Pi j w fw x sc cost charge premise0 h31 h30 h29 h28 h27 h26 h25 h24 h23 h21 h20 h17 h16 h15 h12 h11 h9 h8 h7 h5 h1 h0
                · rw [max_eq_left (le_of_not_ge branch12)] at h20
                  clear * - branch2 branch1 premise0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch10)] at h19
              by_cases branch14 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch14] at h20
                clear * - branch14 branch1 premise0 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch14)] at h20
                by_cases branch15 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch15] at h20
                  by_cases branch16 : (kap ≤ w)
                  · rw [min_eq_left branch16] at h26
                    clear * - branch2 branch1 premise0 h31 h29 h28 h27 h26 h23 h22 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch16)] at h26
                    clear * - branch2 branch1 premise0 h31 h29 h28 h27 h26 h25 h24 h23 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch15)] at h20
                  clear * - branch2 branch1 premise0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h9
          clear * - branch3 branch1 branch0 h31 h14 h7 h5 h4 h3
          omega
      · rw [if_neg branch2] at h15
        by_cases branch17 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch17] at h9
          by_cases branch18 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch18] at h12
            clear * - branch18 branch2 branch1 premise0 h31 h29 h28 h27 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch18)] at h12
            by_cases branch19 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch19] at h19
              by_cases branch20 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch20] at h20
                clear * - branch20 branch2 branch1 premise0 h31 h29 h28 h27 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch20)] at h20
                by_cases branch21 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch21] at h20
                  by_cases branch22 : (kap ≤ w)
                  · rw [min_eq_left branch22] at h26
                    clear * - branch2 branch1 premise0 h31 h29 h28 h27 h26 h23 h22 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch22)] at h26
                    clear * - branch2 branch1 premise0 h31 h29 h28 h27 h26 h25 h24 h23 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch21)] at h20
                  clear * - branch1 premise0 h31 h29 h28 h27 h21 h20 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch19)] at h19
              by_cases branch23 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch23] at h20
                clear * - branch23 branch2 branch1 premise0 h31 h29 h28 h27 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch23)] at h20
                by_cases branch24 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch24] at h20
                  by_cases branch25 : (kap ≤ w)
                  · rw [min_eq_left branch25] at h26
                    clear * - branch1 premise0 h31 h29 h28 h27 h26 h23 h22 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch25)] at h26
                    clear * - branch2 branch1 premise0 h31 h29 h28 h27 h26 h25 h24 h23 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch24)] at h20
                  clear * - branch2 branch1 premise0 h31 h29 h28 h27 h21 h20 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
        · rw [max_eq_left (le_of_not_ge branch17)] at h9
          clear * - branch17 branch1 branch0 h31 h14 h7 h5 h4 h3
          omega
    · rw [if_neg branch1] at h14
      by_cases branch26 : (g1 > 0)
      · rw [if_pos branch26] at h15
        by_cases branch27 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch27] at h9
          by_cases branch28 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch28] at h12
            by_cases branch29 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch29] at h19
              by_cases branch30 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch30] at h20
                by_cases branch31 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch31] at h20
                  clear * - branch26 branch1 premise0 h21 h20 h15 h14 h5 h4
                  omega
                · rw [max_eq_left (le_of_not_ge branch31)] at h20
                  clear * - branch28 branch26 branch1 premise0 branch0 h31 h21 h20 h15 h14 h7 h5 h4
                  omega
              · rw [max_eq_left (le_of_not_ge branch30)] at h20
                by_cases branch32 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch32] at h20
                  clear * - branch28 branch26 branch1 premise0 h29 h28 h27 h21 h20 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch32)] at h20
                  clear * - branch28 branch26 branch1 premise0 branch0 h31 h21 h20 h15 h14 h7 h5 h4
                  omega
            · rw [min_eq_right (le_of_not_ge branch29)] at h19
              clear * - branch28 branch26 premise0 h31 h29 h28 h27 h19 h18 h15 h14 h11 h9 h8 h7 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch28)] at h12
            by_cases branch33 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch33] at h19
              by_cases branch34 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch34] at h20
                clear * - branch34 branch28 branch0 h31 h14 h7 h5 h4 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch34)] at h20
                by_cases branch35 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch35] at h20
                  by_cases branch36 : (kap ≤ w)
                  · rw [min_eq_left branch36] at h26
                    clear * - premise0 branch0 h26 h23 h22 h8
                    omega
                  · rw [min_eq_right (le_of_not_ge branch36)] at h26
                    clear * - premise0 h31 h30 h29 h28 h27 h26 h25 h24 h23 h21 h20 h17 h16 h15 h12 h11 h9 h8 h7 h5 h1 h0
                    exact term_exception_small_cut_32 o g a m k P loss R th ep pb g1 zz e2 wp Pi j w fw x sc cost charge premise0 h31 h30 h29 h28 h27 h26 h25 h24 h23 h21 h20 h17 h16 h15 h12 h11 h9 h8 h7 h5 h1 h0
                · rw [max_eq_left (le_of_not_ge branch35)] at h20
                  clear * - branch35 branch26 premise0 branch0 h31 h21 h20 h15 h7
                  omega
            · rw [min_eq_right (le_of_not_ge branch33)] at h19
              by_cases branch37 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch37] at h20
                clear * - branch37 branch26 premise0 h31 h29 h28 h27 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch37)] at h20
                by_cases branch38 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch38] at h20
                  by_cases branch39 : (kap ≤ w)
                  · rw [min_eq_left branch39] at h26
                    clear * - branch26 premise0 h31 h29 h28 h27 h26 h23 h22 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch39)] at h26
                    clear * - branch26 premise0 h31 h29 h28 h27 h26 h25 h24 h23 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch38)] at h20
                  clear * - branch26 premise0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
        · rw [max_eq_left (le_of_not_ge branch27)] at h9
          clear * - branch27 branch0 h31 h14 h7 h5 h4 h3 h2
          omega
      · rw [if_neg branch26] at h15
        by_cases branch40 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch40] at h9
          by_cases branch41 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch41] at h12
            clear * - branch41 branch26 premise0 h31 h29 h28 h27 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch41)] at h12
            by_cases branch42 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch42] at h19
              by_cases branch43 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch43] at h20
                clear * - branch43 branch26 premise0 h31 h29 h28 h27 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch43)] at h20
                by_cases branch44 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch44] at h20
                  by_cases branch45 : (kap ≤ w)
                  · rw [min_eq_left branch45] at h26
                    clear * - branch26 premise0 h31 h29 h28 h27 h26 h23 h22 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h2 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch45)] at h26
                    clear * - branch26 premise0 h31 h29 h28 h27 h26 h25 h24 h23 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch44)] at h20
                  clear * - branch26 premise0 h31 h29 h28 h27 h21 h20 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch42)] at h19
              by_cases branch46 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch46] at h20
                clear * - branch46 branch26 premise0 h31 h29 h28 h27 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch46)] at h20
                by_cases branch47 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch47] at h20
                  by_cases branch48 : (kap ≤ w)
                  · rw [min_eq_left branch48] at h26
                    clear * - premise0 h31 h29 h28 h27 h26 h23 h22 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
                    omega
                  · rw [min_eq_right (le_of_not_ge branch48)] at h26
                    clear * - branch26 premise0 h31 h29 h28 h27 h26 h25 h24 h23 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
                    omega
                · rw [max_eq_left (le_of_not_ge branch47)] at h20
                  clear * - branch26 premise0 h31 h29 h28 h27 h21 h20 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
        · rw [max_eq_left (le_of_not_ge branch40)] at h9
          clear * - branch40 branch0 h31 h14 h7 h5 h4 h3 h2
          omega
  · clear h13
    by_cases branch49 : (g > 0)
    · rw [if_pos branch49] at h14
      by_cases branch50 : (g1 > 0)
      · rw [if_pos branch50] at h15
        by_cases branch51 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch51] at h9
          by_cases branch52 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch52] at h12
            by_cases branch53 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch53] at h19
              by_cases branch54 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch54] at h20
                by_cases branch55 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch55] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch55)] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch54)] at h20
                by_cases branch56 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch56] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch56)] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch53)] at h19
              by_cases branch57 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch57] at h20
                by_cases branch58 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch58] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch58)] at h20
                  clear * - branch50 branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch57)] at h20
                by_cases branch59 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch59] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch59)] at h20
                  clear * - branch50 branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
          · rw [max_eq_left (le_of_not_ge branch52)] at h12
            by_cases branch60 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch60] at h19
              by_cases branch61 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch61] at h20
                clear * - branch61 branch52 branch49 h14 h7 h6 h5 h4
                omega
              · rw [max_eq_left (le_of_not_ge branch61)] at h20
                by_cases branch62 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch62] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch62)] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch60)] at h19
              by_cases branch63 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch63] at h20
                clear * - branch63 branch52 branch49 h14 h7 h6 h5 h4
                omega
              · rw [max_eq_left (le_of_not_ge branch63)] at h20
                by_cases branch64 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch64] at h20
                  clear * - branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch64)] at h20
                  clear * - branch50 branch49 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h0
                  omega
        · rw [max_eq_left (le_of_not_ge branch51)] at h9
          by_cases branch65 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch65] at h12
            by_cases branch66 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch66] at h19
              by_cases branch67 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch67] at h20
                by_cases branch68 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch68] at h20
                  clear * - branch49 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch68)] at h20
                  clear * - branch49 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch67)] at h20
                by_cases branch69 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch69] at h20
                  clear * - branch49 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch69)] at h20
                  clear * - branch49 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h3 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch66)] at h19
              by_cases branch70 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch70] at h20
                by_cases branch71 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch71] at h20
                  clear * - branch50 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch71)] at h20
                  clear * - branch50 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch70)] at h20
                by_cases branch72 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch72] at h20
                  clear * - branch50 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch72)] at h20
                  clear * - branch50 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
          · rw [max_eq_left (le_of_not_ge branch65)] at h12
            by_cases branch73 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch73] at h19
              by_cases branch74 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch74] at h20
                clear * - branch74 branch65 branch49 h14 h7 h6 h5 h4
                omega
              · rw [max_eq_left (le_of_not_ge branch74)] at h20
                by_cases branch75 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch75] at h20
                  clear * - branch49 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch75)] at h20
                  clear * - branch49 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h3 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch73)] at h19
              by_cases branch76 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch76] at h20
                clear * - branch76 branch65 branch49 h14 h7 h6 h5 h4
                omega
              · rw [max_eq_left (le_of_not_ge branch76)] at h20
                by_cases branch77 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch77] at h20
                  clear * - branch50 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch77)] at h20
                  clear * - branch50 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
      · rw [if_neg branch50] at h15
        by_cases branch78 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch78] at h9
          by_cases branch79 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch79] at h12
            by_cases branch80 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch80] at h19
              clear * - branch50 branch49 branch0 h31 h29 h28 h27 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h5 h4 h3 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch80)] at h19
              clear * - branch50 branch49 branch0 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch79)] at h12
            by_cases branch81 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch81] at h19
              clear * - branch50 branch49 branch0 h31 h29 h28 h27 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h5 h4 h3 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch81)] at h19
              clear * - branch50 branch49 branch0 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch78)] at h9
          by_cases branch82 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch82] at h12
            by_cases branch83 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch83] at h19
              clear * - branch50 branch49 h31 h29 h28 h27 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch83)] at h19
              clear * - branch50 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h6 h5 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch82)] at h12
            by_cases branch84 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch84] at h19
              clear * - branch50 branch49 h31 h29 h28 h27 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h4 h3 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch84)] at h19
              clear * - branch50 branch49 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h6 h4 h3 h0
              omega
    · rw [if_neg branch49] at h14
      by_cases branch85 : (g1 > 0)
      · rw [if_pos branch85] at h15
        by_cases branch86 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch86] at h9
          by_cases branch87 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch87] at h12
            by_cases branch88 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch88] at h19
              by_cases branch89 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch89] at h20
                by_cases branch90 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch90] at h20
                  clear * - branch86 branch0 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch90)] at h20
                  clear * - branch90 branch87 branch86 h31 h14 h7 h5 h4 h2
                  omega
              · rw [max_eq_left (le_of_not_ge branch89)] at h20
                by_cases branch91 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch91] at h20
                  clear * - branch89 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h2 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch91)] at h20
                  clear * - branch91 branch89 branch87 branch86 branch49 h14 h7 h5 h4
                  omega
            · rw [min_eq_right (le_of_not_ge branch88)] at h19
              by_cases branch92 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch92] at h20
                by_cases branch93 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch93] at h20
                  clear * - branch85 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch93)] at h20
                  clear * - branch85 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch92)] at h20
                by_cases branch94 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch94] at h20
                  clear * - branch85 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch94)] at h20
                  clear * - branch85 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
          · rw [max_eq_left (le_of_not_ge branch87)] at h12
            by_cases branch95 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch95] at h19
              by_cases branch96 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch96] at h20
                clear * - branch96 branch87 branch86 branch0 h14 h5 h4 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch96)] at h20
                by_cases branch97 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch97] at h20
                  clear * - branch87 branch0 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h2 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch97)] at h20
                  clear * - branch97 branch87 branch86 branch0 h31 h14 h5 h4 h2
                  omega
            · rw [min_eq_right (le_of_not_ge branch95)] at h19
              by_cases branch98 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch98] at h20
                clear * - branch98 branch87 branch86 branch0 h14 h5 h4 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch98)] at h20
                by_cases branch99 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch99] at h20
                  clear * - branch85 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch99)] at h20
                  clear * - branch85 branch0 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h5 h4 h3 h2 h0
                  omega
        · rw [max_eq_left (le_of_not_ge branch86)] at h9
          by_cases branch100 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch100] at h12
            by_cases branch101 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch101] at h19
              by_cases branch102 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch102] at h20
                by_cases branch103 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch103] at h20
                  clear * - branch86 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch103)] at h20
                  clear * - branch103 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h2 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch102)] at h20
                by_cases branch104 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch104] at h20
                  clear * - branch102 branch100 branch86 branch49 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch104)] at h20
                  clear * - branch104 branch102 branch100 branch49 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h5 h4 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch101)] at h19
              by_cases branch105 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch105] at h20
                by_cases branch106 : (a ≤ (((2 * m) + a) - h))
                · rw [max_eq_right branch106] at h20
                  clear * - branch85 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch106)] at h20
                  clear * - branch85 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch105)] at h20
                by_cases branch107 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch107] at h20
                  clear * - branch85 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch107)] at h20
                  clear * - branch85 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
          · rw [max_eq_left (le_of_not_ge branch100)] at h12
            by_cases branch108 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch108] at h19
              by_cases branch109 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch109] at h20
                clear * - branch109 branch100 h14 h7 h6 h5 h4 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch109)] at h20
                by_cases branch110 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch110] at h20
                  clear * - branch110 branch86 h31 h29 h28 h27 h21 h20 h19 h15 h11 h10 h9 h8 h7 h5 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch110)] at h20
                  clear * - branch109 h31 h29 h28 h27 h21 h20 h19 h15 h14 h11 h10 h9 h8 h7 h6 h4 h2 h0
                  omega
            · rw [min_eq_right (le_of_not_ge branch108)] at h19
              by_cases branch111 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
              · rw [max_eq_right branch111] at h20
                clear * - branch111 branch100 h14 h7 h6 h5 h4 h2
                omega
              · rw [max_eq_left (le_of_not_ge branch111)] at h20
                by_cases branch112 : (a ≤ ((4 * m) - 1))
                · rw [max_eq_right branch112] at h20
                  clear * - branch85 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
                · rw [max_eq_left (le_of_not_ge branch112)] at h20
                  clear * - branch85 h31 h29 h28 h27 h21 h20 h19 h18 h15 h14 h11 h9 h8 h7 h6 h4 h3 h0
                  omega
      · rw [if_neg branch85] at h15
        by_cases branch113 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch113] at h9
          by_cases branch114 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch114] at h12
            by_cases branch115 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch115] at h19
              clear * - branch85 branch0 h31 h29 h28 h27 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h5 h4 h3 h2 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch115)] at h19
              clear * - branch85 branch0 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch114)] at h12
            by_cases branch116 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch116] at h19
              clear * - branch85 branch0 h31 h29 h28 h27 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h5 h4 h3 h2 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch116)] at h19
              clear * - branch85 branch0 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h5 h4 h3 h2 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch113)] at h9
          by_cases branch117 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch117] at h12
            by_cases branch118 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch118] at h19
              clear * - branch113 branch85 h29 h28 h27 h19 h17 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch118)] at h19
              clear * - branch113 branch85 branch49 h29 h28 h27 h19 h18 h17 h16 h15 h12 h11 h9 h8 h7 h6 h5 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch117)] at h12
            by_cases branch119 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch119] at h19
              clear * - branch85 h31 h29 h28 h27 h19 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h4 h3 h2 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch119)] at h19
              clear * - branch85 h31 h29 h28 h27 h19 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h6 h4 h3 h2 h0
              omega

theorem term_exception_fourth_den (o g a h m k P R th ep pb g1 zz e2 wp Pi zd kap x v sc en bn : ℤ)
    (h0 : (h ≥ 0))
    (h1 : (th = (o + (2 * g))))
    (h2 : (m ≥ 0))
    (h3 : (m ≤ (2 * th)))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 0)))
    (h6 : (zd ≥ 0))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h9 : (zz = (if (g1 > 0) then 1 else 0)))
    (h10 : (P = (e2 + (2 * wp))))
    (h11 : (P ≥ (g - 0 - R - pb)))
    (h12 : (Pi = (max a (max ((4 * m) - 1) (((2 * m) + a) - h)))))
    (h13 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h14 : (k = (2 * kap)))
    (h15 : (x = (e2 + wp)))
    (h16 : (v = (kap - (2 * x))))
    (h17 : (sc = ((k + R) - g1)))
    (h18 : (en = (max 0 (g1 - (3 * x)))))
    (h19 : (bn = (max 0 (-v))))
    (h20 : (a ≥ 1))
    (h21 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + zd + a + (2 * (g1 - (3 * x))) + (2 * sc) + (-v)))) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h9
    by_cases branch1 : (0 ≤ (th - ep - h - 0))
    · rw [max_eq_right branch1] at h8
      by_cases branch2 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
      · rw [max_eq_right branch2] at h12
        by_cases branch3 : (a ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch3] at h12
          by_cases branch4 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch4] at h18
            by_cases branch5 : (0 ≤ (-v))
            · rw [max_eq_right branch5] at h19
              clear * - branch5 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4 h2 h0
              omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h19
              clear * - branch5 branch0 h20 h19 h18 h17 h16 h14 h13 h12 h9 h6 h5 h4 h2 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h12
          by_cases branch6 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch6] at h18
            by_cases branch7 : (0 ≤ (-v))
            · rw [max_eq_right branch7] at h19
              clear * - branch7 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch7)] at h19
              clear * - branch7 branch0 h20 h19 h18 h17 h16 h14 h13 h12 h9 h6 h5 h4 h2
              omega
          · rw [max_eq_left (le_of_not_ge branch6)] at h18
            clear * - h21 h18
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h12
        by_cases branch8 : (a ≤ ((4 * m) - 1))
        · rw [max_eq_right branch8] at h12
          by_cases branch9 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch9] at h18
            by_cases branch10 : (0 ≤ (-v))
            · rw [max_eq_right branch10] at h19
              clear * - branch10 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch10)] at h19
              clear * - h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h1 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch9)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch8)] at h12
          by_cases branch11 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch11] at h18
            by_cases branch12 : (0 ≤ (-v))
            · rw [max_eq_right branch12] at h19
              clear * - branch12 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch12)] at h19
              clear * - branch12 branch0 h20 h19 h18 h17 h16 h14 h13 h12 h9 h6 h5 h4 h2
              omega
          · rw [max_eq_left (le_of_not_ge branch11)] at h18
            clear * - h21 h18
            omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h8
      by_cases branch13 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
      · rw [max_eq_right branch13] at h12
        by_cases branch14 : (a ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch14] at h12
          by_cases branch15 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch15] at h18
            by_cases branch16 : (0 ≤ (-v))
            · rw [max_eq_right branch16] at h19
              clear * - branch16 branch14 branch1 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4 h3
              omega
            · rw [max_eq_left (le_of_not_ge branch16)] at h19
              clear * - branch14 branch1 branch0 h21 h20 h19 h18 h17 h16 h14 h13 h12 h9 h6 h5 h4 h3
              omega
          · rw [max_eq_left (le_of_not_ge branch15)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch14)] at h12
          by_cases branch17 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch17] at h18
            by_cases branch18 : (0 ≤ (-v))
            · rw [max_eq_right branch18] at h19
              clear * - branch18 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch18)] at h19
              clear * - branch18 branch0 h20 h19 h18 h17 h16 h14 h13 h12 h9 h6 h5 h4 h2
              omega
          · rw [max_eq_left (le_of_not_ge branch17)] at h18
            clear * - h21 h18
            omega
      · rw [max_eq_left (le_of_not_ge branch13)] at h12
        by_cases branch19 : (a ≤ ((4 * m) - 1))
        · rw [max_eq_right branch19] at h12
          by_cases branch20 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch20] at h18
            by_cases branch21 : (0 ≤ (-v))
            · rw [max_eq_right branch21] at h19
              clear * - branch21 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch21)] at h19
              clear * - h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch20)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch19)] at h12
          by_cases branch22 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch22] at h18
            by_cases branch23 : (0 ≤ (-v))
            · rw [max_eq_right branch23] at h19
              clear * - branch23 h21 h20 h19 h18 h17 h13 h12 h9 h6 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch23)] at h19
              clear * - branch23 branch0 h20 h19 h18 h17 h16 h14 h13 h12 h9 h6 h5 h4 h2
              omega
          · rw [max_eq_left (le_of_not_ge branch22)] at h18
            clear * - h21 h18
            omega
  · rw [if_neg branch0] at h9
    by_cases branch24 : (0 ≤ (th - ep - h - 0))
    · rw [max_eq_right branch24] at h8
      by_cases branch25 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
      · rw [max_eq_right branch25] at h12
        by_cases branch26 : (a ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch26] at h12
          by_cases branch27 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch27] at h18
            by_cases branch28 : (0 ≤ (-v))
            · rw [max_eq_right branch28] at h19
              clear * - branch28 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch28)] at h19
              clear * - branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch27)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch26)] at h12
          by_cases branch29 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch29] at h18
            by_cases branch30 : (0 ≤ (-v))
            · rw [max_eq_right branch30] at h19
              clear * - branch30 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch30)] at h19
              clear * - branch26 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch29)] at h18
            clear * - h21 h18
            omega
      · rw [max_eq_left (le_of_not_ge branch25)] at h12
        by_cases branch31 : (a ≤ ((4 * m) - 1))
        · rw [max_eq_right branch31] at h12
          by_cases branch32 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch32] at h18
            by_cases branch33 : (0 ≤ (-v))
            · rw [max_eq_right branch33] at h19
              clear * - branch33 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch33)] at h19
              clear * - branch25 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch32)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch31)] at h12
          by_cases branch34 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch34] at h18
            by_cases branch35 : (0 ≤ (-v))
            · rw [max_eq_right branch35] at h19
              clear * - branch35 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch35)] at h19
              clear * - branch25 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch34)] at h18
            clear * - h21 h18
            omega
    · rw [max_eq_left (le_of_not_ge branch24)] at h8
      by_cases branch36 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
      · rw [max_eq_right branch36] at h12
        by_cases branch37 : (a ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch37] at h12
          by_cases branch38 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch38] at h18
            by_cases branch39 : (0 ≤ (-v))
            · rw [max_eq_right branch39] at h19
              clear * - branch39 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch39)] at h19
              clear * - branch37 branch24 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch38)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch37)] at h12
          by_cases branch40 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch40] at h18
            by_cases branch41 : (0 ≤ (-v))
            · rw [max_eq_right branch41] at h19
              clear * - branch41 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch41)] at h19
              clear * - branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch40)] at h18
            clear * - h21 h18
            omega
      · rw [max_eq_left (le_of_not_ge branch36)] at h12
        by_cases branch42 : (a ≤ ((4 * m) - 1))
        · rw [max_eq_right branch42] at h12
          by_cases branch43 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch43] at h18
            by_cases branch44 : (0 ≤ (-v))
            · rw [max_eq_right branch44] at h19
              clear * - branch44 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch44)] at h19
              clear * - branch42 branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch43)] at h18
            clear * - h21 h18
            omega
        · rw [max_eq_left (le_of_not_ge branch42)] at h12
          by_cases branch45 : (0 ≤ (g1 - (3 * x)))
          · rw [max_eq_right branch45] at h18
            by_cases branch46 : (0 ≤ (-v))
            · rw [max_eq_right branch46] at h19
              clear * - branch46 branch0 h21 h18 h16 h14 h5 h4 h2
              omega
            · rw [max_eq_left (le_of_not_ge branch46)] at h19
              clear * - branch0 h21 h20 h19 h18 h17 h16 h15 h14 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch45)] at h18
            clear * - h21 h18
            omega

theorem term_exception_fourth_num (o g a m k P loss R th ep g1 zz e2 wp yd kap j w fw x v sc en bn : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (th = (o + (2 * g))))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : (o = ((2 * e2) + zz)))
    (h7 : (zz = (if (g1 > 0) then 1 else 0)))
    (h8 : (P = (e2 + (2 * wp))))
    (h9 : (P ≥ 0))
    (h10 : (yd ≥ 0))
    (h11 : (k = (2 * kap)))
    (h12 : (j = (a + (2 * R))))
    (h13 : (fw = (w - o - g)))
    (h14 : (fw = (wp + (R - g1))))
    (h15 : (kap ≥ (min j w)))
    (h16 : (x = (e2 + wp)))
    (h17 : (v = (kap - (2 * x))))
    (h18 : (sc = ((k + R) - g1)))
    (h19 : (en = (max 0 (g1 - (3 * x)))))
    (h20 : (bn = (max 0 (-v))))
    (h21 : (loss = (-(o + (2 * fw)))))
    (h22 : (a ≥ 1))
    (h23 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h7
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h5
      by_cases branch2 : (j ≤ w)
      · rw [min_eq_left branch2] at h15
        by_cases branch3 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch3] at h19
          by_cases branch4 : (0 ≤ (-v))
          · rw [max_eq_right branch4] at h20
            clear * - branch4 branch2 h23 h22 h21 h19 h17 h16 h14 h13 h12 h11 h7 h6 h5 h4 h3 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h20
            clear * - branch2 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h19
          clear * - h23 h19
          omega
      · rw [min_eq_right (le_of_not_ge branch2)] at h15
        by_cases branch5 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch5] at h19
          by_cases branch6 : (0 ≤ (-v))
          · rw [max_eq_right branch6] at h20
            clear * - branch6 branch1 h21 h20 h19 h18 h17 h16 h14 h11 h10 h7 h6 h5 h4 h3 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch6)] at h20
            clear * - branch6 h21 h20 h19 h18 h16 h14 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch5)] at h19
          clear * - h23 h19
          omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h5
      by_cases branch7 : (j ≤ w)
      · rw [min_eq_left branch7] at h15
        by_cases branch8 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch8] at h19
          by_cases branch9 : (0 ≤ (-v))
          · rw [max_eq_right branch9] at h20
            clear * - branch9 h23 h22 h21 h19 h17 h16 h15 h14 h12 h9 h8 h7 h6 h5 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch9)] at h20
            clear * - h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch8)] at h19
          clear * - h23 h19
          omega
      · rw [min_eq_right (le_of_not_ge branch7)] at h15
        by_cases branch10 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch10] at h19
          by_cases branch11 : (0 ≤ (-v))
          · rw [max_eq_right branch11] at h20
            clear * - branch11 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h7 h6 h5 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch11)] at h20
            clear * - branch11 h21 h20 h19 h18 h17 h16 h14 h11 h10 h9 h8 h7 h6 h5 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch10)] at h19
          clear * - h23 h19
          omega
  · rw [if_neg branch0] at h7
    by_cases branch12 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch12] at h5
      by_cases branch13 : (j ≤ w)
      · rw [min_eq_left branch13] at h15
        by_cases branch14 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch14] at h19
          clear * - branch0 h23 h19 h16 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch14)] at h19
          clear * - h23 h19
          omega
      · rw [min_eq_right (le_of_not_ge branch13)] at h15
        by_cases branch15 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch15] at h19
          clear * - branch0 h23 h19 h16 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch15)] at h19
          clear * - h23 h19
          omega
    · rw [max_eq_left (le_of_not_ge branch12)] at h5
      by_cases branch16 : (j ≤ w)
      · rw [min_eq_left branch16] at h15
        by_cases branch17 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch17] at h19
          clear * - branch0 h23 h19 h16 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch17)] at h19
          clear * - h23 h19
          omega
      · rw [min_eq_right (le_of_not_ge branch16)] at h15
        by_cases branch18 : (0 ≤ (g1 - (3 * x)))
        · rw [max_eq_right branch18] at h19
          clear * - branch0 h23 h19 h16 h9 h8 h7 h6 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch18)] at h19
          clear * - h23 h19
          omega

private theorem term_exception_log_near_first_cut_0 (o g a h m k P loss R th ep pb g1 zz e2 wp zd kap fw x v sc cost : ℤ)
    (premise0 : ((th - m - 0 - a) = (2 * R)))
    (h23 : ((11 + a + zz + (4 * sc)) ≥ 11))
    (h22 : (a ≥ 1))
    (h21 : (loss = (-(o + (2 * fw)))))
    (h20 : (cost = (loss - k)))
    (h18 : (v = (kap - (2 * x))))
    (h17 : (x = (e2 + wp)))
    (h16 : (fw = (wp + (R - g1))))
    (h15 : (k = (2 * kap)))
    (h14 : (P ≥ (g - 0 - R - pb)))
    (h12 : (P = (e2 + (2 * wp))))
    (h11 : (zz = 1))
    (h9 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h8 : (o = ((2 * e2) + zz)))
    (h7 : (zd ≥ 0))
    (h6 : (loss ≤ (((2 * m) - th) + 0)))
    (h5 : (k ≥ ((2 * ep) - 0)))
    (h4 : (ep = ((m + 1) / 2)))
    (h3 : (m ≤ (2 * th)))
    (h2 : (th = (o + (2 * g))))
    (h1 : (h ≥ 0))
    : (((g1 + 1) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_contra failed_goal
  have rounding_cases0 : (((m + h) % 4) = 0) ∨ (((m + h) % 4) = 1) ∨ (((m + h) % 4) = 2) ∨ (((m + h) % 4) = 3) := by
    clear * - h
    omega
  rcases rounding_cases0 with rounding | rounding | rounding | rounding
  · have given_0 : (m + 2*R - 4*sc - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h2 h23 h11 premise0 h8 rounding
      omega
    have given_1 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h22 premise0 h8 h11 h2 rounding
      omega
    have given_2 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h14 h12 h9 rounding
      omega
    have given_3 : (0 - zd) ≤ (0:ℤ) := by
      clear * - h7 rounding
      omega
    have given_4 : (g - m - fw) ≤ (0:ℤ) := by
      clear * - h6 h2 h21 rounding
      omega
    have given_5 : (ep - kap) ≤ (0:ℤ) := by
      clear * - h15 h5 rounding
      omega
    have given_6 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h8 h3 h2 h11 rounding
      omega
    have given_7 : (m - 4*((m + h) / 4)) ≤ (0:ℤ) := by
      clear * - rounding h1
      omega
    have given_8 : (sc + fw + kap + 5*e2 + 2*wp + 2*g + zd - m - R) ≤ (-1:ℤ) := by
      clear * - h21 failed_goal h18 h16 h17 h15 premise0 h2 h8 h11 h20 rounding
      omega
    have given_9 : (ep + 2*(((th - ep - h - 0) + 1) / 2) + 4*((m + h) / 4) - m - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h11 h8 h2 rounding
      omega
    have given_12 : (m - 2*ep) ≤ (0:ℤ) := by
      clear * - h4 rounding
      omega
    have cut_0_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_5, given_4, given_0, given_3, given_9, given_12, given_8, given_7, given_2, given_6]
    have cut_0 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (m + R - 3*e2 - wp - 2*g) < (1:ℤ) := by
      linarith only [given_12, given_9, given_7, given_1, given_6, given_2]
    have cut_1 : (m + R - 3*e2 - wp - 2*g) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (2*e2 + 2*g - m - 2*R) < (2:ℤ) := by
      linarith only [given_3, given_8, given_0, given_6, given_9, given_12, given_4, given_2, given_5, given_7]
    have cut_2 : (2*e2 + 2*g - m - 2*R) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [given_4, cut_0, cut_2, given_12, cut_1, given_8, given_3, given_5]
  · have given_0 : (m + 2*R - 4*sc - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h11 premise0 h23 h8 h2 rounding
      omega
    have given_1 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - premise0 h11 h8 h22 h2 rounding
      omega
    have given_2 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h9 h14 h12 rounding
      omega
    have given_3 : (0 - zd) ≤ (0:ℤ) := by
      clear * - h7 rounding
      omega
    have given_4 : (g - m - fw) ≤ (0:ℤ) := by
      clear * - h21 h6 h2 rounding
      omega
    have given_5 : (ep - kap) ≤ (0:ℤ) := by
      clear * - h15 h5 rounding
      omega
    have given_6 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h3 h2 h8 h11 rounding
      omega
    have given_7 : (m - 4*((m + h) / 4)) ≤ (1:ℤ) := by
      clear * - rounding h1
      omega
    have given_8 : (sc + fw + kap + 5*e2 + 2*wp + 2*g + zd - m - R) ≤ (-1:ℤ) := by
      clear * - h17 h21 h16 premise0 h18 h20 h2 failed_goal h11 h15 h8 rounding
      omega
    have given_9 : (ep + 2*(((th - ep - h - 0) + 1) / 2) + 4*((m + h) / 4) - m - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h2 h11 rounding h8
      omega
    have given_12 : (m - 2*ep) ≤ (0:ℤ) := by
      clear * - h4 rounding
      omega
    have cut_0_strict : ((((th - ep - h - 0) + 1) / 2)) < (2:ℤ) := by
      linarith only [given_4, given_7, given_9, given_12, given_8, given_0, given_1, given_3, given_2, given_5]
    have cut_0 : ((((th - ep - h - 0) + 1) / 2)) ≤ (1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_3, given_4, given_7, given_6, given_0, given_8, given_12, given_5, given_9, given_2]
    have cut_1 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (m + R - 2*e2 - 2*g - ((m + h) / 4)) < (1:ℤ) := by
      linarith only [given_1, given_7, given_6]
    have cut_2 : (m + R - 2*e2 - 2*g - ((m + h) / 4)) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [given_12, cut_0, given_4, given_9, given_8, cut_2, given_5, given_2, cut_1, given_1, given_3]
  · have given_0 : (m + 2*R - 4*sc - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - premise0 h8 h2 h23 h11 rounding
      omega
    have given_1 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h2 h8 h11 h22 premise0 rounding
      omega
    have given_2 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h9 h12 h14 rounding
      omega
    have given_3 : (0 - zd) ≤ (0:ℤ) := by
      clear * - h7 rounding
      omega
    have given_4 : (g - m - fw) ≤ (0:ℤ) := by
      clear * - h2 h6 h21 rounding
      omega
    have given_5 : (ep - kap) ≤ (0:ℤ) := by
      clear * - h15 h5 rounding
      omega
    have given_6 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h2 h8 h3 h11 rounding
      omega
    have given_7 : (m - 4*((m + h) / 4)) ≤ (2:ℤ) := by
      clear * - h1 rounding
      omega
    have given_8 : (sc + fw + kap + 5*e2 + 2*wp + 2*g + zd - m - R) ≤ (-1:ℤ) := by
      clear * - h11 premise0 failed_goal h2 h15 h21 h17 h20 h8 h16 h18 rounding
      omega
    have given_9 : (ep + 2*(((th - ep - h - 0) + 1) / 2) + 4*((m + h) / 4) - m - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h11 h8 rounding h2
      omega
    have given_12 : (m - 2*ep) ≤ (0:ℤ) := by
      clear * - h4 rounding
      omega
    have cut_0_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_9, given_6, given_4, given_8, given_12, given_0, given_3, given_7, given_5, given_2]
    have cut_0 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (3*m + R - 9*e2 - wp - 8*g - ep) < (4:ℤ) := by
      linarith only [given_7, given_6, given_1, given_2, given_9, given_12]
    have cut_1 : (3*m + R - 9*e2 - wp - 8*g - ep) ≤ (3:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (2*e2 + 2*g - m - 2*R) < (2:ℤ) := by
      linarith only [given_12, given_2, given_8, given_6, given_5, given_3, given_4, given_0, given_7, given_9]
    have cut_2 : (2*e2 + 2*g - m - 2*R) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (m + 2*R + (((th - ep - h - 0) + 1) / 2) + ((m + h) / 4) - 3*e2 - 3*g) < (1:ℤ) := by
      linarith only [given_12, given_9, given_1, given_7]
    have cut_3 : (m + 2*R + (((th - ep - h - 0) + 1) / 2) + ((m + h) / 4) - 3*e2 - 3*g) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    linarith only [given_12, given_2, given_4, given_7, given_8, cut_1, given_5, given_3, cut_2, cut_0, cut_3]
  · have given_0 : (m + 2*R - 4*sc - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h8 premise0 h2 h11 h23 rounding
      omega
    have given_1 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h2 h22 premise0 h11 h8 rounding
      omega
    have given_2 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h14 h12 h9 rounding
      omega
    have given_3 : (0 - zd) ≤ (0:ℤ) := by
      clear * - h7 rounding
      omega
    have given_4 : (g - m - fw) ≤ (0:ℤ) := by
      clear * - h2 h6 h21 rounding
      omega
    have given_5 : (ep - kap) ≤ (0:ℤ) := by
      clear * - h15 h5 rounding
      omega
    have given_6 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h3 h11 h8 h2 rounding
      omega
    have given_7 : (m - 4*((m + h) / 4)) ≤ (3:ℤ) := by
      clear * - h1 rounding
      omega
    have given_8 : (sc + fw + kap + 5*e2 + 2*wp + 2*g + zd - m - R) ≤ (-1:ℤ) := by
      clear * - h11 h18 premise0 h21 h2 h20 h17 h15 h8 h16 failed_goal rounding
      omega
    have given_9 : (ep + 2*(((th - ep - h - 0) + 1) / 2) + 4*((m + h) / 4) - m - 2*e2 - 2*g) ≤ (-1:ℤ) := by
      clear * - rounding h2 h11 h8
      omega
    have given_12 : (m - 2*ep) ≤ (0:ℤ) := by
      clear * - h4 rounding
      omega
    have cut_0_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_12, given_0, given_2, given_9, given_4, given_5, given_7, given_6, given_3, given_8]
    have cut_0 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (2*e2 + 2*g + ((m + h) / 4) - m - R) < (0:ℤ) := by
      linarith only [given_5, given_8, given_2, given_12, given_1, given_9, given_0, given_3, given_7, given_4]
    have cut_1 : (2*e2 + 2*g + ((m + h) / 4) - m - R) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (m + R + ((m + h) / 4) - 4*e2 - wp - 3*g) < (1:ℤ) := by
      linarith only [given_9, given_1, given_2, given_12, given_6]
    have cut_2 : (m + R + ((m + h) / 4) - 4*e2 - wp - 3*g) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_9, given_12, cut_1, given_1, given_7]
    have cut_3 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [given_12, given_1, given_3, given_5, given_7, cut_2, given_8, given_4, cut_0, given_2]
    have cut_4 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    linarith only [cut_4, cut_3]

private theorem term_exception_log_near_first_cut_1 (o g a m k P loss R th ep pb g1 zz e2 wp zd kap fw x v sc cost : ℤ)
    (premise0 : ((th - m - 0 - a) = (2 * R)))
    (h23 : ((11 + a + zz + (4 * sc)) ≥ 11))
    (h22 : (a ≥ 1))
    (h21 : (loss = (-(o + (2 * fw)))))
    (h20 : (cost = (loss - k)))
    (h18 : (v = (kap - (2 * x))))
    (h17 : (x = (e2 + wp)))
    (h16 : (fw = (wp + (R - g1))))
    (h15 : (k = (2 * kap)))
    (h14 : (P ≥ (g - 0 - R - pb)))
    (h12 : (P = (e2 + (2 * wp))))
    (h11 : (zz = 1))
    (h9 : (pb = ((0 + 1) / 2)))
    (h8 : (o = ((2 * e2) + zz)))
    (h7 : (zd ≥ 0))
    (h6 : (loss ≤ (((2 * m) - th) + 0)))
    (h5 : (k ≥ ((2 * ep) - 0)))
    (h4 : (ep = ((m + 1) / 2)))
    (h3 : (m ≤ (2 * th)))
    (h2 : (th = (o + (2 * g))))
    : (((g1 + 1) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_contra failed_goal
  have given_0 : (m + 2*R - 4*sc - 2*e2 - 2*g) ≤ (2:ℤ) := by
    clear * - h8 h2 h23 h11 premise0
    omega
  have given_1 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
    clear * - h11 h2 premise0 h22 h8
    omega
  have given_2 : (g - R - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h12 h9 h14
    omega
  have given_3 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_4 : (g - m - fw) ≤ (0:ℤ) := by
    clear * - h2 h21 h6
    omega
  have given_5 : (((m + 1) / 2) - kap) ≤ (0:ℤ) := by
    clear * - h15 h4 h5
    omega
  have given_6 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
    clear * - h8 h11 h2 h3
    omega
  have given_7 : (sc + fw + kap + 5*e2 + 2*wp + 2*g + zd - m - R) ≤ (-1:ℤ) := by
    clear * - h16 failed_goal h20 h11 h2 premise0 h17 h21 h8 h18 h15
    omega
  have given_9 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : (0 - sc) < (1:ℤ) := by
    linarith only [given_7, given_5, given_0, given_3, given_4, given_2, given_6, given_9]
  have cut_0 : (0 - sc) ≤ (0:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (2*e2 + 2*g - m - 2*R) < (1:ℤ) := by
    linarith only [given_5, given_0, given_9, given_3, given_7, given_4, given_2, given_6]
  have cut_1 : (2*e2 + 2*g - m - 2*R) ≤ (0:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (m + R - 3*e2 - wp - 2*g) < (1:ℤ) := by
    linarith only [given_2, given_1, given_6]
  have cut_2 : (m + R - 3*e2 - wp - 2*g) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  linarith only [cut_2, cut_1, cut_0, given_5, given_4, given_3, given_7, given_9]

theorem term_exception_log_near_first (o g a h m k P loss R th ep pb g1 zz e2 wp zd kap fw x v sc cost : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : (th = (o + (2 * g))))
    (h3 : (m ≤ (2 * th)))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 0)))
    (h6 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h7 : (zd ≥ 0))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h10 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h11 : (zz = (if (g1 > 0) then 1 else 0)))
    (h12 : (P = (e2 + (2 * wp))))
    (h13 : (P ≥ 0))
    (h14 : (P ≥ (g - 0 - R - pb)))
    (h15 : (k = (2 * kap)))
    (h16 : (fw = (wp + (R - g1))))
    (h17 : (x = (e2 + wp)))
    (h18 : (v = (kap - (2 * x))))
    (h19 : (sc = ((k + R) - g1)))
    (h20 : (cost = (loss - k)))
    (h21 : (loss = (-(o + (2 * fw)))))
    (h22 : (a ≥ 1))
    (h23 : ((11 + a + zz + (4 * sc)) ≥ 11))
    (h24 : (g1 > 0))
    : (((g1 + 1) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h10 branch0
    clear h10
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h11
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h6
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h9
          clear * - premise0 h23 h22 h21 h20 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2 h1
          exact term_exception_log_near_first_cut_0 o g a h m k P loss R th ep pb g1 zz e2 wp zd kap fw x v sc cost premise0 h23 h22 h21 h20 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2 h1
        · rw [max_eq_left (le_of_not_ge branch3)] at h9
          clear * - premise0 h23 h22 h21 h20 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2
          exact term_exception_log_near_first_cut_1 o g a m k P loss R th ep pb g1 zz e2 wp zd kap fw x v sc cost premise0 h23 h22 h21 h20 h18 h17 h16 h15 h14 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2
      · rw [max_eq_left (le_of_not_ge branch2)] at h6
        clear * - branch2 branch0 h4 h3
        omega
    · rw [if_neg branch1] at h11
      clear * - branch1 h24
      omega
  · clear h10
    by_cases branch4 : (g1 > 0)
    · rw [if_pos branch4] at h11
      by_cases branch5 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch5] at h6
        clear * - branch0 h24 h22 h21 h20 h19 h18 h17 h16 h15 h11 h8 h7 h6 h5 h4 h3
        omega
      · rw [max_eq_left (le_of_not_ge branch5)] at h6
        clear * - h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h8 h7 h6 h0
        omega
    · rw [if_neg branch4] at h11
      clear * - branch4 h24
      omega

theorem term_exception_log_near_second (o g a h yy m k P loss R th ep pb g1 zz e2 wp yd kap j w fw x cost : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h10 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h11 : (yy = (if (g > 0) then 1 else 0)))
    (h12 : (zz = (if (g1 > 0) then 1 else 0)))
    (h13 : (P = (e2 + (2 * wp))))
    (h14 : (P ≥ 0))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h16 : (yd ≥ 0))
    (h17 : (k = (2 * kap)))
    (h18 : (j = (a + (2 * R))))
    (h19 : (fw = (w - o - g)))
    (h20 : (kap ≥ (min j w)))
    (h21 : (x = (e2 + wp)))
    (h22 : (cost = (loss - k)))
    (h23 : (loss = (-(o + (2 * fw)))))
    (h24 : (a ≥ 1))
    : (((g1 + 1) - (3 * x) - (1 * (kap - cost))) ≤ ((g1 + yd) - wp)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h10 branch0
    clear h10
    by_cases branch1 : (g > 0)
    · rw [if_pos branch1] at h11
      by_cases branch2 : (g1 > 0)
      · rw [if_pos branch2] at h12
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h7
          by_cases branch4 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch4] at h9
            clear * - branch1 premise0 branch0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h9
            clear * - branch1 premise0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h7
          clear * - branch3 branch1 branch0 h24 h11 h5 h3 h2 h1
          omega
      · rw [if_neg branch2] at h12
        by_cases branch5 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch5] at h7
          by_cases branch6 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch6] at h9
            clear * - branch1 premise0 branch0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
            omega
          · rw [max_eq_left (le_of_not_ge branch6)] at h9
            clear * - branch1 premise0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch5)] at h7
          clear * - branch5 branch1 branch0 h24 h11 h5 h3 h2 h1
          omega
    · rw [if_neg branch1] at h11
      by_cases branch7 : (g1 > 0)
      · rw [if_pos branch7] at h12
        by_cases branch8 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch8] at h7
          by_cases branch9 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch9] at h9
            clear * - premise0 branch0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch9)] at h9
            clear * - premise0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch8)] at h7
          clear * - branch8 branch0 h24 h11 h5 h3 h2 h1 h0
          omega
      · rw [if_neg branch7] at h12
        by_cases branch10 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch10] at h7
          by_cases branch11 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch11] at h9
            clear * - premise0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch11)] at h9
            clear * - premise0 h24 h22 h21 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch10)] at h7
          clear * - branch10 branch0 h24 h11 h5 h3 h2 h1 h0
          omega
  · clear h10
    by_cases branch12 : (g > 0)
    · rw [if_pos branch12] at h11
      by_cases branch13 : (g1 > 0)
      · rw [if_pos branch13] at h12
        by_cases branch14 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch14] at h7
          clear * - branch12 branch0 h24 h22 h21 h17 h16 h14 h13 h12 h11 h8 h7 h6 h5 h3 h2 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch14)] at h7
          clear * - h24 h23 h22 h21 h17 h16 h14 h13 h12 h11 h8 h7 h6 h5 h4 h2 h1
          omega
      · rw [if_neg branch13] at h12
        by_cases branch15 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch15] at h7
          clear * - branch12 branch0 h24 h22 h21 h17 h16 h14 h13 h12 h11 h8 h7 h6 h5 h3 h2 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch15)] at h7
          by_cases branch16 : (0 ≤ (th - ep - h - 0))
          · rw [max_eq_right branch16] at h9
            by_cases branch17 : (j ≤ w)
            · rw [min_eq_left branch17] at h20
              clear * - h24 h22 h21 h20 h18 h17 h16 h15 h13 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2 h1
              omega
            · rw [min_eq_right (le_of_not_ge branch17)] at h20
              clear * - branch12 h24 h23 h22 h21 h20 h19 h17 h16 h14 h13 h12 h11 h8 h7 h2 h1
              omega
          · rw [max_eq_left (le_of_not_ge branch16)] at h9
            clear * - branch16 branch12 h24 h22 h21 h17 h16 h14 h13 h12 h11 h8 h7 h6 h5 h4 h3 h2
            omega
    · rw [if_neg branch12] at h11
      by_cases branch18 : (g1 > 0)
      · rw [if_pos branch18] at h12
        by_cases branch19 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch19] at h7
          clear * - branch19 branch12 branch0 h22 h21 h17 h16 h14 h13 h12 h8 h7 h6 h5 h3
          omega
        · rw [max_eq_left (le_of_not_ge branch19)] at h7
          clear * - branch19 branch12 h23 h22 h21 h17 h16 h14 h13 h12 h8 h7 h6 h5 h4 h3
          omega
      · rw [if_neg branch18] at h12
        by_cases branch20 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch20] at h7
          clear * - branch0 h24 h22 h21 h17 h16 h14 h13 h12 h11 h8 h7 h6 h5 h3 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch20)] at h7
          clear * - branch20 branch12 h22 h21 h17 h16 h14 h13 h12 h8 h7 h6 h5 h4 h3
          omega

theorem term_exception_log_zero_plus (o g a h yy m k loss R th ep g1 zz e2 wp kap j w fw x sc cost : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (k ≥ ((2 * ep) - 0)))
    (h6 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : (yy = (if (g > 0) then 1 else 0)))
    (h9 : (zz = (if (g1 > 0) then 1 else 0)))
    (h10 : (wp ≥ 0))
    (h11 : (k = (2 * kap)))
    (h12 : (j = (a + (2 * R))))
    (h13 : (fw = (w - o - g)))
    (h14 : (fw = (wp + (R - g1))))
    (h15 : (kap ≥ (min j w)))
    (h16 : (j ≥ (min kap w)))
    (h17 : (x = (e2 + wp)))
    (h18 : (sc = ((k + R) - g1)))
    (h19 : (cost = (loss - k)))
    (h20 : (loss = (-(o + (2 * fw)))))
    (h21 : (a ≥ 1))
    (h22 : (g1 = 0))
    : ((((g1 + 1) - (3 * x) - (1 * (kap - cost))) + ((3 * kap) - (2 * x) - sc - zz)) ≤ 0) := by
  by_cases branch0 : (g > 0)
  · rw [if_pos branch0] at h8
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h9
      clear * - branch1 h22
      omega
    · rw [if_neg branch1] at h9
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h6
        by_cases branch3 : (j ≤ w)
        · rw [min_eq_left branch3] at h15
          by_cases branch4 : (kap ≤ w)
          · rw [min_eq_left branch4] at h16
            clear * - branch0 h22 h21 h20 h19 h18 h17 h16 h14 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h16
            clear * - branch4 branch0 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h8 h7 h2 h1
            omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h15
          clear * - branch3 branch0 h22 h21 h20 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h2 h1
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h6
        by_cases branch5 : (j ≤ w)
        · rw [min_eq_left branch5] at h15
          clear * - h22 h21 h20 h19 h18 h17 h15 h14 h12 h11 h9 h7 h6
          omega
        · rw [min_eq_right (le_of_not_ge branch5)] at h15
          clear * - branch5 branch0 h22 h21 h20 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h2 h1
          omega
  · rw [if_neg branch0] at h8
    by_cases branch6 : (g1 > 0)
    · rw [if_pos branch6] at h9
      clear * - branch6 h22
      omega
    · rw [if_neg branch6] at h9
      by_cases branch7 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch7] at h6
        by_cases branch8 : (j ≤ w)
        · rw [min_eq_left branch8] at h15
          by_cases branch9 : (kap ≤ w)
          · rw [min_eq_left branch9] at h16
            clear * - branch8 branch0 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3
            omega
          · rw [min_eq_right (le_of_not_ge branch9)] at h16
            clear * - branch9 h22 h21 h20 h19 h18 h17 h16 h14 h13 h12 h11 h10 h9 h8 h7 h2 h1 h0
            omega
        · rw [min_eq_right (le_of_not_ge branch8)] at h15
          clear * - branch8 h22 h21 h20 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h2 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h6
        by_cases branch10 : (j ≤ w)
        · rw [min_eq_left branch10] at h15
          clear * - h22 h21 h20 h19 h18 h17 h15 h14 h12 h11 h9 h7 h6
          omega
        · rw [min_eq_right (le_of_not_ge branch10)] at h15
          clear * - branch10 h22 h21 h20 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h2 h1 h0
          omega

theorem term_exception_log_zero_minus (o g a h yy m k loss R th ep g1 zz e2 wp kap j w fw x sc cost : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (h ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : (yy = (if (g > 0) then 1 else 0)))
    (h10 : (zz = (if (g1 > 0) then 1 else 0)))
    (h11 : (wp ≥ 0))
    (h12 : (k = (2 * kap)))
    (h13 : (j = (a + (2 * R))))
    (h14 : (fw = (w - o - g)))
    (h15 : (fw = (wp + (R - g1))))
    (h16 : (kap ≥ (min j w)))
    (h17 : (x = (e2 + wp)))
    (h18 : (sc = ((k + R) - g1)))
    (h19 : (cost = (loss - k)))
    (h20 : (loss = (-(o + (2 * fw)))))
    (h21 : (a ≥ 1))
    (h22 : (g1 = 0))
    : ((((g1 + 1) - (3 * x) - (1 * (kap - cost))) + (-((3 * kap) - (2 * x) - sc - zz))) ≤ 0) := by
  by_cases branch0 : (g > 0)
  · rw [if_pos branch0] at h9
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h10
      clear * - branch1 h22
      omega
    · rw [if_neg branch1] at h10
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h7
        clear * - branch2 branch0 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h7
        by_cases branch3 : (j ≤ w)
        · rw [min_eq_left branch3] at h16
          clear * - h21 h19 h18 h17 h16 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h16
          clear * - branch3 branch0 h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h8 h2 h1
          omega
  · rw [if_neg branch0] at h9
    by_cases branch4 : (g1 > 0)
    · rw [if_pos branch4] at h10
      clear * - branch4 h22
      omega
    · rw [if_neg branch4] at h10
      by_cases branch5 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch5] at h7
        clear * - branch5 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch5)] at h7
        clear * - branch5 branch0 h22 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h3
        omega

theorem term_exception_loss (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd kap fw x v sc cost az orderH charge : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h8 : ((g1 = 0) ∨ (zd = 0)))
    (h9 : (o = ((2 * e2) + zz)))
    (h10 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h11 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h12 : (zz = (if (g1 > 0) then 1 else 0)))
    (h13 : (P = (e2 + (2 * wp))))
    (h14 : (P ≥ 0))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h16 : (yd ≥ 0))
    (h17 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h18 : (k = (2 * kap)))
    (h19 : (fw = (wp + (R - g1))))
    (h20 : (x = (e2 + wp)))
    (h21 : (v = (kap - (2 * x))))
    (h22 : (sc = ((k + R) - g1)))
    (h23 : (cost = (loss - k)))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h25 : (a ≥ 1))
    (h26 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h27 : (charge ≥ 0))
    (h28 : (charge ≥ (g1 - orderH)))
    (h29 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h30 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h31 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 4)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h11 branch0
    clear h11
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h12
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h7
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h10
          by_cases branch4 : (wp ≤ (g1 + yd))
          · rw [min_eq_left branch4] at h17
            clear * - branch1 premise0 h31 h30 h29 h28 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3 h2
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h17
            clear * - branch1 branch0 h27 h24 h23 h20 h19 h17 h16 h15 h13 h10 h8 h7 h6 h5 h3 h2 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h10
          by_cases branch5 : (wp ≤ (g1 + yd))
          · rw [min_eq_left branch5] at h17
            clear * - branch1 premise0 h31 h30 h29 h28 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h15 h13 h12 h10 h9 h8 h7 h6 h5 h3
            omega
          · rw [min_eq_right (le_of_not_ge branch5)] at h17
            clear * - branch1 h27 h24 h23 h20 h19 h17 h16 h15 h14 h13 h12 h10 h9 h8 h7 h6 h5 h3 h1
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h7
        clear * - branch0 h27 h23 h20 h14 h13 h12 h9 h7 h6 h5 h3 h1 h0
        omega
    · rw [if_neg branch1] at h12
      by_cases branch6 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch6] at h7
        by_cases branch7 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch7] at h10
          clear * - branch1 branch0 h27 h24 h23 h20 h19 h15 h13 h10 h7 h6 h5 h3 h2 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch7)] at h10
          clear * - branch1 h27 h24 h23 h20 h19 h15 h14 h13 h12 h10 h9 h7 h6 h5 h3 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch6)] at h7
        clear * - h27 h23 h20 h14 h13 h12 h9 h7 h6 h5 h4 h1
        omega
  · clear h11
    by_cases branch8 : (g1 > 0)
    · rw [if_pos branch8] at h12
      by_cases branch9 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch9] at h7
        clear * - branch9 branch0 h27 h23 h20 h14 h13 h12 h9 h7 h6 h5 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch9)] at h7
        clear * - h27 h23 h20 h14 h13 h12 h9 h7 h6 h5 h4 h1
        omega
    · rw [if_neg branch8] at h12
      by_cases branch10 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch10] at h7
        clear * - branch0 h27 h23 h20 h14 h13 h12 h9 h7 h6 h5 h3 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch10)] at h7
        clear * - h27 h23 h20 h14 h13 h12 h9 h7 h6 h5 h4 h1
        omega


end B6407TerminalOrderArithmetic
