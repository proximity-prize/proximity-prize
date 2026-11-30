import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace B6407TerminalOrderArithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem term_two_small_cut_0 (o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise1 : ((th - m - 1 - a) = (2 * R)))
    (premise0 : (charge ≥ (g1 - 8)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h25 : (loss = (-(o + (2 * fw)))))
    (h24 : (cost = (loss - k)))
    (h23 : (sc = ((k + R) - g1)))
    (h22 : (x = (e2 + wp)))
    (h21 : (fw = (wp + (R - g1))))
    (h20 : (wp ≥ (g + zd)))
    (h18 : (P ≥ (g - 1 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h14 : (pb = (((th - ep - h - 1) + 1) / 2)))
    (h13 : (o = ((2 * e2) + zz)))
    (h12 : (zd ≥ 0))
    (h10 : (loss ≤ (((2 * m) - th) + 2)))
    (h9 : (k ≥ ((2 * ep) - 2)))
    (h8 : (ep = ((m + 1) / 2)))
    (h7 : (m ≤ (2 * th)))
    (h5 : (th = (o + (2 * g))))
    (h3 : (h ≥ -1))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 144)) := by
  by_contra failed_goal
  have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by
    clear * - premise1
    omega
  have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by
    clear * - premise1
    omega
  have given_2 : (g1 - charge) ≤ (8:ℤ) := by
    clear * - premise0
    omega
  have given_3 : (0 - a - zz - 4*sc) ≤ (10:ℤ) := by
    clear * - h26
    omega
  have given_4 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_5 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_6 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_8 : (g1 + sc - R - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_9 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_11 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_14 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_15 : (g - R - P - pb) ≤ (1:ℤ) := by
    clear * - h18
    omega
  have given_16 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_18 : (zz) ≤ (1:ℤ) := by
    clear * - h16
    omega
  have given_20 : (pb - (((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have given_22 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_23 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_24 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_25 : (th + loss - 2*m) ≤ (2:ℤ) := by
    clear * - h10
    omega
  have given_26 : (2*ep - k) ≤ (2:ℤ) := by
    clear * - h9
    omega
  have given_27 : (ep - ((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_28 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_29 : (m - 2*th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_32 : (0 - h) ≤ (1:ℤ) := by
    clear * - h3
    omega
  have given_33 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_34 : (6*charge + 16*sc + 40*x - 24*cost) ≤ (-145:ℤ) := by
    clear * - failed_goal
    omega
  have given_35 : (ep + h + 2*(((th - ep - h - 1) + 1) / 2) - th) ≤ (0:ℤ) := by
    clear * - ep
    omega
  have given_38 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : (pb) < (1:ℤ) := by
    linarith only [given_5, given_20, given_38, given_26, given_32, given_35, given_16, given_15, given_34, given_25, given_11, given_28, given_9, given_22, given_33, given_2, given_14, given_6, given_12, given_18, given_24, given_30]
  have cut_0 : (pb) ≤ (0:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (2*th - m) < (2:ℤ) := by
    linarith only [given_28, given_5, given_34, given_16, given_25, given_18, given_35, given_14, given_30, given_6, given_2, given_26, given_20, given_38, given_33, given_22, given_12, given_24, given_15, given_11, given_32, given_9]
  have cut_1 : (2*th - m) ≤ (1:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (3*charge + 8*sc + 20*x - 12*cost) < (-72:ℤ) := by
    linarith only [given_34]
  have cut_2 : (3*charge + 8*sc + 20*x - 12*cost) ≤ (-73:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (k - 2*ep) < (0:ℤ) := by
    linarith only [given_18, given_15, given_5, given_29, given_14, given_11, given_9, given_35, given_38, given_28, given_16, given_6, given_34, given_30, given_24, given_22, given_32, given_2, given_33, given_20, given_25, given_12]
  have cut_3 : (k - 2*ep) ≤ (-1:ℤ) := by
    clear * - cut_3_strict
    omega
  have cut_4_strict : (2*m - th - loss) < (0:ℤ) := by
    linarith only [given_26, given_22, given_6, given_16, given_12, given_33, given_29, given_28, given_30, given_20, given_9, given_14, given_32, given_24, given_35, given_5, given_38, given_2, given_18, given_34, given_11, given_15]
  have cut_4 : (2*m - th - loss) ≤ (-1:ℤ) := by
    clear * - cut_4_strict
    omega
  have cut_5_strict : (2*((m + 1) / 2) - m) < (1:ℤ) := by
    linarith only [given_30, given_14, given_18, given_34, given_20, given_2, given_11, given_9, given_35, given_16, given_5, given_22, given_15, given_6, given_29, given_33, given_32, given_28, given_26, given_12, given_24, given_25]
  have cut_5 : (2*((m + 1) / 2) - m) ≤ (0:ℤ) := by
    clear * - cut_5_strict
    omega
  have cut_6_strict : (loss + fw + e2 - m - a - R - 2*sc) < (7:ℤ) := by
    linarith only [given_23, given_4, given_3, given_29, given_0, given_25]
  have cut_6 : (loss + fw + e2 - m - a - R - 2*sc) ≤ (6:ℤ) := by
    clear * - cut_6_strict
    omega
  have cut_7_strict : (th + e2 - a - R - 2*sc - o - g - ((m + 1) / 2)) < (6:ℤ) := by
    linarith only [given_23, given_30, given_0, given_38, given_3]
  have cut_7 : (th + e2 - a - R - 2*sc - o - g - ((m + 1) / 2)) ≤ (5:ℤ) := by
    clear * - cut_7_strict
    omega
  have cut_8_strict : (sc) < (-2:ℤ) := by
    linarith only [given_4, given_30, given_34, given_14, given_29, given_33, given_6, given_24, given_11, given_18, given_2, given_13, given_8, given_22, given_15, given_16, cut_0, given_25]
  have cut_8 : (sc) ≤ (-3:ℤ) := by
    clear * - cut_8_strict
    omega
  have cut_9_strict : (zd) < (1:ℤ) := by
    linarith only [cut_4, given_16, given_30, cut_3, cut_6, given_33, given_11, given_22, given_27, cut_0, given_4, given_15, cut_2, given_6, given_14, given_1, given_13, cut_5, given_8, given_18, given_2]
  have cut_9 : (zd) ≤ (0:ℤ) := by
    clear * - cut_9_strict
    omega
  have cut_10_strict : (wp - g - zd) < (1:ℤ) := by
    linarith only [cut_2, given_13, given_8, given_22, cut_4, given_15, given_1, given_4, cut_0, cut_5, given_2, given_16, given_6, given_24, given_18, cut_3, given_33, given_27, cut_6, given_11, given_30]
  have cut_10 : (wp - g - zd) ≤ (0:ℤ) := by
    clear * - cut_10_strict
    omega
  linarith only [given_5, given_1, given_16, given_26, cut_1, given_28, given_25, given_12, cut_7, given_9, given_31, cut_0, given_15, cut_8, cut_9, cut_10]

private theorem term_two_small_cut_2 (o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise1 : ((th - m - 1 - a) = (2 * R)))
    (premise0 : (charge ≥ (g1 - 8)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h25 : (loss = (-(o + (2 * fw)))))
    (h24 : (cost = (loss - k)))
    (h23 : (sc = ((k + R) - g1)))
    (h22 : (x = (e2 + wp)))
    (h21 : (fw = (wp + (R - g1))))
    (h20 : (wp ≥ (g + zd)))
    (h18 : (P ≥ (g - 1 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h14 : (pb = ((0 + 1) / 2)))
    (h13 : (o = ((2 * e2) + zz)))
    (h12 : (zd ≥ 0))
    (h10 : (loss ≤ (((2 * m) - th) + 2)))
    (h9 : (k ≥ ((2 * ep) - 2)))
    (h8 : (ep = ((m + 1) / 2)))
    (h7 : (m ≤ (2 * th)))
    (h5 : (th = (o + (2 * g))))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 144)) := by
  by_contra failed_goal
  have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by
    clear * - premise1
    omega
  have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by
    clear * - premise1
    omega
  have given_2 : (g1 - charge) ≤ (8:ℤ) := by
    clear * - premise0
    omega
  have given_3 : (0 - a - zz - 4*sc) ≤ (10:ℤ) := by
    clear * - h26
    omega
  have given_4 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_5 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_6 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_8 : (g1 + sc - R - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_9 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_11 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_12 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_13 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_14 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_15 : (g - R - P - pb) ≤ (1:ℤ) := by
    clear * - h18
    omega
  have given_16 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_18 : (zz) ≤ (1:ℤ) := by
    clear * - h16
    omega
  have given_20 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have given_22 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_23 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_24 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_25 : (th + loss - 2*m) ≤ (2:ℤ) := by
    clear * - h10
    omega
  have given_26 : (2*ep - k) ≤ (2:ℤ) := by
    clear * - h9
    omega
  have given_28 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_29 : (m - 2*th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_32 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_33 : (6*charge + 16*sc + 40*x - 24*cost) ≤ (-145:ℤ) := by
    clear * - failed_goal
    omega
  have given_34 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
    clear * - failed_goal
    omega
  have given_37 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : (((0 + 1) / 2)) < (1:ℤ) := by
    linarith only [given_34]
  have cut_0 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (3*charge + 8*sc + 20*x - 12*cost) < (-72:ℤ) := by
    linarith only [given_33]
  have cut_1 : (3*charge + 8*sc + 20*x - 12*cost) ≤ (-73:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (2*th - m) < (2:ℤ) := by
    linarith only [given_30, given_14, given_34, given_16, given_15, given_9, given_2, given_24, given_37, given_28, given_25, given_11, given_18, given_26, given_32, given_5, given_33, given_22, given_20, given_6, given_12]
  have cut_2 : (2*th - m) ≤ (1:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (loss + fw + e2 - m - a - R - 2*sc) < (7:ℤ) := by
    linarith only [given_29, given_3, given_4, given_25, given_0, given_23]
  have cut_3 : (loss + fw + e2 - m - a - R - 2*sc) ≤ (6:ℤ) := by
    clear * - cut_3_strict
    omega
  have cut_4_strict : (a + zz + 4*sc) < (-5:ℤ) := by
    linarith only [given_6, given_1, given_8, given_24, given_13, given_33, given_16, given_32, given_20, given_34, given_11, given_18, given_25, given_14, given_30, given_29, given_2, given_22, given_4, given_15]
  have cut_4 : (a + zz + 4*sc) ≤ (-6:ℤ) := by
    clear * - cut_4_strict
    omega
  have cut_5_strict : (sc) < (-2:ℤ) := by
    linarith only [given_2, given_25, given_22, cut_0, given_30, given_13, given_15, given_11, given_20, given_18, given_24, given_6, given_14, given_8, given_4, given_32, given_33, given_29, given_16]
  have cut_5 : (sc) ≤ (-3:ℤ) := by
    clear * - cut_5_strict
    omega
  have cut_6_strict : (zd) < (1:ℤ) := by
    linarith only [given_2, cut_1, given_4, given_32, given_18, given_1, given_29, given_6, given_11, given_20, given_13, given_15, cut_3, cut_4, given_14, given_16, given_30, given_22, given_8, cut_0]
  have cut_6 : (zd) ≤ (0:ℤ) := by
    clear * - cut_6_strict
    omega
  have cut_7_strict : (wp - g - zd) < (1:ℤ) := by
    linarith only [given_16, given_2, given_18, given_8, cut_1, given_6, given_32, given_11, cut_0, given_30, given_13, cut_4, given_20, given_15, cut_3, given_29, given_24, given_1, given_22, given_4]
  have cut_7 : (wp - g - zd) ≤ (0:ℤ) := by
    clear * - cut_7_strict
    omega
  have cut_8_strict : (th + loss + fw + e2 - m - a - R - 2*sc - ((m + 1) / 2)) < (7:ℤ) := by
    linarith only [given_37, given_3, given_4, given_23, given_25, given_0]
  have cut_8 : (th + loss + fw + e2 - m - a - R - 2*sc - ((m + 1) / 2)) ≤ (6:ℤ) := by
    clear * - cut_8_strict
    omega
  linarith only [given_20, given_5, given_1, given_15, cut_7, cut_2, cut_0, cut_6, cut_5, given_9, given_28, cut_8, given_31, given_12, given_37, given_16, given_26]

private theorem term_two_small_cut_20 (o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise20 : ((th - m - 1 - a) = (2 * R)))
    (branch0 : (¬((g1 % 16) ≠ 0)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h25 : (loss = (-(o + (2 * fw)))))
    (h24 : (cost = (loss - k)))
    (h23 : (sc = ((k + R) - g1)))
    (h22 : (x = (e2 + wp)))
    (h21 : (fw = (wp + (R - g1))))
    (h20 : (wp ≥ (g + zd)))
    (h18 : (P ≥ (g - 1 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h14 : (pb = (((th - ep - h - 1) + 1) / 2)))
    (h13 : (o = ((2 * e2) + zz)))
    (h12 : (zd ≥ 0))
    (h10 : (loss ≤ (((2 * m) - th) + 2)))
    (h9 : (k ≥ ((2 * ep) - 2)))
    (h8 : (ep = ((m + 1) / 2)))
    (h7 : (m ≤ (2 * th)))
    (h5 : (th = (o + (2 * g))))
    (h3 : (h ≥ -1))
    (h1 : (charge ≥ (g1 - 16)))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 144)) := by
  by_contra failed_goal
  have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by
    clear * - premise20
    omega
  have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by
    clear * - premise20
    omega
  have given_2 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by
    clear * - branch0
    omega
  have given_3 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have given_4 : (0 - a - zz - 4*sc) ≤ (10:ℤ) := by
    clear * - h26
    omega
  have given_5 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_6 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_7 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_8 : (loss - cost - k) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_9 : (g1 + sc - R - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_10 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_11 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_12 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_13 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_14 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_15 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_16 : (g - R - P - pb) ≤ (1:ℤ) := by
    clear * - h18
    omega
  have given_17 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_19 : (zz) ≤ (1:ℤ) := by
    clear * - h16
    omega
  have given_20 : (0 - zz) ≤ (-1:ℤ) := by
    clear * - h16
    omega
  have given_21 : (pb - (((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have given_23 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_24 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_25 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_26 : (th + loss - 2*m) ≤ (2:ℤ) := by
    clear * - h10
    omega
  have given_27 : (2*ep - k) ≤ (2:ℤ) := by
    clear * - h9
    omega
  have given_28 : (ep - ((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_29 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_30 : (m - 2*th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_31 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_32 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_33 : (0 - h) ≤ (1:ℤ) := by
    clear * - h3
    omega
  have given_34 : (g1 - charge) ≤ (16:ℤ) := by
    clear * - h1
    omega
  have given_35 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_36 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-145:ℤ) := by
    clear * - failed_goal
    omega
  have given_38 : (ep + h + 2*(((th - ep - h - 1) + 1) / 2) - th) ≤ (0:ℤ) := by
    clear * - ep
    omega
  have given_41 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : (sc) < (-1:ℤ) := by
    linarith only [given_30, given_7, given_25, given_9, given_5, given_21, given_34, given_38, given_12, given_17, given_33, given_35, given_23, given_26, given_36, given_41, given_14, given_19, given_16, given_29, given_31, given_15]
  have cut_0 : (sc) ≤ (-2:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (pb) < (2:ℤ) := by
    linarith only [given_7, given_38, given_10, given_27, given_21, given_29, given_26, given_17, given_34, given_23, given_36, given_35, given_33, given_41, given_15, given_31, given_19, given_12, given_6, given_16, given_25, given_13]
  have cut_1 : (pb) ≤ (1:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (0 - (g1 / 16)) < (1:ℤ) := by
    linarith only [given_23, given_38, given_19, given_7, given_25, given_26, given_31, given_33, given_1, given_15, given_16, given_12, given_30, given_36, given_29, given_41, given_35, given_21, given_2, given_14, given_5, given_17, given_4, given_9]
  have cut_2 : (0 - (g1 / 16)) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (0 - sc) < (6:ℤ) := by
    linarith only [given_33, given_19, given_16, given_9, given_17, given_26, given_14, given_27, given_41, given_38, given_36, given_12, given_21, given_5, given_1, given_35, given_31, given_4, given_29, given_23, given_34, given_7]
  have cut_3 : (0 - sc) ≤ (5:ℤ) := by
    clear * - cut_3_strict
    omega
  have cut_4_strict : (8*sc + 20*x + 3*charge - 12*cost) < (-72:ℤ) := by
    linarith only [given_36]
  have cut_4 : (8*sc + 20*x + 3*charge - 12*cost) ≤ (-73:ℤ) := by
    clear * - cut_4_strict
    omega
  have cut_5_strict : (k - 2*ep) < (0:ℤ) := by
    linarith only [given_34, given_6, given_12, given_26, given_19, given_21, given_33, given_17, given_38, given_7, given_31, given_15, given_23, given_16, given_30, given_35, given_29, given_13, given_25, given_36, given_41, given_10]
  have cut_5 : (k - 2*ep) ≤ (-1:ℤ) := by
    clear * - cut_5_strict
    omega
  have cut_6_strict : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) < (-6:ℤ) := by
    linarith only [given_36, given_2, given_34]
  have cut_6 : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) ≤ (-7:ℤ) := by
    clear * - cut_6_strict
    omega
  have cut_7_strict : (e2 - a - R - 2*sc - o - g) < (6:ℤ) := by
    linarith only [given_24, given_4, given_31, given_30, given_0]
  have cut_7 : (e2 - a - R - 2*sc - o - g) ≤ (5:ℤ) := by
    clear * - cut_7_strict
    omega
  have cut_8_strict : (a + R + 2*sc + o + g + ((m + 1) / 2) - th - e2) < (-2:ℤ) := by
    linarith only [given_33, given_12, given_35, given_29, given_27, given_1, given_7, given_26, given_31, given_17, given_34, given_38, given_16, given_5, given_19, given_9, given_14, given_30, given_15, given_25, given_23, given_21, given_36]
  have cut_8 : (a + R + 2*sc + o + g + ((m + 1) / 2) - th - e2) ≤ (-3:ℤ) := by
    clear * - cut_8_strict
    omega
  have cut_9_strict : (th + e2 - a - R - 2*sc - o - g - ((m + 1) / 2)) < (6:ℤ) := by
    linarith only [given_4, given_31, given_0, given_24, given_41]
  have cut_9 : (th + e2 - a - R - 2*sc - o - g - ((m + 1) / 2)) ≤ (5:ℤ) := by
    clear * - cut_9_strict
    omega
  have cut_10_strict : ((g1 / 16)) < (2:ℤ) := by
    linarith only [given_25, given_3, given_29, given_5, given_12, given_9, given_41, given_15, given_17, given_7, given_16, given_31, given_1, given_26, given_21, cut_7, given_19, cut_6, given_14, given_23, given_33, given_27, given_38]
  have cut_10 : ((g1 / 16)) ≤ (1:ℤ) := by
    clear * - cut_10_strict
    omega
  have cut_11_strict : (0 - a) < (3:ℤ) := by
    linarith only [given_19, cut_4, given_5, given_7, given_1, given_26, given_35, cut_0, given_12, given_31, given_15, given_23, given_25, given_14, cut_7, given_34, given_9]
  have cut_11 : (0 - a) ≤ (2:ℤ) := by
    clear * - cut_11_strict
    omega
  have cut_12_strict : (0 - R) < (12:ℤ) := by
    linarith only [given_12, given_38, given_3, given_33, given_9, given_23, given_31, given_29, given_41, given_26, given_21, given_7, cut_7, given_5, given_27, given_17, given_14, given_19, cut_3, given_1, given_16, cut_6]
  have cut_12 : (0 - R) ≤ (11:ℤ) := by
    clear * - cut_12_strict
    omega
  have cut_13_strict : (0 - cost) < (-3:ℤ) := by
    linarith only [given_13, given_31, cut_2, given_3, given_19, given_1, given_4, given_26, given_30, given_25, given_12, given_36, given_23, given_35, given_7, given_15, given_6, given_9]
  have cut_13 : (0 - cost) ≤ (-4:ℤ) := by
    clear * - cut_13_strict
    omega
  have cut_14_strict : (0 - x) < (1:ℤ) := by
    linarith only [cut_2, given_5, given_26, given_7, given_15, given_3, given_1, given_31, given_4, given_12, given_25, given_14, given_9, given_36, given_30, given_23, given_19, given_35]
  have cut_14 : (0 - x) ≤ (0:ℤ) := by
    clear * - cut_14_strict
    omega
  have cut_15_strict : (0 - a - zz - 4*sc) < (10:ℤ) := by
    linarith only [given_3, given_10, given_6, given_29, given_1, given_7, given_19, given_32, given_25, given_27, given_35, given_15, given_26, cut_7, given_12, given_13, cut_4, cut_9, cut_6, given_23]
  have cut_15 : (0 - a - zz - 4*sc) ≤ (9:ℤ) := by
    clear * - cut_15_strict
    omega
  have cut_16_strict : (zz + 2*sc + loss + fw + e2 - m - R) < (-1:ℤ) := by
    linarith only [given_28, given_38, given_31, given_14, given_30, given_17, given_0, given_24, given_5, cut_8, given_9, given_26, given_33, given_21, given_16, cut_5]
  have cut_16 : (zz + 2*sc + loss + fw + e2 - m - R) ≤ (-2:ℤ) := by
    clear * - cut_16_strict
    omega
  have cut_17_strict : (th) < (13:ℤ) := by
    linarith only [given_36, given_5, given_26, given_35, given_41, cut_10, given_31, cut_1, given_12, given_29, given_19, given_23, given_14, given_7, given_2, given_17, given_27, given_10, given_16]
  have cut_17 : (th) ≤ (12:ℤ) := by
    clear * - cut_17_strict
    omega
  have cut_18_strict : (cost) < (16:ℤ) := by
    linarith only [given_24, given_29, given_14, given_41, given_27, given_17, given_33, given_1, cut_12, given_26, given_20, given_31, given_21, given_2, given_7, cut_15, given_16, cut_10, given_38, given_5, given_9]
  have cut_18 : (cost) ≤ (15:ℤ) := by
    clear * - cut_18_strict
    omega
  have cut_19_strict : (0 - th) < (0:ℤ) := by
    linarith only [given_14, given_7, given_9, given_26, cut_15, given_24, given_5, given_1, cut_2, given_11, given_3, given_30, cut_14, cut_13]
  have cut_19 : (0 - th) ≤ (-1:ℤ) := by
    clear * - cut_19_strict
    omega
  have cut_20_strict : (0 - ep) < (0:ℤ) := by
    linarith only [given_14, given_30, given_36, given_1, given_3, given_7, given_26, given_41, cut_14, given_11, given_35, cut_2, cut_15, given_24, given_9, given_19, given_5, given_29]
  have cut_20 : (0 - ep) ≤ (-1:ℤ) := by
    clear * - cut_20_strict
    omega
  have cut_21_strict : (k) < (22:ℤ) := by
    linarith only [given_30, given_17, given_38, given_7, given_10, cut_10, given_16, given_14, given_41, given_12, cut_18, given_2, given_26, cut_6, given_31, given_29, given_21, given_19, given_5, given_33, given_23]
  have cut_21 : (k) ≤ (21:ℤ) := by
    clear * - cut_21_strict
    omega
  have cut_22_strict : (ep) < (12:ℤ) := by
    linarith only [given_35, given_7, given_10, cut_10, given_33, given_12, given_14, given_21, given_27, given_38, given_17, given_5, given_16, given_19, given_2, given_23, given_31, given_36, cut_18]
  have cut_22 : (ep) ≤ (11:ℤ) := by
    clear * - cut_22_strict
    omega
  have cut_23_strict : (0 - (g1 / 16)) < (0:ℤ) := by
    linarith only [cut_1, given_2, given_14, given_16, given_17, given_9, given_12, given_27, given_7, given_1, given_31, cut_15, given_36, given_35, cut_20, given_19, cut_19, given_5, given_26]
  have cut_23 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
    clear * - cut_23_strict
    omega
  have cut_24_strict : (cost) < (15:ℤ) := by
    linarith only [given_16, given_17, given_31, given_5, given_7, cut_22, given_1, given_29, given_26, given_24, given_38, cut_15, given_9, given_14, given_21, given_33, given_41, given_30]
  have cut_24 : (cost) ≤ (14:ℤ) := by
    clear * - cut_24_strict
    omega
  have cut_25_strict : (k) < (21:ℤ) := by
    linarith only [given_30, given_41, given_10, given_13, given_26, given_7, given_19, cut_22, given_12, cut_10, cut_16, given_6, given_2, given_29, cut_6, given_23]
  have cut_25 : (k) ≤ (20:ℤ) := by
    clear * - cut_25_strict
    omega
  have cut_26_strict : (0 - R) < (9:ℤ) := by
    linarith only [given_9, given_29, given_41, given_7, given_13, cut_21, given_23, cut_15, given_35, given_26, given_19, cut_23, given_36, cut_22, given_6, given_3, given_12, given_1]
  have cut_26 : (0 - R) ≤ (8:ℤ) := by
    clear * - cut_26_strict
    omega
  have cut_27_strict : (0 - sc) < (4:ℤ) := by
    linarith only [given_7, given_1, given_41, given_13, given_6, given_3, given_35, given_12, cut_21, given_26, cut_15, given_36, given_23, cut_22, given_9, given_19, cut_23, given_29]
  have cut_27 : (0 - sc) ≤ (3:ℤ) := by
    clear * - cut_27_strict
    omega
  have cut_28_strict : (0 - x) < (-4:ℤ) := by
    linarith only [given_6, given_25, given_1, cut_23, given_19, given_31, given_23, cut_11, given_30, given_15, given_13, given_12, given_3, given_26]
  have cut_28 : (0 - x) ≤ (-5:ℤ) := by
    clear * - cut_28_strict
    omega
  have cut_29_strict : (sc) < (-2:ℤ) := by
    linarith only [cut_25, given_14, given_35, given_24, given_7, given_11, given_9, given_20, given_5, given_36, cut_28]
  have cut_29 : (sc) ≤ (-3:ℤ) := by
    clear * - cut_29_strict
    omega
  have cut_30_strict : (x) < (6:ℤ) := by
    linarith only [given_36, given_9, cut_26, cut_27, cut_10, given_14, given_35, given_5, given_2, given_24, given_11, given_7, given_20]
  have cut_30 : (x) ≤ (5:ℤ) := by
    clear * - cut_30_strict
    omega
  linarith only [given_26, cut_17, cut_15, given_3, given_1, cut_24, given_13, given_6, given_10, given_23, given_12, given_19, cut_23, given_8, cut_29, cut_30]

private theorem term_two_small_cut_22 (o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise20 : ((th - m - 1 - a) = (2 * R)))
    (branch0 : (¬((g1 % 16) ≠ 0)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h25 : (loss = (-(o + (2 * fw)))))
    (h24 : (cost = (loss - k)))
    (h23 : (sc = ((k + R) - g1)))
    (h22 : (x = (e2 + wp)))
    (h21 : (fw = (wp + (R - g1))))
    (h20 : (wp ≥ (g + zd)))
    (h18 : (P ≥ (g - 1 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h14 : (pb = ((0 + 1) / 2)))
    (h13 : (o = ((2 * e2) + zz)))
    (h12 : (zd ≥ 0))
    (h10 : (loss ≤ (((2 * m) - th) + 2)))
    (h9 : (k ≥ ((2 * ep) - 2)))
    (h8 : (ep = ((m + 1) / 2)))
    (h7 : (m ≤ (2 * th)))
    (h5 : (th = (o + (2 * g))))
    (h1 : (charge ≥ (g1 - 16)))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 144)) := by
  by_contra failed_goal
  have given_0 : (th - m - a - 2*R) ≤ (1:ℤ) := by
    clear * - premise20
    omega
  have given_1 : (m + a + 2*R - th) ≤ (-1:ℤ) := by
    clear * - premise20
    omega
  have given_2 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by
    clear * - branch0
    omega
  have given_3 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have given_4 : (0 - a - zz - 4*sc) ≤ (10:ℤ) := by
    clear * - h26
    omega
  have given_5 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_6 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_7 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_8 : (loss - cost - k) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_9 : (g1 + sc - R - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_10 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_11 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_12 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_13 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_14 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_15 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_16 : (g - R - P - pb) ≤ (1:ℤ) := by
    clear * - h18
    omega
  have given_17 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_18 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_19 : (zz) ≤ (1:ℤ) := by
    clear * - h16
    omega
  have given_20 : (0 - zz) ≤ (-1:ℤ) := by
    clear * - h16
    omega
  have given_21 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have given_22 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have given_23 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_24 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_25 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_26 : (th + loss - 2*m) ≤ (2:ℤ) := by
    clear * - h10
    omega
  have given_27 : (2*ep - k) ≤ (2:ℤ) := by
    clear * - h9
    omega
  have given_29 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_30 : (m - 2*th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_31 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_32 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_33 : (g1 - charge) ≤ (16:ℤ) := by
    clear * - h1
    omega
  have given_34 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_35 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-145:ℤ) := by
    clear * - failed_goal
    omega
  have given_37 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
    clear * - failed_goal
    omega
  have given_38 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - failed_goal
    omega
  have given_40 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : (sc) < (-1:ℤ) := by
    linarith only [given_15, given_35, given_7, given_26, given_19, given_34, given_16, given_33, given_9, given_23, given_17, given_25, given_30, given_37, given_31, given_21, given_12, given_5, given_14]
  have cut_0 : (sc) ≤ (-2:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (pb) < (1:ℤ) := by
    linarith only [given_21, given_37]
  have cut_1 : (pb) ≤ (0:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (((0 + 1) / 2)) < (1:ℤ) := by
    linarith only [given_37]
  have cut_2 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (0 - (g1 / 16)) < (1:ℤ) := by
    linarith only [given_37, given_7, given_15, given_12, given_5, given_9, given_19, given_1, given_30, given_16, given_21, given_25, given_2, given_14, given_35, given_26, given_31, given_17, given_34, given_4, given_23]
  have cut_3 : (0 - (g1 / 16)) ≤ (0:ℤ) := by
    clear * - cut_3_strict
    omega
  have cut_4_strict : (0 - sc) < (6:ℤ) := by
    linarith only [given_1, given_7, given_16, given_31, given_23, given_26, given_34, given_14, given_5, given_12, given_19, given_21, given_33, given_9, given_17, given_35, given_37, given_30, given_4]
  have cut_4 : (0 - sc) ≤ (5:ℤ) := by
    clear * - cut_4_strict
    omega
  have cut_5_strict : (2*th - m) < (3:ℤ) := by
    linarith only [given_6, given_7, given_33, given_15, given_31, given_10, given_25, given_26, given_19, given_21, given_34, given_12, given_17, given_40, given_16, given_35, given_13, given_29, given_23, given_27, given_37]
  have cut_5 : (2*th - m) ≤ (2:ℤ) := by
    clear * - cut_5_strict
    omega
  have cut_6_strict : (8*sc + 20*x + 3*charge - 12*cost) < (-72:ℤ) := by
    linarith only [given_35]
  have cut_6 : (8*sc + 20*x + 3*charge - 12*cost) ≤ (-73:ℤ) := by
    clear * - cut_6_strict
    omega
  have cut_7_strict : (th + loss + fw + e2 - m - a - R - 2*sc - ((m + 1) / 2)) < (7:ℤ) := by
    linarith only [given_40, given_24, given_4, given_0, given_5, given_26]
  have cut_7 : (th + loss + fw + e2 - m - a - R - 2*sc - ((m + 1) / 2)) ≤ (6:ℤ) := by
    clear * - cut_7_strict
    omega
  have cut_8_strict : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) < (-6:ℤ) := by
    linarith only [given_35, given_2, given_33]
  have cut_8 : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) ≤ (-7:ℤ) := by
    clear * - cut_8_strict
    omega
  have cut_9_strict : ((g1 / 16)) < (2:ℤ) := by
    linarith only [given_31, given_16, given_9, given_19, given_7, given_25, given_26, given_5, given_3, given_15, given_1, given_30, given_21, given_17, cut_2, given_35, given_33, given_14, given_12, given_23, given_4]
  have cut_9 : ((g1 / 16)) ≤ (1:ℤ) := by
    clear * - cut_9_strict
    omega
  have cut_10_strict : (0 - R) < (10:ℤ) := by
    linarith only [given_16, given_3, given_1, cut_1, given_31, given_12, given_7, cut_8, cut_7, given_29, given_26, given_27, given_17, given_19, given_5, cut_4, given_9, given_14, given_23, given_30]
  have cut_10 : (0 - R) ≤ (9:ℤ) := by
    clear * - cut_10_strict
    omega
  have cut_11_strict : (0 - sc) < (5:ℤ) := by
    linarith only [given_26, given_12, given_1, given_14, given_29, given_31, cut_2, given_19, given_33, given_21, given_16, given_27, cut_7, given_30, given_34, given_7, cut_6, given_6, given_17, given_23, given_9]
  have cut_11 : (0 - sc) ≤ (4:ℤ) := by
    clear * - cut_11_strict
    omega
  have cut_12_strict : (0 - cost) < (-3:ℤ) := by
    linarith only [given_7, given_31, given_9, given_4, given_25, given_34, given_12, given_13, given_1, given_15, given_19, given_30, given_26, given_6, given_35, given_3, given_23, cut_3]
  have cut_12 : (0 - cost) ≤ (-4:ℤ) := by
    clear * - cut_12_strict
    omega
  have cut_13_strict : (2*m - th - loss) < (0:ℤ) := by
    linarith only [given_19, given_12, given_7, given_17, given_40, given_10, given_29, given_35, given_21, given_31, given_27, given_30, given_33, given_16, given_15, given_23, given_25, cut_2, given_6, given_34, given_13]
  have cut_13 : (2*m - th - loss) ≤ (-1:ℤ) := by
    clear * - cut_13_strict
    omega
  have cut_14_strict : (R + P + pb - g) < (1:ℤ) := by
    linarith only [given_26, given_31, given_9, cut_1, given_17, given_1, given_19, given_30, given_12, given_14, given_33, given_4, given_35, given_7, cut_0, given_5, given_23, given_34]
  have cut_14 : (R + P + pb - g) ≤ (0:ℤ) := by
    clear * - cut_14_strict
    omega
  have cut_15_strict : (e2 - a - R - 2*sc - o - g) < (6:ℤ) := by
    linarith only [given_24, given_4, given_30, given_31, given_0]
  have cut_15 : (e2 - a - R - 2*sc - o - g) ≤ (5:ℤ) := by
    clear * - cut_15_strict
    omega
  have cut_16_strict : (m) < (23:ℤ) := by
    linarith only [cut_8, given_14, cut_1, given_29, given_16, given_1, given_19, given_17, given_31, given_23, given_40, cut_15, given_9, given_7, given_27, given_2, cut_9, given_5, given_12, cut_10]
  have cut_16 : (m) ≤ (22:ℤ) := by
    clear * - cut_16_strict
    omega
  have cut_17_strict : (loss) < (36:ℤ) := by
    linarith only [given_30, cut_9, given_5, given_2, given_14, given_26, given_20, given_31, given_24, given_16, given_17, cut_10, cut_1]
  have cut_17 : (loss) ≤ (35:ℤ) := by
    clear * - cut_17_strict
    omega
  have cut_18_strict : (cost) < (15:ℤ) := by
    linarith only [given_2, given_4, given_9, cut_9, given_1, cut_1, given_5, given_17, given_20, given_30, given_16, given_14, cut_11, given_7, given_26, given_24, given_31]
  have cut_18 : (cost) ≤ (14:ℤ) := by
    clear * - cut_18_strict
    omega
  have cut_19_strict : (x) < (7:ℤ) := by
    linarith only [cut_10, given_7, given_14, given_9, given_34, given_11, given_20, given_35, cut_11, given_24, cut_9, given_2, given_5]
  have cut_19 : (x) ≤ (6:ℤ) := by
    clear * - cut_19_strict
    omega
  have cut_20_strict : (0 - (g1 / 16)) < (0:ℤ) := by
    linarith only [given_24, given_2, given_26, given_7, given_35, given_19, given_1, given_5, given_12, given_14, given_16, given_9, given_31, given_17, cut_1, given_34, given_30, given_4, cut_12]
  have cut_20 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
    clear * - cut_20_strict
    omega
  have cut_21_strict : (k) < (21:ℤ) := by
    linarith only [cut_2, given_12, given_10, given_17, given_31, given_34, given_23, given_16, given_35, given_30, given_2, cut_17, given_7, given_5, given_19, given_21, given_26, cut_9, given_14]
  have cut_21 : (k) ≤ (20:ℤ) := by
    clear * - cut_21_strict
    omega
  have cut_22_strict : (0 - R) < (8:ℤ) := by
    linarith only [cut_18, given_13, given_34, given_8, cut_17, given_23, given_6, given_35, given_10, given_19, cut_20, given_12, given_3]
  have cut_22 : (0 - R) ≤ (7:ℤ) := by
    clear * - cut_22_strict
    omega
  have cut_23_strict : (0 - sc) < (4:ℤ) := by
    linarith only [given_6, given_13, given_12, cut_20, given_23, given_3, given_26, cut_19, given_1, cut_16, given_4, given_19]
  have cut_23 : (0 - sc) ≤ (3:ℤ) := by
    clear * - cut_23_strict
    omega
  have cut_24_strict : (0 - x) < (-4:ℤ) := by
    linarith only [given_19, given_31, given_23, cut_20, given_3, given_25, given_18, given_15, given_12, given_22, given_38, given_30, given_26, given_6, cut_14, given_13]
  have cut_24 : (0 - x) ≤ (-5:ℤ) := by
    clear * - cut_24_strict
    omega
  have cut_25_strict : (0 - a - zz - 4*sc) < (10:ℤ) := by
    linarith only [given_10, given_6, given_7, cut_15, cut_20, given_13, given_3, given_1, given_25, cut_8, given_15, cut_13, given_29, given_12, given_32, given_23, given_19, cut_7, given_27]
  have cut_25 : (0 - a - zz - 4*sc) ≤ (9:ℤ) := by
    clear * - cut_25_strict
    omega
  have cut_26_strict : (th) < (12:ℤ) := by
    linarith only [given_21, given_5, given_2, given_35, cut_22, given_20, given_31, given_12, given_17, given_10, given_16, given_14, given_24, given_27, given_29, given_34, given_7, cut_2, cut_9, given_40, cut_5]
  have cut_26 : (th) ≤ (11:ℤ) := by
    clear * - cut_26_strict
    omega
  have cut_27_strict : (sc) < (-2:ℤ) := by
    linarith only [given_34, given_5, given_35, cut_24, given_24, given_11, given_7, given_14, given_20, given_9, cut_21]
  have cut_27 : (sc) ≤ (-3:ℤ) := by
    clear * - cut_27_strict
    omega
  have cut_28_strict : (x) < (6:ℤ) := by
    linarith only [cut_23, given_7, given_5, given_20, given_35, given_9, cut_9, given_11, cut_22, given_34, given_2, given_14, given_24]
  have cut_28 : (x) ≤ (5:ℤ) := by
    clear * - cut_28_strict
    omega
  have cut_29_strict : (zd) < (1:ℤ) := by
    linarith only [given_12, given_7, cut_9, given_26, given_30, given_9, cut_23, given_19, given_23, given_34, cut_22, given_15, given_5, given_35, given_31, given_14, given_2]
  have cut_29 : (zd) ≤ (0:ℤ) := by
    clear * - cut_29_strict
    omega
  have cut_30_strict : (wp - g - zd) < (1:ℤ) := by
    linarith only [cut_22, given_31, given_5, given_14, cut_23, given_35, given_30, given_34, cut_9, given_9, given_23, given_2, given_19, given_26, given_7, given_12, given_25]
  have cut_30 : (wp - g - zd) ≤ (0:ℤ) := by
    clear * - cut_30_strict
    omega
  linarith only [cut_26, cut_30, given_19, given_1, given_17, cut_27, cut_29, given_26, given_12, given_13, given_6, cut_1, given_16, given_23, cut_25, cut_28, cut_20, given_3]

private theorem term_two_small_cut_29 (o g a h yy m k P loss R th ep pb g1 zz e2 wp yd fw x sc cost charge : ℤ)
    (branch20 : (¬(ep > (th - m))))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h25 : (loss = (-(o + (2 * fw)))))
    (h24 : (cost = (loss - k)))
    (h23 : (sc = ((k + R) - g1)))
    (h22 : (x = (e2 + wp)))
    (h21 : (fw = (wp + (R - g1))))
    (h20 : (wp ≥ (g1 + yd)))
    (h19 : (yd ≥ 0))
    (h18 : (P ≥ (g - 1 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h14 : (pb = (((th - ep - h - 1) + 1) / 2)))
    (h13 : (o = ((2 * e2) + zz)))
    (h11 : ((yy = 0) ∨ (yy = 1)))
    (h10 : (loss ≤ (((2 * m) - th) + 2)))
    (h9 : (k ≥ ((2 * ep) - 2)))
    (h8 : (ep = ((m + 1) / 2)))
    (h6 : (m ≥ 0))
    (h5 : (th = (o + (2 * g))))
    (h4 : ((a + h) = ((2 * o) + yy)))
    (h3 : (h ≥ -1))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 144)) := by
  by_contra failed_goal
  have shared_fact_0 : (ep + m - th) ≤ (0:ℤ) := by
    clear * - branch20
    omega
  have shared_fact_1 : (0 - a - zz - 4*sc) ≤ (10:ℤ) := by
    clear * - h26
    omega
  have shared_fact_2 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_3 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_4 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_5 : (sc + g1 - k - R) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_6 : (k + R - sc - g1) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_7 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (fw + g1 - R - wp) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_10 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_11 : (g1 + yd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have shared_fact_12 : (0 - yd) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_13 : (g - R - P - pb) ≤ (1:ℤ) := by
    clear * - h18
    omega
  have shared_fact_14 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_16 : (zz) ≤ (1:ℤ) := by
    clear * - h16
    omega
  have shared_fact_17 : (0 - zz) ≤ (-1:ℤ) := by
    clear * - h16
    omega
  have shared_fact_18 : (pb - (((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_19 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have shared_fact_20 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have shared_fact_21 : (th + loss - 2*m) ≤ (2:ℤ) := by
    clear * - h10
    omega
  have shared_fact_22 : (2*ep - k) ≤ (2:ℤ) := by
    clear * - h9
    omega
  have shared_fact_23 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have shared_fact_24 : (0 - m) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_25 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_26 : (a + h - 2*o - yy) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_27 : (2*o + yy - a - h) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_28 : (0 - h) ≤ (1:ℤ) := by
    clear * - h3
    omega
  have shared_fact_29 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_30 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-145:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_31 : (ep + h + 2*(((th - ep - h - 1) + 1) / 2) - th) ≤ (0:ℤ) := by
    clear * - ep
    omega
  have shared_fact_32 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have integer_choices : ((yy = 0)) ∨ ((yy = 1)) := by
    have original_choices_0 : ((yy = 0)) ∨ ((yy = 1)) := by
      clear * - h11
      first | exact h11 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_4 := shared_fact_4
    have given_6 := shared_fact_5
    have given_7 := shared_fact_6
    have given_8 := shared_fact_7
    have given_9 := shared_fact_8
    have given_10 := shared_fact_9
    have given_11 := shared_fact_10
    have given_12 := shared_fact_11
    have given_13 := shared_fact_12
    have given_14 := shared_fact_13
    have given_15 := shared_fact_14
    have given_16 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_17 := shared_fact_16
    have given_18 := shared_fact_17
    have given_19 := shared_fact_18
    have given_21 := shared_fact_19
    have given_22 := shared_fact_20
    have given_23 := shared_fact_21
    have given_24 := shared_fact_22
    have given_26 := shared_fact_23
    have given_27 := shared_fact_24
    have given_28 := shared_fact_25
    have given_30 := shared_fact_26
    have given_31 := shared_fact_27
    have given_32 := shared_fact_28
    have given_33 := shared_fact_29
    have given_34 := shared_fact_30
    have given_35 : (yy) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (0 - yy) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_31
    have given_40 := shared_fact_32
    have cut_0_strict : (loss) < (3:ℤ) := by
      linarith only [given_26, given_28, given_2, given_15, given_19, given_23, given_34, given_12, given_17, given_1, given_33, given_37, given_14, given_32, given_4, given_11, given_9, given_21, given_40, given_24, given_6, given_30, given_13, given_0, given_35]
    have cut_0 : (loss) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (k) < (0:ℤ) := by
      linarith only [given_15, given_23, given_17, given_30, given_32, given_34, given_2, given_6, given_19, given_4, given_33, given_11, given_37, given_27, given_26, given_12, given_21, given_14, given_28, given_1, given_40, given_0, given_13, given_35, given_9]
    have cut_1 : (k) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (g1) < (2:ℤ) := by
      linarith only [given_35, given_15, given_11, given_2, given_4, given_19, given_17, given_34, given_33, given_14, given_32, given_13, given_28, given_6, given_30, given_12, given_40, given_21, given_26, given_37, given_27, given_1, given_9]
    have cut_2 : (g1) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (yd) < (1:ℤ) := by
      linarith only [given_2, given_17, given_34, given_32, given_6, given_33, given_1, given_37, given_19, given_30, given_15, given_4, given_28, given_11, given_12, given_21, given_14, given_24, given_26, given_40, given_23, given_27, given_35, given_9, given_0]
    have cut_3 : (yd) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - sc) < (4:ℤ) := by
      linarith only [given_10, given_7, given_27, given_17, given_26, given_4, given_34, given_3, given_21, given_33, given_40, given_24, given_0, given_23, given_9]
    have cut_4 : (0 - sc) ≤ (3:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - g1) < (1:ℤ) := by
      linarith only [given_4, given_27, given_14, given_0, given_28, given_34, given_33, given_2, given_15, given_32, given_19, given_21, given_24, given_11, given_9, given_7, given_17, given_23, given_26, given_37, given_40]
    have cut_5 : (0 - g1) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - P) < (2:ℤ) := by
      linarith only [given_1, given_14, given_32, given_30, given_24, given_34, given_28, given_6, given_35, given_40, given_12, given_21, given_17, given_9, given_2, given_33, given_37, given_13, given_11, given_26, given_19, given_15, given_27, given_4]
    have cut_6 : (0 - P) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (wp - g1 - yd) < (1:ℤ) := by
      linarith only [given_33, given_27, given_28, given_24, given_26, given_17, given_40, given_32, given_4, given_21, given_11, given_35, given_0, given_23, given_14, given_13, given_6, given_2, given_1, given_30, given_37, given_15, given_9, given_34, given_19]
    have cut_7 : (wp - g1 - yd) ≤ (0:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (sc) < (0:ℤ) := by
      linarith only [given_33, cut_3, given_6, given_15, given_11, given_22, given_9, given_18, given_4, cut_7, given_34, cut_2, cut_6, given_2, cut_1]
    have cut_8 : (sc) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (x) < (0:ℤ) := by
      linarith only [given_4, given_18, cut_0, given_8, given_6, given_34, given_11, given_2, given_33, given_22, cut_4]
    have cut_9 : (x) ≤ (-1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (a + zz + 4*sc) < (-8:ℤ) := by
      linarith only [given_11, given_34, given_13, given_35, given_4, given_40, cut_5, given_12, given_6, given_33, given_26, given_2, given_9, given_14, given_21, given_30, given_37, given_27, given_28, given_19, given_32, given_15, given_17]
    have cut_10 : (a + zz + 4*sc) ≤ (-9:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (P) < (0:ℤ) := by
      linarith only [given_6, given_35, given_30, given_2, given_32, given_17, given_4, given_9, given_15, given_21, given_1, given_11, given_34, given_33, cut_9, cut_0]
    have cut_11 : (P) ≤ (-1:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - e2) < (3:ℤ) := by
      linarith only [cut_8, given_30, given_17, given_1, given_21, given_35, given_32]
    have cut_12 : (0 - e2) ≤ (2:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (0 - wp) < (0:ℤ) := by
      linarith only [given_26, given_7, given_36, given_40, given_13, given_28, cut_10, given_9, given_14, given_27, given_31, given_37, given_32, given_12, cut_9, given_15, given_19, given_24, given_18]
    have cut_13 : (0 - wp) ≤ (-1:ℤ) := by
      clear * - cut_13_strict
      omega
    linarith only [cut_13, cut_11, given_16, cut_12]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_4 := shared_fact_4
    have given_6 := shared_fact_5
    have given_7 := shared_fact_6
    have given_8 := shared_fact_7
    have given_9 := shared_fact_8
    have given_10 := shared_fact_9
    have given_11 := shared_fact_10
    have given_12 := shared_fact_11
    have given_13 := shared_fact_12
    have given_14 := shared_fact_13
    have given_15 := shared_fact_14
    have given_17 := shared_fact_16
    have given_18 := shared_fact_17
    have given_19 := shared_fact_18
    have given_21 := shared_fact_19
    have given_22 := shared_fact_20
    have given_23 := shared_fact_21
    have given_24 := shared_fact_22
    have given_26 := shared_fact_23
    have given_27 := shared_fact_24
    have given_28 := shared_fact_25
    have given_30 := shared_fact_26
    have given_31 := shared_fact_27
    have given_32 := shared_fact_28
    have given_33 := shared_fact_29
    have given_34 := shared_fact_30
    have given_35 : (yy) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (0 - yy) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_31
    have given_40 := shared_fact_32
    have cut_0_strict : (loss) < (3:ℤ) := by
      linarith only [given_23, given_30, given_4, given_15, given_17, given_37, given_28, given_2, given_12, given_19, given_34, given_32, given_11, given_33, given_21, given_40, given_6, given_14, given_26, given_13, given_0, given_24, given_9, given_1, given_35]
    have cut_0 : (loss) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (k) < (0:ℤ) := by
      linarith only [given_23, given_30, given_14, given_9, given_17, given_37, given_19, given_11, given_2, given_34, given_28, given_4, given_12, given_27, given_33, given_6, given_26, given_1, given_0, given_15, given_32, given_13, given_21, given_40, given_35]
    have cut_1 : (k) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (g1) < (2:ℤ) := by
      linarith only [given_14, given_27, given_19, given_2, given_9, given_35, given_13, given_28, given_26, given_21, given_6, given_15, given_1, given_30, given_12, given_4, given_33, given_40, given_11, given_17, given_32, given_37, given_34]
    have cut_2 : (g1) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - sc) < (4:ℤ) := by
      linarith only [given_33, given_27, given_23, given_4, given_10, given_7, given_9, given_24, given_17, given_26, given_21, given_40, given_0, given_34, given_3]
    have cut_3 : (0 - sc) ≤ (3:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - loss) < (2:ℤ) := by
      linarith only [given_6, given_17, given_4, given_14, given_27, given_35, given_34, given_12, given_30, given_2, given_40, given_24, given_15, given_37, given_13, given_21, given_33, given_26, given_1, given_28, given_9, given_32, given_11, given_19]
    have cut_4 : (0 - loss) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - g1) < (1:ℤ) := by
      linarith only [given_7, given_33, given_17, given_28, given_26, given_15, given_9, given_0, given_27, given_21, given_34, given_2, given_11, given_14, given_37, given_23, given_24, given_19, given_40, given_32, given_4]
    have cut_5 : (0 - g1) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (k - 2*ep) < (0:ℤ) := by
      linarith only [given_23, given_27, given_11, given_6, given_15, given_4, given_28, given_32, given_34, given_13, given_37, given_35, given_14, given_19, given_26, given_30, given_33, given_40, given_9, given_0, given_1, given_21, given_2, given_12, given_17]
    have cut_6 : (k - 2*ep) ≤ (-1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (x) < (0:ℤ) := by
      linarith only [given_6, given_11, given_18, given_2, given_34, cut_3, cut_0, given_8, given_4, given_22, given_33]
    have cut_7 : (x) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (yd) < (1:ℤ) := by
      linarith only [given_17, given_30, cut_4, given_9, given_4, given_2, given_1, given_34, given_19, given_33, cut_6, given_32, given_14, given_21, given_15, given_37, given_11, cut_5, given_35, given_12, given_28, given_6]
    have cut_8 : (yd) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (0 - P) < (2:ℤ) := by
      linarith only [given_12, given_11, given_2, given_17, given_14, given_4, given_33, given_40, cut_2, given_21, given_26, given_37, given_9, given_27, given_13, given_15, given_19, given_7, given_28, given_32, given_34, given_24]
    have cut_9 : (0 - P) ≤ (1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (a + zz + 4*sc) < (-7:ℤ) := by
      linarith only [given_30, given_33, given_17, cut_5, given_15, given_34, given_37, given_26, given_27, given_4, given_14, given_21, given_13, given_35, given_11, given_40, given_2, given_9, given_28, given_12, given_6, given_32, given_19]
    have cut_10 : (a + zz + 4*sc) ≤ (-8:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (wp - g1 - yd) < (1:ℤ) := by
      linarith only [given_14, given_37, cut_6, given_11, given_34, given_15, given_2, given_9, given_1, cut_5, cut_4, given_28, given_6, given_17, given_13, given_21, given_35, given_33, given_32, given_19, given_30, given_4]
    have cut_11 : (wp - g1 - yd) ≤ (0:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (sc) < (0:ℤ) := by
      linarith only [given_18, given_22, cut_8, cut_9, given_15, given_6, cut_11, cut_2, given_9, given_2, cut_1, given_33, given_34, given_11, given_4]
    have cut_12 : (sc) ≤ (-1:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (cost) < (4:ℤ) := by
      linarith only [given_6, given_28, given_14, given_4, given_2, given_1, given_27, given_32, given_13, cut_7, given_37, given_15, given_26, given_40, given_9, given_17, given_12, given_30, given_35, given_11, given_19]
    have cut_13 : (cost) ≤ (3:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - wp) < (0:ℤ) := by
      linarith only [given_18, given_26, given_37, cut_10, given_7, given_14, given_31, given_27, given_15, given_36, given_28, given_32, given_24, given_12, given_13, given_19, given_9, given_40, cut_7]
    have cut_14 : (0 - wp) ≤ (-1:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (x) < (-1:ℤ) := by
      linarith only [given_35, given_34, given_32, cut_13, given_1, given_9, given_33, cut_14, given_30, given_17, given_21]
    have cut_15 : (x) ≤ (-2:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (0 - x) < (2:ℤ) := by
      linarith only [given_17, cut_12, given_21, given_30, given_32, given_9, given_35, given_1, cut_14]
    have cut_16 : (0 - x) ≤ (1:ℤ) := by
      clear * - cut_16_strict
      omega
    linarith only [cut_16, cut_15]

theorem term_two_small (o g a h yy m k P loss R th ep pb g1 zz e2 wp zd yd fw x sc cost charge : ℤ)
    (h0 : (charge ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h2 : (((g1 % 16) ≠ 0) → (charge ≥ (g1 - 8))))
    (h3 : (h ≥ -1))
    (h4 : ((a + h) = ((2 * o) + yy)))
    (h5 : (th = (o + (2 * g))))
    (h6 : (m ≥ 0))
    (h7 : (m ≤ (2 * th)))
    (h8 : (ep = ((m + 1) / 2)))
    (h9 : (k ≥ ((2 * ep) - 2)))
    (h10 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h11 : ((yy = 0) ∨ (yy = 1)))
    (h12 : (zd ≥ 0))
    (h13 : (o = ((2 * e2) + zz)))
    (h14 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h15 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h16 : (zz = (if (g1 > 0) then 1 else 0)))
    (h17 : (P = (e2 + (2 * wp))))
    (h18 : (P ≥ (g - 1 - R - pb)))
    (h19 : (yd ≥ 0))
    (h20 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h21 : (fw = (wp + (R - g1))))
    (h22 : (x = (e2 + wp)))
    (h23 : (sc = ((k + R) - g1)))
    (h24 : (cost = (loss - k)))
    (h25 : (loss = (-(o + (2 * fw)))))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 1))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 144)) := by
  by_cases branch0 : ((g1 % 16) ≠ 0)
  · have premise0 := h2 branch0
    clear h2
    by_cases branch1 : (ep > (th - m))
    · have premise1 := h15 branch1
      clear h15
      by_cases branch2 : (g1 > 0)
      · rw [if_pos branch2] at h16
        by_cases branch3 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch3] at h10
          by_cases branch4 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch4] at h14
            by_cases branch5 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch5] at h20
              clear * - premise1 premise0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h3 h0
              exact term_two_small_cut_0 o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise1 premise0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h3 h0
            · rw [min_eq_right (le_of_not_ge branch5)] at h20
              clear * - branch2 premise1 h26 h25 h24 h22 h21 h20 h19 h16 h13 h11 h10 h9 h8 h7 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h14
            by_cases branch6 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch6] at h20
              clear * - premise1 premise0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h0
              exact term_two_small_cut_2 o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise1 premise0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h0
            · rw [min_eq_right (le_of_not_ge branch6)] at h20
              clear * - branch2 premise1 h26 h25 h24 h22 h21 h20 h19 h16 h13 h11 h10 h9 h8 h7 h4 h3 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h10
          clear * - branch3 branch1 h8 h7
          omega
      · rw [if_neg branch2] at h16
        by_cases branch7 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch7] at h10
          by_cases branch8 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch8] at h14
            clear * - branch2 branch1 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h5 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch8)] at h14
            clear * - branch2 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch7)] at h10
          clear * - branch7 branch1 h8 h7
          omega
    · clear h15
      by_cases branch9 : (g1 > 0)
      · rw [if_pos branch9] at h16
        by_cases branch10 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch10] at h10
          by_cases branch11 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch11] at h14
            by_cases branch12 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch12] at h20
              clear * - branch10 branch1 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch12)] at h20
              clear * - h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h10 h9 h8 h7 h6 h5 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch11)] at h14
            by_cases branch13 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch13] at h20
              clear * - branch10 branch1 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch13)] at h20
              clear * - branch11 branch9 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h8 h7 h6 h5 h4 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch10)] at h10
          by_cases branch14 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch14] at h14
            by_cases branch15 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch15] at h20
              clear * - branch10 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h6 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch15)] at h20
              clear * - h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h10 h9 h8 h6 h5 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch14)] at h14
            by_cases branch16 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch16] at h20
              clear * - branch10 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h6 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch16)] at h20
              clear * - branch10 branch9 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h6 h5 h4 h3 h0
              omega
      · rw [if_neg branch9] at h16
        by_cases branch17 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch17] at h10
          by_cases branch18 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch18] at h14
            clear * - branch9 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch18)] at h14
            clear * - branch9 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch17)] at h10
          by_cases branch19 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch19] at h14
            clear * - branch9 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h6 h5 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch19)] at h14
            clear * - branch9 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h0
            omega
  · clear h2
    by_cases branch20 : (ep > (th - m))
    · have premise20 := h15 branch20
      clear h15
      by_cases branch21 : (g1 > 0)
      · rw [if_pos branch21] at h16
        by_cases branch22 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch22] at h10
          by_cases branch23 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch23] at h14
            by_cases branch24 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch24] at h20
              clear * - premise20 branch0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h3 h1 h0
              exact term_two_small_cut_20 o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise20 branch0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h3 h1 h0
            · rw [min_eq_right (le_of_not_ge branch24)] at h20
              clear * - branch21 premise20 h26 h25 h24 h22 h21 h20 h19 h16 h13 h11 h10 h9 h8 h7 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch23)] at h14
            by_cases branch25 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch25] at h20
              clear * - premise20 branch0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h1 h0
              exact term_two_small_cut_22 o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise20 branch0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h16 h14 h13 h12 h10 h9 h8 h7 h5 h1 h0
            · rw [min_eq_right (le_of_not_ge branch25)] at h20
              clear * - branch21 premise20 h26 h25 h24 h22 h21 h20 h19 h16 h13 h11 h10 h9 h8 h7 h4 h3 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch22)] at h10
          clear * - branch22 branch20 h8 h7
          omega
      · rw [if_neg branch21] at h16
        by_cases branch26 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch26] at h10
          by_cases branch27 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch27] at h14
            clear * - branch21 branch20 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h5 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch27)] at h14
            clear * - branch21 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch26)] at h10
          clear * - branch26 branch20 h8 h7
          omega
    · clear h15
      by_cases branch28 : (g1 > 0)
      · rw [if_pos branch28] at h16
        by_cases branch29 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch29] at h10
          by_cases branch30 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch30] at h14
            by_cases branch31 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch31] at h20
              clear * - branch29 branch20 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch31)] at h20
              clear * - branch20 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h10 h9 h8 h6 h5 h4 h3 h0
              exact term_two_small_cut_29 o g a h yy m k P loss R th ep pb g1 zz e2 wp yd fw x sc cost charge branch20 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h10 h9 h8 h6 h5 h4 h3 h0
          · rw [max_eq_left (le_of_not_ge branch30)] at h14
            by_cases branch32 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch32] at h20
              clear * - branch29 branch20 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch32)] at h20
              clear * - branch30 branch28 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h8 h7 h6 h5 h4 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch29)] at h10
          by_cases branch33 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch33] at h14
            by_cases branch34 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch34] at h20
              clear * - branch29 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h6 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch34)] at h20
              clear * - branch28 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h8 h6 h5 h4 h3 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch33)] at h14
            by_cases branch35 : ((g + zd) ≤ (g1 + yd))
            · rw [min_eq_left branch35] at h20
              clear * - branch29 h25 h24 h23 h22 h21 h20 h16 h13 h12 h10 h9 h8 h6 h5 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch35)] at h20
              clear * - branch29 branch28 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h14 h13 h11 h6 h5 h4 h3 h0
              omega
      · rw [if_neg branch28] at h16
        by_cases branch36 : (0 ≤ ((2 * m) - th))
        · rw [max_eq_right branch36] at h10
          by_cases branch37 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch37] at h14
            clear * - branch28 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch37)] at h14
            clear * - branch28 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch36)] at h10
          by_cases branch38 : (0 ≤ (th - ep - h - 1))
          · rw [max_eq_right branch38] at h14
            clear * - branch28 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h6 h5 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch38)] at h14
            clear * - branch28 h25 h24 h23 h22 h21 h18 h17 h16 h14 h13 h10 h9 h8 h7 h6 h5 h0
            omega

theorem term_two_fourth_den (o a m k P loss R th ep g1 zz e2 wp zd kap fw x v sc en bn : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ -1))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 2)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h7 : (zd ≥ 0))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : (P = (e2 + (2 * wp))))
    (h10 : (P ≥ 0))
    (h11 : (k = (2 * kap)))
    (h12 : (fw = (wp + (R - g1))))
    (h13 : (x = (e2 + wp)))
    (h14 : (v = (kap - (2 * x))))
    (h15 : (sc = ((k + R) - g1)))
    (h16 : (en = (max 0 (g1 - (3 * x)))))
    (h17 : (bn = (max 0 (-v))))
    (h18 : (loss = (-(o + (2 * fw)))))
    (h19 : ((en - 2) > 0))
    : ((4 * (((en - 2) + 3) / 4)) ≤ (4 + ((4 * bn) + zd + a + (2 * (g1 - (3 * x))) + (2 * sc) + (-v)))) := by
  by_cases branch0 : (0 ≤ ((2 * m) - th))
  · rw [max_eq_right branch0] at h5
    by_cases branch1 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch1] at h16
      by_cases branch2 : (0 ≤ (-v))
      · rw [max_eq_right branch2] at h17
        clear * - branch2 h19 h18 h17 h16 h15 h14 h13 h12 h11 h8 h7 h6 h5 h4 h3 h2 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h17
        clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h8 h7 h6 h5 h4 h3 h2 h0
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h16
      clear * - h19 h16
      omega
  · rw [max_eq_left (le_of_not_ge branch0)] at h5
    by_cases branch3 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch3] at h16
      by_cases branch4 : (0 ≤ (-v))
      · rw [max_eq_right branch4] at h17
        clear * - branch4 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch4)] at h17
        clear * - branch4 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h1 h0
        omega
    · rw [max_eq_left (le_of_not_ge branch3)] at h16
      clear * - h19 h16
      omega

theorem term_two_fourth_num (o a h yy P g1 zz e2 wp yd x v sc en bn : ℤ)
    (h0 : (o ≥ -1))
    (h1 : (h ≥ -1))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : ((yy = 0) ∨ (yy = 1)))
    (h4 : ((zz = 0) ∨ (zz = 1)))
    (h5 : (o = ((2 * e2) + zz)))
    (h6 : (P = (e2 + (2 * wp))))
    (h7 : (P ≥ 0))
    (h8 : (yd ≥ 0))
    (h9 : (x = (e2 + wp)))
    (h10 : (en = (max 0 (g1 - (3 * x)))))
    (h11 : (bn = (max 0 (-v))))
    (h12 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h13 : ((en - 2) > 0))
    : ((4 * (((en - 2) + 3) / 4)) ≤ (4 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_cases branch0 : (0 ≤ (g1 - (3 * x)))
  · rw [max_eq_right branch0] at h10
    by_cases branch1 : (0 ≤ (-v))
    · rw [max_eq_right branch1] at h11
      clear * - branch1 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h11
      clear * - branch1 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      omega
  · rw [max_eq_left (le_of_not_ge branch0)] at h10
    clear * - h13 h10
    omega

theorem term_two_log_near_first (o g a m k loss R th ep g1 zz e2 wp zd yd kap fw x v sc cost : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ -1))
    (h2 : (th = (o + (2 * g))))
    (h3 : (m ≥ 0))
    (h4 : (m ≤ (2 * th)))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 2)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h8 : (zd ≥ 0))
    (h9 : (o = ((2 * e2) + zz)))
    (h10 : (zz = (if (g1 > 0) then 1 else 0)))
    (h11 : (yd ≥ 0))
    (h12 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h13 : (k = (2 * kap)))
    (h14 : (fw = (wp + (R - g1))))
    (h15 : (x = (e2 + wp)))
    (h16 : (v = (kap - (2 * x))))
    (h17 : (sc = ((k + R) - g1)))
    (h18 : (cost = (loss - k)))
    (h19 : (loss = (-(o + (2 * fw)))))
    (h20 : (g1 > 0))
    (h21 : (((g1 + -7) - (3 * x) - (1 * (kap - cost))) > 0))
    : (((g1 + -7) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h10
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h7
      by_cases branch2 : ((g + zd) ≤ (g1 + yd))
      · rw [min_eq_left branch2] at h12
        clear * - h21 h19 h18 h17 h16 h15 h14 h12 h10 h9 h8 h7 h6 h5 h4 h2 h0
        omega
      · rw [min_eq_right (le_of_not_ge branch2)] at h12
        clear * - h21 h20 h18 h15 h13 h12 h11 h10 h9 h7 h6 h5 h4 h1
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h7
      clear * - h20 h19 h18 h17 h16 h15 h14 h13 h10 h9 h8 h7 h6 h5 h3 h0
      omega
  · rw [if_neg branch0] at h10
    clear * - branch0 h20
    omega

theorem term_two_log_near_second (o a h yy m k P loss R th ep g1 zz e2 wp yd kap fw x sc cost : ℤ)
    (h0 : (o ≥ -1))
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
    (h19 : ((11 + a + zz + (4 * sc)) ≥ 1))
    : (((g1 + -7) - (3 * x) - (1 * (kap - cost))) ≤ ((g1 + yd) - wp)) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h9
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h6
      clear * - h17 h15 h13 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h6
      clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
      omega
  · rw [if_neg branch0] at h9
    by_cases branch2 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch2] at h6
      clear * - h17 h15 h13 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch2)] at h6
      clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h2 h1 h0
      omega

theorem term_two_log_zero_plus (o g h m k P loss R th ep pb g1 zz e2 wp kap fw x sc cost : ℤ)
    (h0 : (o ≥ -1))
    (h1 : (h ≥ -1))
    (h2 : (th = (o + (2 * g))))
    (h3 : (m ≥ 0))
    (h4 : (m ≤ (2 * th)))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 2)))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h9 : (wp ≥ 0))
    (h10 : (P = (e2 + (2 * wp))))
    (h11 : (P ≥ (g - 1 - R - pb)))
    (h12 : (k = (2 * kap)))
    (h13 : (fw = (wp + (R - g1))))
    (h14 : (x = (e2 + wp)))
    (h15 : (sc = ((k + R) - g1)))
    (h16 : (cost = (loss - k)))
    (h17 : (loss = (-(o + (2 * fw)))))
    (h18 : (g1 = 0))
    : ((((g1 + -7) - (3 * x) - (1 * (kap - cost))) + ((3 * kap) - (2 * x) - sc - zz)) ≤ 0) := by
  by_cases branch0 : (0 ≤ (th - ep - h - 1))
  · rw [max_eq_right branch0] at h8
    clear * - h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1 h0
    omega
  · rw [max_eq_left (le_of_not_ge branch0)] at h8
    clear * - h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h0
    omega

theorem term_two_log_zero_minus (o a h yy m k P loss R ep g1 zz e2 wp kap fw x sc cost : ℤ)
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
    (h17 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h18 : (g1 = 0))
    : ((((g1 + -7) - (3 * x) - (1 * (kap - cost))) + (-((3 * kap) - (2 * x) - sc - zz))) ≤ 0) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h8
    clear * - branch0 h18
    omega
  · rw [if_neg branch0] at h8
    clear * - h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
    omega

private theorem term_two_loss_cut_1 (o g a h m k P loss R th ep pb g1 zz e2 wp zd kap j w fw x v sc cost az orderH charge : ℤ)
    (premise0 : ((th - m - 1 - a) = (2 * R)))
    (h34 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    (h33 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h32 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h31 : (charge ≥ (g1 - orderH)))
    (h30 : (charge ≥ 0))
    (h29 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h28 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h27 : (cost = (loss - k)))
    (h26 : (sc = ((k + R) - g1)))
    (h25 : (v = (kap - (2 * x))))
    (h24 : (x = (e2 + wp)))
    (h23 : (j ≥ w))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : (fw = (w - o - g)))
    (h20 : (j = (a + (2 * R))))
    (h19 : (k = (2 * kap)))
    (h18 : (wp ≥ (g + zd)))
    (h16 : (P ≥ (g - 1 - R - pb)))
    (h15 : (P = (e2 + (2 * wp))))
    (h13 : (zz = 1))
    (h11 : (pb = (((th - ep - h - 1) + 1) / 2)))
    (h10 : (o = ((2 * e2) + zz)))
    (h9 : (zd ≥ 0))
    (h8 : (loss ≤ (((2 * m) - th) + 2)))
    (h6 : (ep = ((m + 1) / 2)))
    (h5 : (m ≤ (2 * th)))
    (h3 : (th = (o + (2 * g))))
    (h2 : (h ≥ -1))
    (h0 : (a ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 116)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have shared_fact_4 : (g - R - e2 - 2*wp - (((th - ep - h - 1) + 1) / 2)) ≤ (1:ℤ) := by
    clear * - h15 h16 h11
    omega
  have shared_fact_7 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
    clear * - h5 h10 h3 h13
    omega
  have shared_fact_8 : (0 - h) ≤ (1:ℤ) := by
    clear * - h2
    omega
  have shared_fact_12 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_23 : (g - R - e2 - 2*wp - (((th - ep - h - 1) + 1) / 2)) ≤ (1:ℤ) := by
    clear * - h15 h11 h16
    omega
  have shared_fact_28 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
    clear * - h27 failed_goal h19 h24
    omega
  have shared_fact_30 : (g1 - charge - orderH) ≤ (0:ℤ) := by
    clear * - h31
    omega
  have shared_fact_35 : (loss + 2*e2 + 2*g - 2*m) ≤ (1:ℤ) := by
    clear * - h10 h8 h3 h13
    omega
  have shared_fact_47 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
    clear * - failed_goal h24 h19 h27
    omega
  have shared_fact_48 : (h + 2*(((th - ep - h - 1) + 1) / 2) + ((m + 1) / 2) - 2*e2 - 2*g) ≤ (1:ℤ) := by
    clear * - h13 h10 h6 h3
    omega
  have integer_choices : (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH)) := by
    have original_choices_0 : (((16 * az) ≤ (5 * orderH))) ∨ (((16 * az) ≥ (6 * orderH))) := by
      clear * - h34
      first | exact h34 | omega
    have original_choices_1 : ((g1 ≤ orderH)) ∨ ((g1 ≥ (2 * orderH))) := by
      clear * - h33
      first | exact h33 | omega
    have original_choices_2 : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
      clear * - h32
      first | exact h32 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1 <;> rcases original_choices_2 with choice_2 | choice_2
    · exact Or.inl ⟨choice_0, choice_1, choice_2⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1, choice_2⟩)))))))
  rcases integer_choices with chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen
  · have given_1 := shared_fact_0
    have given_2 : (m + 4*g1 - 2*R - 8*kap - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - h3 premise0 h28 h19 h13 h26 h10
      omega
    have given_3 : (m + R + wp - g1 - g) ≤ (-1:ℤ) := by
      clear * - h21 h23 premise0 h3 h20 h22
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h13 h18 h29 h25 h19 h24 h26
      omega
    have given_5 := shared_fact_4
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h19 h26 h9 h24 h29 h13 h25
      omega
    have given_7 : (loss + 2*e2 + 2*g - 2*m) ≤ (1:ℤ) := by
      clear * - h3 h8 h10 h13
      omega
    have given_8 := shared_fact_7
    have given_9 := shared_fact_8
    have given_10 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h10 h0 h13 h3 premise0
      omega
    have given_11 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - h27 h19 failed_goal h24
      omega
    have given_14 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_15 : (h + 2*(((th - ep - h - 1) + 1) / 2) + ((m + 1) / 2) - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h3 h10 h6 h13
      omega
    have given_18 := shared_fact_12
    have cut_0_strict : (R) < (2:ℤ) := by
      linarith only [given_1, given_5, given_2, given_11, given_15, given_6, given_18, given_3, given_7, given_4, given_8, given_9]
    have cut_0 : (R) ≤ (1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (kap) < (0:ℤ) := by
      linarith only [given_8, given_3, given_14, given_15, given_11, given_1, given_18, given_7, given_5, given_6, given_9, given_4]
    have cut_1 : (kap) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : ((((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_1, given_4, given_2, given_14, given_3, given_18, given_6, given_7, given_9, given_11, given_15, given_5]
    have cut_2 : ((((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - (((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_1, given_3, given_2, given_8, given_4, given_14, given_6, given_5, given_7, given_11]
    have cut_3 : (0 - (((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + e2 + 2*wp + (((th - ep - h - 1) + 1) / 2) - g) < (0:ℤ) := by
      linarith only [given_7, given_18, given_3, given_11, given_9, given_1, given_6, given_15, given_4, given_10, given_14, given_2]
    have cut_4 : (R + e2 + 2*wp + (((th - ep - h - 1) + 1) / 2) - g) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (g1 + g - m - R - wp) < (2:ℤ) := by
      linarith only [given_1, given_5, given_6, given_9, given_15, given_2, given_7, given_11, given_4, given_8, given_18, given_14]
    have cut_5 : (g1 + g - m - R - wp) ≤ (1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_3, given_7, given_1, given_2, given_5, given_4, given_9, given_14, given_18, given_11, given_8, given_15]
    have cut_6 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_7, given_15, given_2, given_1, given_3, given_5, given_8, given_11, given_9, given_18, given_6, given_14]
    have cut_7 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (az) < (0:ℤ) := by
      linarith only [cut_6, given_8, cut_1, cut_5, given_14, given_5, cut_2, given_4]
    have cut_8 : (az) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (0 - kap) < (4:ℤ) := by
      linarith only [cut_7, given_11, given_3, given_2, given_1, cut_6, cut_2, cut_0, given_5, given_7]
    have cut_9 : (0 - kap) ≤ (3:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (2*R + 8*kap + 2*e2 + 2*g - m - 4*g1) < (-9:ℤ) := by
      linarith only [given_11, cut_1, given_3, cut_2, given_5, given_6, given_7, given_4, given_1, given_8]
    have cut_10 : (2*R + 8*kap + 2*e2 + 2*g - m - 4*g1) ≤ (-10:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (4*e2 + 4*g - m) < (-1:ℤ) := by
      linarith only [given_11, cut_2, given_1, given_3, given_5, given_7, given_2, given_4, given_6, given_14]
    have cut_11 : (4*e2 + 4*g - m) ≤ (-2:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (m) < (-4:ℤ) := by
      linarith only [given_3, given_2, given_5, cut_2, cut_11, cut_7, cut_8]
    have cut_12 : (m) ≤ (-5:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (0 - m) < (5:ℤ) := by
      linarith only [cut_7, cut_10, cut_8, cut_3, cut_5, cut_4, cut_9]
    have cut_13 : (0 - m) ≤ (4:ℤ) := by
      clear * - cut_13_strict
      omega
    linarith only [cut_12, cut_13]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h31
      omega
    have given_1 : (m + 2*R - 4*sc - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - premise0 h13 h28 h3 h10
      omega
    have given_2 : (m + sc + wp - 2*kap - g) ≤ (-1:ℤ) := by
      clear * - h26 h19 h20 h21 h3 h22 h23 premise0
      omega
    have given_3 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h24 h18 h25 h13 h29
      omega
    have given_5 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h25 h24 h13 h9 h29
      omega
    have given_6 : (loss + 2*e2 + 2*g - 2*m) ≤ (1:ℤ) := by
      clear * - h8 h13 h10 h3
      omega
    have given_9 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h0 premise0 h3 h10 h13
      omega
    have given_10 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - h24 h27 failed_goal h19
      omega
    have given_11 : (16*az + 5*sc - 5*R - 10*kap) ≤ (0:ℤ) := by
      clear * - h26 h19 chosen
      omega
    have cut_0_strict : (sc) < (-2:ℤ) := by
      linarith only [given_10, given_11, given_9, given_0, given_3, given_2, given_6, given_5]
    have cut_0 : (sc) ≤ (-3:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - sc) < (4:ℤ) := by
      linarith only [given_6, given_0, given_11, given_3, given_2, given_1, given_10, given_5]
    have cut_1 : (0 - sc) ≤ (3:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (4*az + sc + 2*e2 + 2*wp - 3*kap) < (0:ℤ) := by
      linarith only [given_2, given_0, given_9, given_10, given_11, given_3, given_6, given_1]
    have cut_2 : (4*az + sc + 2*e2 + 2*wp - 3*kap) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (sc + 4*kap + g - m - R - 4*az - e2 - 2*wp) < (-5:ℤ) := by
      linarith only [given_6, cut_0, given_5, given_10, given_11, given_2, given_0]
    have cut_3 : (sc + 4*kap + g - m - R - 4*az - e2 - 2*wp) ≤ (-6:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (m + R + 4*az + e2 + 2*wp - sc - 4*kap - g) < (6:ℤ) := by
      linarith only [given_3, cut_1, given_2, given_1, cut_2]
    have cut_4 : (m + R + 4*az + e2 + 2*wp - sc - 4*kap - g) ≤ (5:ℤ) := by
      clear * - cut_4_strict
      omega
    linarith only [cut_4, cut_3]
  · have given_1 := shared_fact_0
    have given_2 : (m + 4*g1 - 2*R - 8*kap - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - h28 h13 premise0 h10 h3 h26 h19
      omega
    have given_3 : (m + R + wp - g1 - g) ≤ (-1:ℤ) := by
      clear * - h20 h22 h3 premise0 h21 h23
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h18 h19 h29 h26 h25 h13 h24
      omega
    have given_5 := shared_fact_23
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h25 h26 h24 h9 h19 h29 h13
      omega
    have given_7 : (loss + 2*e2 + 2*g - 2*m) ≤ (1:ℤ) := by
      clear * - h8 h13 h3 h10
      omega
    have given_8 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h13 h5 h10 h3
      omega
    have given_9 := shared_fact_8
    have given_10 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h10 h13 h3 premise0 h0
      omega
    have given_11 := shared_fact_28
    have given_12 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_14 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_15 : (h + 2*(((th - ep - h - 1) + 1) / 2) + ((m + 1) / 2) - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h13 h3 h6 h10
      omega
    have given_18 := shared_fact_12
    have cut_0_strict : (kap) < (0:ℤ) := by
      linarith only [given_4, given_13, given_11, given_7, given_3, given_14, given_12, given_1, given_6, given_2]
    have cut_0 : (kap) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : ((((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_15, given_11, given_2, given_4, given_3, given_5, given_18, given_7, given_14, given_1, given_6, given_9]
    have cut_1 : ((((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_5, given_7, given_8, given_11, given_1, given_15, given_13, given_2, given_18, given_9, given_12, given_3, given_4]
    have cut_2 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (g1 + g - m - R - wp) < (2:ℤ) := by
      linarith only [given_2, given_5, given_6, given_11, given_7, given_1, given_8, given_15, given_18, given_4, given_9, given_12, given_13]
    have cut_3 : (g1 + g - m - R - wp) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (2*m + 2*R + 3*az + wp - g1 - kap - 4*e2 - 5*g) < (2:ℤ) := by
      linarith only [given_8, given_10, given_6, given_4, given_3, given_2]
    have cut_4 : (2*m + 2*R + 3*az + wp - g1 - kap - 4*e2 - 5*g) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (az) < (0:ℤ) := by
      linarith only [cut_1, cut_3, cut_2, given_14, given_5, given_4, cut_0, given_8]
    have cut_5 : (az) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - az) < (1:ℤ) := by
      linarith only [cut_1, cut_4, given_3, given_2, given_5, given_11, given_4, given_7, given_1, given_6]
    have cut_6 : (0 - az) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_6, cut_5]
  · have given_0 := shared_fact_30
    have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h31 chosen
      omega
    have given_2 : (m + 4*g1 - 2*R - 8*kap - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - h28 premise0 h26 h3 h10 h13 h19
      omega
    have given_3 : (m + R + wp - g1 - g) ≤ (-1:ℤ) := by
      clear * - premise0 h23 h3 h21 h20 h22
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h19 h18 h29 h25 h26 h24 h13
      omega
    have given_5 := shared_fact_23
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h19 h9 h24 h26 h29 h25 h13
      omega
    have given_7 := shared_fact_35
    have given_8 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h10 h5 h13 h3
      omega
    have given_9 := shared_fact_8
    have given_10 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h10 h3 h0 h13 premise0
      omega
    have given_11 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - h24 h19 failed_goal h27
      omega
    have given_12 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_14 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_15 : (h + 2*(((th - ep - h - 1) + 1) / 2) + ((m + 1) / 2) - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h3 h13 h6 h10
      omega
    have given_18 := shared_fact_12
    have cut_0_strict : (orderH) < (1:ℤ) := by
      linarith only [given_4, given_12, given_7, given_10, given_13, given_2, given_0, given_6, given_3, given_11]
    have cut_0 : (orderH) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : ((((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_14, given_1, given_15, given_12, given_4, given_13, given_7, given_11, given_18, given_9, given_3, given_6, given_2]
    have cut_1 : ((((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (m + g1 - 3*kap - e2 - g) < (4:ℤ) := by
      linarith only [given_3, given_2, given_10, given_6, given_4]
    have cut_2 : (m + g1 - 3*kap - e2 - g) ≤ (3:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [given_3, given_8, given_4, given_6, given_7, given_5, cut_1, cut_2, given_1, given_11, given_0, cut_0]
  · have given_0 := shared_fact_30
    have given_1 := shared_fact_0
    have given_2 : (m + 4*g1 - 2*R - 8*kap - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - h28 h3 h26 premise0 h10 h19 h13
      omega
    have given_3 : (m + R + wp - g1 - g) ≤ (-1:ℤ) := by
      clear * - h22 h21 h3 h20 h23 premise0
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h19 h26 h13 h24 h25 h18 h29
      omega
    have given_5 : (g - R - e2 - 2*wp - (((th - ep - h - 1) + 1) / 2)) ≤ (1:ℤ) := by
      clear * - h11 h15 h16
      omega
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h24 h29 h9 h19 h13 h25 h26
      omega
    have given_7 : (loss + 2*e2 + 2*g - 2*m) ≤ (1:ℤ) := by
      clear * - h8 h10 h13 h3
      omega
    have given_8 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h13 h3 h5 h10
      omega
    have given_9 := shared_fact_8
    have given_11 := shared_fact_47
    have given_12 : (3*orderH - 8*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (g1 - orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_14 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_15 := shared_fact_48
    have given_18 := shared_fact_12
    have cut_0_strict : (R) < (2:ℤ) := by
      linarith only [given_1, given_11, given_3, given_18, given_7, given_6, given_15, given_8, given_2, given_5, given_9, given_4]
    have cut_0 : (R) ≤ (1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : ((((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_2, given_15, given_7, given_14, given_12, given_11, given_9, given_18, given_3, given_5, given_6, given_0, given_4]
    have cut_1 : ((((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_7, given_1, given_4, given_9, given_5, given_18, given_3, given_8, given_11, given_14, given_15, given_2]
    have cut_2 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_14, given_18, given_1, given_9, given_6, given_11, given_2, given_8, given_7, given_15, given_3, given_5]
    have cut_3 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (4*e2 + 4*g - m) < (0:ℤ) := by
      linarith only [given_4, given_11, given_9, given_14, given_18, given_6, given_5, given_12, given_7, given_3, given_2, given_0, given_15]
    have cut_4 : (4*e2 + 4*g - m) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (az) < (-1:ℤ) := by
      linarith only [cut_2, given_7, given_12, given_13, given_5, given_3, given_8, cut_1, given_4, given_0, given_11]
    have cut_5 : (az) ≤ (-2:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - az) < (2:ℤ) := by
      linarith only [given_3, cut_2, cut_4, cut_0, given_2, cut_1, given_5, cut_3]
    have cut_6 : (0 - az) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_6, cut_5]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h31
      omega
    have given_1 : (m + 2*R - 4*sc - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - h13 h10 h3 premise0 h28
      omega
    have given_2 : (m + sc + wp - 2*kap - g) ≤ (-1:ℤ) := by
      clear * - h20 premise0 h26 h21 h22 h3 h23 h19
      omega
    have given_3 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h13 h25 h29 h18 h24
      omega
    have given_4 : (g - R - e2 - 2*wp - (((th - ep - h - 1) + 1) / 2)) ≤ (1:ℤ) := by
      clear * - h11 h16 h15
      omega
    have given_5 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h9 h25 h24 h29 h13
      omega
    have given_6 := shared_fact_35
    have given_7 := shared_fact_7
    have given_8 := shared_fact_8
    have given_10 := shared_fact_47
    have given_11 : (3*R + 6*kap - 8*az - 3*sc) ≤ (0:ℤ) := by
      clear * - h26 h19 chosen
      omega
    have given_12 : (h + 2*(((th - ep - h - 1) + 1) / 2) + ((m + 1) / 2) - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h13 h10 h3 h6
      omega
    have given_15 := shared_fact_12
    have cut_0_strict : (sc) < (-2:ℤ) := by
      linarith only [given_2, given_6, given_12, given_5, given_3, given_7, given_15, given_4, given_11, given_8, given_10, given_0]
    have cut_0 : (sc) ≤ (-3:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : ((((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_10, given_2, given_1, given_5, given_3, given_4, given_15, given_11, given_8, given_0, given_6, given_12]
    have cut_1 : ((((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (3*kap - 4*az - sc - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_10, given_1, given_0, given_2, given_7, given_12, given_5, given_11, given_15, given_4, given_8, given_6]
    have cut_2 : (3*kap - 4*az - sc - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (4*az + sc + 2*e2 + 2*wp - 3*kap) < (0:ℤ) := by
      linarith only [given_8, given_7, given_12, given_4, given_3, given_11, given_1, given_15, given_2, given_0, given_10, given_6]
    have cut_3 : (4*az + sc + 2*e2 + 2*wp - 3*kap) ≤ (-1:ℤ) := by
      clear * - cut_3_strict
      omega
    linarith only [cut_3, given_1, given_2, given_10, given_11, given_4, given_0, cut_2, given_6, cut_1, cut_0]
  · have given_0 := shared_fact_30
    have given_1 := shared_fact_0
    have given_2 : (m + 4*g1 - 2*R - 8*kap - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - h26 h3 premise0 h13 h28 h19 h10
      omega
    have given_3 : (m + R + wp - g1 - g) ≤ (-1:ℤ) := by
      clear * - h3 h20 h22 h23 h21 premise0
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h26 h24 h18 h19 h13 h29 h25
      omega
    have given_5 := shared_fact_4
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h19 h9 h29 h25 h24 h13 h26
      omega
    have given_7 : (loss + 2*e2 + 2*g - 2*m) ≤ (1:ℤ) := by
      clear * - h3 h10 h8 h13
      omega
    have given_8 : (m - 4*e2 - 4*g) ≤ (2:ℤ) := by
      clear * - h3 h13 h10 h5
      omega
    have given_9 := shared_fact_8
    have given_11 := shared_fact_28
    have given_12 : (3*orderH - 8*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_14 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_15 : (h + 2*(((th - ep - h - 1) + 1) / 2) + ((m + 1) / 2) - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h6 h13 h3 h10
      omega
    have given_18 := shared_fact_12
    have cut_0_strict : ((((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_2, given_7, given_4, given_14, given_3, given_18, given_9, given_11, given_5, given_0, given_15, given_6, given_12]
    have cut_0 : ((((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_14, given_15, given_2, given_18, given_5, given_3, given_8, given_9, given_4, given_11, given_7, given_1]
    have cut_1 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_7, given_14, given_5, given_1, given_9, given_3, given_18, given_11, given_15, given_8, given_2, given_6]
    have cut_2 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (4*e2 + 4*g - m) < (0:ℤ) := by
      linarith only [given_7, given_14, given_9, given_0, given_11, given_3, given_6, given_5, given_18, given_4, given_2, given_12, given_15]
    have cut_3 : (4*e2 + 4*g - m) ≤ (-1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (m + 2*g1 - R - 4*kap - 3*e2 - 3*g) < (7:ℤ) := by
      linarith only [given_2, given_8]
    have cut_4 : (m + 2*g1 - R - 4*kap - 3*e2 - 3*g) ≤ (6:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R) < (0:ℤ) := by
      linarith only [given_7, given_11, given_8, given_12, given_4, cut_4, given_6, given_3, given_5, given_0, cut_0]
    have cut_5 : (R) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - R) < (1:ℤ) := by
      linarith only [given_5, cut_3, given_3, cut_2, cut_1, given_14, cut_0]
    have cut_6 : (0 - R) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_5, cut_6]
  · have given_0 := shared_fact_30
    have given_2 : (m + 4*g1 - 2*R - 8*kap - 2*e2 - 2*g) ≤ (11:ℤ) := by
      clear * - h13 h26 premise0 h19 h10 h3 h28
      omega
    have given_3 : (m + R + wp - g1 - g) ≤ (-1:ℤ) := by
      clear * - h21 premise0 h3 h20 h23 h22
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h24 h13 h29 h26 h25 h19 h18
      omega
    have given_5 : (g - R - e2 - 2*wp - (((th - ep - h - 1) + 1) / 2)) ≤ (1:ℤ) := by
      clear * - h16 h11 h15
      omega
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h25 h9 h29 h24 h19 h13 h26
      omega
    have given_7 : (loss + 2*e2 + 2*g - 2*m) ≤ (1:ℤ) := by
      clear * - h13 h8 h10 h3
      omega
    have given_8 := shared_fact_7
    have given_9 := shared_fact_8
    have given_10 : (m + 2*R - 2*e2 - 2*g) ≤ (0:ℤ) := by
      clear * - h0 h10 h3 h13 premise0
      omega
    have given_11 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - failed_goal h19 h27 h24
      omega
    have given_12 : (3*orderH - 8*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_15 := shared_fact_48
    have given_17 : (2*((m + 1) / 2) - m) ≤ (1:ℤ) := by
      clear * - m
      omega
    have given_18 := shared_fact_12
    have cut_0_strict : ((((th - ep - h - 1) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_3, given_7, given_11, given_12, given_4, given_9, given_18, given_2, given_0, given_13, given_15, given_6, given_5]
    have cut_0 : ((((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (m + 2*g1 - R - 4*kap - 3*e2 - 3*g) < (7:ℤ) := by
      linarith only [given_8, given_2]
    have cut_1 : (m + 2*g1 - R - 4*kap - 3*e2 - 3*g) ≤ (6:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (2*m + 2*R + 3*az + wp - g1 - kap - g - 2*((m + 1) / 2)) < (0:ℤ) := by
      linarith only [given_3, given_10, given_18, given_2, given_4, given_6, given_8]
    have cut_2 : (2*m + 2*R + 3*az + wp - g1 - kap - g - 2*((m + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R + 4*kap + e2 + g + ((m + 1) / 2) - m - 2*g1) < (-4:ℤ) := by
      linarith only [given_3, given_7, given_6, given_17, given_4, given_12, given_5, given_0, given_11, cut_0, given_8, given_13]
    have cut_3 : (R + 4*kap + e2 + g + ((m + 1) / 2) - m - 2*g1) ≤ (-5:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (m + 2*g1 - R - 4*kap - e2 - g - ((m + 1) / 2)) < (5:ℤ) := by
      linarith only [given_11, given_6, cut_1, given_7, given_4, cut_0, given_13, given_0, given_12, given_5, cut_2, given_3]
    have cut_4 : (m + 2*g1 - R - 4*kap - e2 - g - ((m + 1) / 2)) ≤ (4:ℤ) := by
      clear * - cut_4_strict
      omega
    linarith only [cut_3, cut_4]

private theorem term_two_loss_cut_3 (o g a h m k P loss R th ep pb g1 zz e2 wp yd j w fw x cost orderH charge : ℤ)
    (branch1 : (g1 > 0))
    (premise0 : ((th - m - 1 - a) = (2 * R)))
    (h32 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h31 : (charge ≥ (g1 - orderH)))
    (h27 : (cost = (loss - k)))
    (h24 : (x = (e2 + wp)))
    (h23 : (j ≥ w))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : (fw = (w - o - g)))
    (h20 : (j = (a + (2 * R))))
    (h18 : (wp ≥ (g1 + yd)))
    (h17 : (yd ≥ 0))
    (h16 : (P ≥ (g - 1 - R - pb)))
    (h15 : (P = (e2 + (2 * wp))))
    (h13 : (zz = 1))
    (h11 : (pb = (((th - ep - h - 1) + 1) / 2)))
    (h10 : (o = ((2 * e2) + zz)))
    (h8 : (loss ≤ (((2 * m) - th) + 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h6 : (ep = ((m + 1) / 2)))
    (h5 : (m ≤ (2 * th)))
    (h3 : (th = (o + (2 * g))))
    (h2 : (h ≥ -1))
    (h1 : (o ≥ -1))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 116)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - g1) ≤ (-1:ℤ) := by
    clear * - branch1
    omega
  have integer_choices : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
    have original_choices_0 : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
      clear * - h32
      first | exact h32 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · have given_0 := shared_fact_0
    have given_36 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_0, given_36]
  · have given_0 := shared_fact_0
    have given_2 : (m + a + 2*R - th) ≤ (-1:ℤ) := by
      clear * - premise0
      omega
    have given_3 : (g1 - charge - orderH) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_4 : (cost + k - loss) ≤ (0:ℤ) := by
      clear * - h27
      omega
    have given_7 : (e2 + wp - x) ≤ (0:ℤ) := by
      clear * - h24
      omega
    have given_8 : (w - j) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_10 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
      clear * - h22
      omega
    have given_11 : (fw + o + g - w) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_13 : (j - a - 2*R) ≤ (0:ℤ) := by
      clear * - h20
      omega
    have given_15 : (g1 + yd - wp) ≤ (0:ℤ) := by
      clear * - h18
      omega
    have given_16 : (0 - yd) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_17 : (g - R - P - pb) ≤ (1:ℤ) := by
      clear * - h16
      omega
    have given_18 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
      clear * - h15
      omega
    have given_20 : (zz) ≤ (1:ℤ) := by
      clear * - h13
      omega
    have given_22 : (pb - (((th - ep - h - 1) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h11
      omega
    have given_24 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
      clear * - h10
      omega
    have given_26 : (th + loss - 2*m) ≤ (2:ℤ) := by
      clear * - h8
      omega
    have given_27 : (2*ep - k) ≤ (2:ℤ) := by
      clear * - h7
      omega
    have given_29 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_30 : (m - 2*th) ≤ (0:ℤ) := by
      clear * - h5
      omega
    have given_31 : (th - o - 2*g) ≤ (0:ℤ) := by
      clear * - h3
      omega
    have given_33 : (0 - h) ≤ (1:ℤ) := by
      clear * - h2
      omega
    have given_34 : (0 - o) ≤ (1:ℤ) := by
      clear * - h1
      omega
    have given_35 : (7*charge + 48*x - 28*cost) ≤ (-117:ℤ) := by
      clear * - failed_goal
      omega
    have given_36 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (ep + h + 2*(((th - ep - h - 1) + 1) / 2) - th) ≤ (0:ℤ) := by
      clear * - ep
      omega
    have given_40 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
      clear * - m
      omega
    have cut_0_strict : (g1) < (2:ℤ) := by
      linarith only [given_2, given_16, given_30, given_31, given_40, given_37, given_29, given_8, given_17, given_22, given_3, given_18, given_36, given_7, given_13, given_11, given_24, given_10, given_4, given_27, given_35, given_15, given_33, given_34, given_26, given_20]
    have cut_0 : (g1) ≤ (1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (0:ℤ) := by
      linarith only [given_16, given_11, given_37, given_36, given_27, given_8, given_26, given_7, given_29, given_33, given_13, given_2, given_22, given_3, given_10, given_31, given_35, given_17, given_18, given_4, given_15, given_30, given_40, given_0]
    have cut_1 : (e2) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (w) < (-1:ℤ) := by
      linarith only [given_29, given_26, given_36, given_16, given_35, given_4, given_7, given_13, given_24, given_15, given_8, given_20, given_34, given_3, given_40, given_2, given_0, given_27]
    have cut_2 : (w) ≤ (-2:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (yd) < (1:ℤ) := by
      linarith only [given_22, given_33, given_29, given_11, given_36, given_35, given_26, given_27, given_7, given_18, given_31, given_13, given_2, given_37, given_10, given_3, given_30, given_8, given_4, given_34, given_20, given_0, given_24, given_15, given_17, given_40]
    have cut_3 : (yd) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (pb) < (1:ℤ) := by
      linarith only [given_27, given_31, given_13, given_36, given_33, given_3, given_35, given_37, given_15, given_16, given_20, given_17, given_10, given_24, given_7, given_4, given_26, given_34, given_18, given_2, given_11, given_8, given_22, given_0, given_40, given_29]
    have cut_4 : (pb) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - g) < (0:ℤ) := by
      linarith only [given_18, given_11, given_22, given_27, given_17, given_40, given_24, given_10, given_13, given_35, given_20, given_30, given_3, given_29, given_36, given_15, given_31, given_2, given_4, given_16, given_26, given_8, given_7, given_37, given_0, given_33]
    have cut_5 : (0 - g) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (wp - g1 - yd) < (1:ℤ) := by
      linarith only [given_34, given_35, given_4, given_30, given_26, given_22, given_29, given_2, given_40, given_10, given_36, given_16, given_8, given_27, given_13, given_24, given_31, given_37, given_33, given_17, given_7, given_11, given_3, given_20, given_18, given_0]
    have cut_6 : (wp - g1 - yd) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_1, given_17, given_11, cut_2, cut_5, cut_3, cut_4, given_34, cut_0, given_10, cut_6, given_18]

private theorem term_two_loss_cut_5 (o g a m k P loss R th pb g1 zz e2 wp zd kap j w fw x v sc cost az orderH charge : ℤ)
    (premise0 : ((th - m - 1 - a) = (2 * R)))
    (h34 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    (h33 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h32 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h31 : (charge ≥ (g1 - orderH)))
    (h30 : (charge ≥ 0))
    (h29 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h28 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h27 : (cost = (loss - k)))
    (h26 : (sc = ((k + R) - g1)))
    (h25 : (v = (kap - (2 * x))))
    (h24 : (x = (e2 + wp)))
    (h23 : (j ≥ w))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : (fw = (w - o - g)))
    (h20 : (j = (a + (2 * R))))
    (h19 : (k = (2 * kap)))
    (h18 : (wp ≥ (g + zd)))
    (h16 : (P ≥ (g - 1 - R - pb)))
    (h15 : (P = (e2 + (2 * wp))))
    (h13 : (zz = 1))
    (h11 : (pb = ((0 + 1) / 2)))
    (h10 : (o = ((2 * e2) + zz)))
    (h9 : (zd ≥ 0))
    (h8 : (loss ≤ (((2 * m) - th) + 2)))
    (h5 : (m ≤ (2 * th)))
    (h3 : (th = (o + (2 * g))))
    (h0 : (a ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 116)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have shared_fact_4 : (g - R - e2 - 2*wp) ≤ (1:ℤ) := by
    clear * - h16 h11 h15
    omega
  have shared_fact_8 : (0 - a) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_17 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
    clear * - h24 h27 h19 failed_goal
    omega
  have shared_fact_18 : (g1 - charge - orderH) ≤ (0:ℤ) := by
    clear * - h31
    omega
  have shared_fact_21 : (g - R - e2 - 2*wp) ≤ (1:ℤ) := by
    clear * - h16 h15 h11
    omega
  have shared_fact_39 : (g - R - e2 - 2*wp) ≤ (1:ℤ) := by
    clear * - h15 h11 h16
    omega
  have integer_choices : (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH)) := by
    have original_choices_0 : (((16 * az) ≤ (5 * orderH))) ∨ (((16 * az) ≥ (6 * orderH))) := by
      clear * - h34
      first | exact h34 | omega
    have original_choices_1 : ((g1 ≤ orderH)) ∨ ((g1 ≥ (2 * orderH))) := by
      clear * - h33
      first | exact h33 | omega
    have original_choices_2 : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
      clear * - h32
      first | exact h32 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1 <;> rcases original_choices_2 with choice_2 | choice_2
    · exact Or.inl ⟨choice_0, choice_1, choice_2⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1, choice_2⟩)))))))
  rcases integer_choices with chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen
  · have given_1 := shared_fact_0
    have given_2 : (4*g1 - a - 4*R - 8*kap) ≤ (11:ℤ) := by
      clear * - h26 h13 h28 h19
      omega
    have given_3 : (2*e2 + wp + g - a - R - g1) ≤ (-1:ℤ) := by
      clear * - h21 h23 h10 h22 h13 h20
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h24 h13 h19 h25 h18 h26 h29
      omega
    have given_5 := shared_fact_4
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h25 h24 h13 h19 h9 h29 h26
      omega
    have given_7 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h13 premise0 h10 h8 h3
      omega
    have given_8 : (0 - a - 2*R - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h3 h10 premise0 h13 h5
      omega
    have given_9 := shared_fact_8
    have given_10 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - failed_goal h19 h27 h24
      omega
    have given_13 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (a) < (1:ℤ) := by
      linarith only [given_13, given_5, given_10, given_2, given_3, given_8, given_7, given_1]
    have cut_0 : (a) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (az) < (0:ℤ) := by
      linarith only [given_13, given_4, given_2, given_7, given_3, given_10, given_8, given_5, given_1]
    have cut_1 : (az) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - az) < (2:ℤ) := by
      linarith only [given_1, given_8, given_3, given_10, given_2, given_5, given_7, given_6, given_9]
    have cut_2 : (0 - az) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - kap) < (4:ℤ) := by
      linarith only [given_10, given_3, given_9, given_8, given_2, given_7, given_5, given_1]
    have cut_3 : (0 - kap) ≤ (3:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + e2 + 2*wp - g) < (0:ℤ) := by
      linarith only [given_7, given_9, given_1, given_13, given_10, given_3, given_8, given_2]
    have cut_4 : (R + e2 + 2*wp - g) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (a + 4*R + 8*kap - 4*g1) < (-9:ℤ) := by
      linarith only [given_5, given_9, given_13, given_8, given_1, given_7, given_10, given_3]
    have cut_5 : (a + 4*R + 8*kap - 4*g1) ≤ (-10:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (a + R + g1 - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_1, given_10, given_5, given_9, given_7, given_8, given_2, given_13]
    have cut_6 : (a + R + g1 - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R) < (1:ℤ) := by
      linarith only [cut_2, given_9, cut_6, cut_5, cut_4, given_6, given_4]
    have cut_7 : (R) ≤ (0:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - R) < (0:ℤ) := by
      linarith only [cut_3, cut_5, cut_4, given_3, given_6, cut_0, cut_1]
    have cut_8 : (0 - R) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    linarith only [cut_7, cut_8]
  · have rounding_cases0 : ((sc % 2) = 0) ∨ ((sc % 2) = 1) := by
      clear * - sc
      omega
    rcases rounding_cases0 with rounding | rounding
    · have given_0 : (0 - charge) ≤ (0:ℤ) := by
        clear * - chosen h31 rounding
        omega
      have given_1 : (0 - a - 8*(sc / 2)) ≤ (11:ℤ) := by
        clear * - rounding h13 h28
        omega
      have given_2 : (2*e2 + wp + g + 2*(sc / 2) - a - 2*R - 2*kap) ≤ (-1:ℤ) := by
        clear * - h13 h23 h26 h19 h22 h10 h20 h21 rounding
        omega
      have given_3 : (4*az + 2*e2 + wp + g + 2*(sc / 2) - 3*kap) ≤ (-1:ℤ) := by
        clear * - h25 h18 h13 h29 h24 rounding
        omega
      have given_5 : (3*kap - 4*az - 2*e2 - 2*wp - 2*(sc / 2)) ≤ (1:ℤ) := by
        clear * - h24 h13 h25 rounding h29 h9
        omega
      have given_6 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
        clear * - h10 h8 premise0 h3 h13 rounding
        omega
      have given_8 : (0 - a) ≤ (0:ℤ) := by
        clear * - h0 rounding
        omega
      have given_9 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
        clear * - h19 h27 h24 failed_goal rounding
        omega
      have given_10 : (16*az + 10*(sc / 2) - 5*R - 10*kap) ≤ (0:ℤ) := by
        clear * - h26 h19 chosen rounding
        omega
      have cut_0_strict : ((sc / 2)) < (-1:ℤ) := by
        linarith only [given_3, given_8, given_9, given_6, given_10, given_2, given_0, given_5]
      have cut_0 : ((sc / 2)) ≤ (-2:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (sc / 2)) < (2:ℤ) := by
        linarith only [given_9, given_5, given_3, given_2, given_1, given_10, given_6, given_0]
      have cut_1 : (0 - (sc / 2)) ≤ (1:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_0, cut_1]
    · have given_0 : (0 - charge) ≤ (0:ℤ) := by
        clear * - chosen h31 rounding
        omega
      have given_1 : (0 - a - 8*(sc / 2)) ≤ (15:ℤ) := by
        clear * - h28 h13 rounding
        omega
      have given_2 : (2*e2 + wp + g + 2*(sc / 2) - a - 2*R - 2*kap) ≤ (-2:ℤ) := by
        clear * - h26 rounding h20 h10 h19 h13 h22 h21 h23
        omega
      have given_3 : (4*az + 2*e2 + wp + g + 2*(sc / 2) - 3*kap) ≤ (-2:ℤ) := by
        clear * - h29 rounding h24 h18 h25 h13
        omega
      have given_5 : (3*kap - 4*az - 2*e2 - 2*wp - 2*(sc / 2)) ≤ (2:ℤ) := by
        clear * - h29 h24 h25 h9 h13 rounding
        omega
      have given_6 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
        clear * - h10 premise0 h13 h3 h8 rounding
        omega
      have given_8 : (0 - a) ≤ (0:ℤ) := by
        clear * - h0 rounding
        omega
      have given_9 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
        clear * - h24 h27 h19 failed_goal rounding
        omega
      have given_10 : (16*az + 10*(sc / 2) - 5*R - 10*kap) ≤ (-5:ℤ) := by
        clear * - chosen h19 rounding h26
        omega
      have cut_0_strict : ((sc / 2)) < (-1:ℤ) := by
        linarith only [given_8, given_5, given_10, given_2, given_3, given_9, given_6, given_0]
      have cut_0 : ((sc / 2)) ≤ (-2:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (e2 + g - a - R - kap - 3*(sc / 2)) < (7:ℤ) := by
        linarith only [given_2, given_5, given_3, given_1]
      have cut_1 : (e2 + g - a - R - kap - 3*(sc / 2)) ≤ (6:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [given_9, cut_1, given_10, given_2, cut_0, given_0, given_5, given_6]
  · have given_1 := shared_fact_0
    have given_2 : (4*g1 - a - 4*R - 8*kap) ≤ (11:ℤ) := by
      clear * - h19 h26 h28 h13
      omega
    have given_3 : (2*e2 + wp + g - a - R - g1) ≤ (-1:ℤ) := by
      clear * - h13 h23 h21 h22 h20 h10
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h26 h19 h25 h29 h18 h13 h24
      omega
    have given_5 : (g - R - e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h15 h16 h11
      omega
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h24 h26 h9 h25 h29 h13 h19
      omega
    have given_7 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h8 h3 h10 h13 premise0
      omega
    have given_8 : (0 - a - 2*R - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h13 h10 h5 h3 premise0
      omega
    have given_10 := shared_fact_17
    have given_13 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (3*az + e2 + wp - a - R - g1 - kap) < (1:ℤ) := by
      linarith only [given_8, given_4, given_3, given_5, given_2]
    have cut_0 : (3*az + e2 + wp - a - R - g1 - kap) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (a + R + g1 + kap - 3*az - e2 - wp) < (0:ℤ) := by
      linarith only [given_7, given_2, given_13, given_1, given_10, given_4, given_3, given_5, given_6]
    have cut_1 : (a + R + g1 + kap - 3*az - e2 - wp) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_0, cut_1]
  · have given_0 := shared_fact_18
    have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h31 chosen
      omega
    have given_2 : (4*g1 - a - 4*R - 8*kap) ≤ (11:ℤ) := by
      clear * - h19 h13 h28 h26
      omega
    have given_3 : (2*e2 + wp + g - a - R - g1) ≤ (-1:ℤ) := by
      clear * - h23 h20 h13 h22 h10 h21
      omega
    have given_5 := shared_fact_21
    have given_7 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - premise0 h10 h3 h13 h8
      omega
    have given_8 : (0 - a - 2*R - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - premise0 h13 h10 h3 h5
      omega
    have given_9 := shared_fact_8
    have given_10 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - failed_goal h24 h27 h19
      omega
    have given_12 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (a + 3*R + 3*kap + wp - g1 - g) < (-4:ℤ) := by
      linarith only [given_1, given_8, given_12, given_9, given_10, given_3, given_0, given_5, given_7]
    have cut_0 : (a + 3*R + 3*kap + wp - g1 - g) ≤ (-5:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (g1 + g - a - 3*R - 3*kap - wp) < (5:ℤ) := by
      linarith only [given_2, given_3, given_5, given_8]
    have cut_1 : (g1 + g - a - 3*R - 3*kap - wp) ≤ (4:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_0, cut_1]
  · have given_0 := shared_fact_18
    have given_1 := shared_fact_0
    have given_2 : (4*g1 - a - 4*R - 8*kap) ≤ (11:ℤ) := by
      clear * - h26 h28 h19 h13
      omega
    have given_3 : (2*e2 + wp + g - a - R - g1) ≤ (-1:ℤ) := by
      clear * - h20 h13 h22 h23 h10 h21
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h19 h29 h26 h24 h18 h13 h25
      omega
    have given_5 := shared_fact_4
    have given_7 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h8 h3 premise0 h10 h13
      omega
    have given_8 : (0 - a - 2*R - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h5 h10 h13 premise0 h3
      omega
    have given_9 := shared_fact_8
    have given_10 := shared_fact_17
    have given_11 : (3*orderH - 8*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_12 : (g1 - orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (g1) < (-2:ℤ) := by
      linarith only [given_7, given_4, given_12, given_2, given_10, given_5, given_0, given_3, given_8, given_11]
    have cut_0 : (g1) ≤ (-3:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - R) < (0:ℤ) := by
      linarith only [given_8, given_7, given_12, given_11, given_2, given_5, given_10, given_0, given_3, given_4]
    have cut_1 : (0 - R) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - kap) < (4:ℤ) := by
      linarith only [given_7, given_8, given_10, given_2, given_1, given_5, given_3, given_9]
    have cut_2 : (0 - kap) ≤ (3:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (a + 4*R + 8*kap - 4*g1) < (-10:ℤ) := by
      linarith only [given_10, given_7, given_8, given_9, given_5, given_0, given_11, given_12, given_3, given_4]
    have cut_3 : (a + 4*R + 8*kap - 4*g1) ≤ (-11:ℤ) := by
      clear * - cut_3_strict
      omega
    linarith only [cut_0, given_9, cut_3, cut_2, cut_1]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h31
      omega
    have given_1 : (0 - a - 4*sc) ≤ (11:ℤ) := by
      clear * - h28 h13
      omega
    have given_2 : (sc + 2*e2 + wp + g - a - 2*R - 2*kap) ≤ (-1:ℤ) := by
      clear * - h19 h23 h26 h20 h22 h10 h21 h13
      omega
    have given_3 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h29 h18 h13 h25 h24
      omega
    have given_4 := shared_fact_21
    have given_6 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h8 premise0 h13 h3 h10
      omega
    have given_7 : (0 - a - 2*R - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h10 premise0 h13 h3 h5
      omega
    have given_8 := shared_fact_8
    have given_9 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - h19 h27 h24 failed_goal
      omega
    have given_10 : (3*R + 6*kap - 8*az - 3*sc) ≤ (0:ℤ) := by
      clear * - chosen h19 h26
      omega
    have cut_0_strict : (sc) < (-2:ℤ) := by
      linarith only [given_2, given_10, given_8, given_7, given_4, given_9, given_6, given_3, given_0]
    have cut_0 : (sc) ≤ (-3:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - sc) < (3:ℤ) := by
      linarith only [given_6, given_3, given_1, given_9, given_4, given_0, given_7, given_2, given_10]
    have cut_1 : (0 - sc) ≤ (2:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_1 := shared_fact_0
    have given_2 : (4*g1 - a - 4*R - 8*kap) ≤ (11:ℤ) := by
      clear * - h13 h19 h26 h28
      omega
    have given_3 : (2*e2 + wp + g - a - R - g1) ≤ (-1:ℤ) := by
      clear * - h13 h20 h23 h21 h22 h10
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h19 h18 h24 h26 h13 h25 h29
      omega
    have given_5 := shared_fact_39
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h13 h25 h24 h29 h9 h19 h26
      omega
    have given_7 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h3 h13 h8 premise0 h10
      omega
    have given_8 : (0 - a - 2*R - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h10 premise0 h5 h3 h13
      omega
    have given_9 := shared_fact_8
    have given_10 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - failed_goal h19 h24 h27
      omega
    have given_13 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (a) < (1:ℤ) := by
      linarith only [given_13, given_10, given_5, given_1, given_3, given_8, given_2, given_7]
    have cut_0 : (a) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (az) < (0:ℤ) := by
      linarith only [given_13, given_10, given_8, given_4, given_1, given_3, given_7, given_5, given_2]
    have cut_1 : (az) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - az) < (2:ℤ) := by
      linarith only [given_1, given_10, given_3, given_6, given_8, given_9, given_2, given_7, given_5]
    have cut_2 : (0 - az) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - kap) < (4:ℤ) := by
      linarith only [given_10, given_2, given_8, given_1, given_5, given_9, given_3, given_7]
    have cut_3 : (0 - kap) ≤ (3:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (a + R + g1 - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_2, given_5, given_10, given_7, given_9, given_13, given_1, given_8]
    have cut_4 : (a + R + g1 - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + e2 + 2*wp - g) < (0:ℤ) := by
      linarith only [given_13, given_7, given_10, given_3, given_8, given_9, given_2, given_1]
    have cut_5 : (R + e2 + 2*wp - g) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (a + 4*R + 8*kap - 4*g1) < (-9:ℤ) := by
      linarith only [given_8, given_13, given_3, given_10, given_1, given_7, given_9, given_5]
    have cut_6 : (a + 4*R + 8*kap - 4*g1) ≤ (-10:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_1, given_3, given_13, given_8, given_10, given_7, given_6, given_2, given_5]
    have cut_7 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R) < (1:ℤ) := by
      linarith only [cut_4, cut_6, given_9, cut_5, cut_2, given_6, given_4]
    have cut_8 : (R) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (0 - R) < (0:ℤ) := by
      linarith only [given_3, cut_7, cut_0, cut_1, cut_3]
    have cut_9 : (0 - R) ≤ (-1:ℤ) := by
      clear * - cut_9_strict
      omega
    linarith only [cut_9, cut_8]
  · have given_0 := shared_fact_18
    have given_2 : (4*g1 - a - 4*R - 8*kap) ≤ (11:ℤ) := by
      clear * - h28 h26 h19 h13
      omega
    have given_3 : (2*e2 + wp + g - a - R - g1) ≤ (-1:ℤ) := by
      clear * - h21 h10 h20 h22 h13 h23
      omega
    have given_4 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h13 h19 h24 h26 h29 h25 h18
      omega
    have given_5 := shared_fact_39
    have given_6 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h29 h25 h9 h24 h26 h13 h19
      omega
    have given_7 : (2*a + 4*R + loss - 2*e2 - 2*g) ≤ (1:ℤ) := by
      clear * - h3 h13 h8 h10 premise0
      omega
    have given_8 : (0 - a - 2*R - 2*e2 - 2*g) ≤ (2:ℤ) := by
      clear * - h10 h13 h5 premise0 h3
      omega
    have given_9 := shared_fact_8
    have given_10 : (7*charge + 56*kap + 48*e2 + 48*wp - 28*loss) ≤ (-117:ℤ) := by
      clear * - h27 h19 h24 failed_goal
      omega
    have given_11 : (3*orderH - 8*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_12 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (a) < (1:ℤ) := by
      linarith only [given_4, given_8, given_12, given_0, given_3, given_11, given_10, given_2, given_5, given_7]
    have cut_0 : (a) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (a + 4*R + 7*kap + wp - 3*g1 - az - g) < (-8:ℤ) := by
      linarith only [given_5, given_0, given_6, given_10, given_7, given_9, given_3, given_11, given_12, given_8]
    have cut_1 : (a + 4*R + 7*kap + wp - 3*g1 - az - g) ≤ (-9:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (3*g1 + az + g - a - 4*R - 7*kap - wp) < (10:ℤ) := by
      linarith only [given_4, given_3, given_5, given_2, given_8]
    have cut_2 : (3*g1 + az + g - a - 4*R - 7*kap - wp) ≤ (9:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (a + R + g1 - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_4, given_7, given_8, given_2, given_9, given_11, given_12, given_5, given_10, given_0]
    have cut_3 : (a + R + g1 - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + e2 + 2*wp - g) < (0:ℤ) := by
      linarith only [given_2, given_10, given_9, given_11, given_3, given_7, given_4, given_8, given_12, given_0]
    have cut_4 : (R + e2 + 2*wp - g) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_3, given_5, given_2, given_0, given_10, given_7, given_4, given_11, given_12, given_8]
    have cut_5 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_12, given_8, given_3, given_10, given_6, given_7, given_2, given_5, given_0, given_11]
    have cut_6 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (4*g1 - a - 4*R - 8*kap) < (11:ℤ) := by
      linarith only [cut_6, given_6, cut_0, cut_2, cut_3, cut_4]
    have cut_7 : (4*g1 - a - 4*R - 8*kap) ≤ (10:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (a + 4*R + 8*kap - 4*g1) < (-10:ℤ) := by
      linarith only [given_9, cut_1, cut_5, given_3, given_5, given_4]
    have cut_8 : (a + 4*R + 8*kap - 4*g1) ≤ (-11:ℤ) := by
      clear * - cut_8_strict
      omega
    linarith only [cut_7, cut_8]

theorem term_two_loss (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd kap j w fw x v sc cost az orderH charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ -1))
    (h2 : (h ≥ -1))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (m ≤ (2 * th)))
    (h6 : (ep = ((m + 1) / 2)))
    (h7 : (k ≥ ((2 * ep) - 2)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (h9 : (zd ≥ 0))
    (h10 : (o = ((2 * e2) + zz)))
    (h11 : (pb = (((max 0 (th - ep - h - 1)) + 1) / 2)))
    (h12 : ((ep > (th - m)) → ((th - m - 1 - a) = (2 * R))))
    (h13 : (zz = (if (g1 > 0) then 1 else 0)))
    (h14 : (wp ≥ 0))
    (h15 : (P = (e2 + (2 * wp))))
    (h16 : (P ≥ (g - 1 - R - pb)))
    (h17 : (yd ≥ 0))
    (h18 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h19 : (k = (2 * kap)))
    (h20 : (j = (a + (2 * R))))
    (h21 : (fw = (w - o - g)))
    (h22 : (fw = (wp + (R - g1))))
    (h23 : (j ≥ (min kap w)))
    (h24 : (x = (e2 + wp)))
    (h25 : (v = (kap - (2 * x))))
    (h26 : (sc = ((k + R) - g1)))
    (h27 : (cost = (loss - k)))
    (h28 : ((11 + a + zz + (4 * sc)) ≥ 1))
    (h29 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h30 : (charge ≥ 0))
    (h31 : (charge ≥ (g1 - orderH)))
    (h32 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h33 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h34 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 116)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h12 branch0
    clear h12
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h13
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h8
        by_cases branch3 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch3] at h11
          by_cases branch4 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch4] at h18
            by_cases branch5 : (kap ≤ w)
            · rw [min_eq_left branch5] at h23
              clear * - premise0 branch0 h23 h20 h19 h7
              omega
            · rw [min_eq_right (le_of_not_ge branch5)] at h23
              clear * - premise0 h34 h33 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h5 h3 h2 h0
              exact term_two_loss_cut_1 o g a h m k P loss R th ep pb g1 zz e2 wp zd kap j w fw x v sc cost az orderH charge premise0 h34 h33 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h15 h13 h11 h10 h9 h8 h6 h5 h3 h2 h0
          · rw [min_eq_right (le_of_not_ge branch4)] at h18
            by_cases branch6 : (kap ≤ w)
            · rw [min_eq_left branch6] at h23
              clear * - branch1 premise0 h30 h27 h24 h23 h20 h19 h18 h17 h13 h10 h8 h7 h6 h5 h1
              omega
            · rw [min_eq_right (le_of_not_ge branch6)] at h23
              clear * - branch1 premise0 h32 h31 h27 h24 h23 h22 h21 h20 h18 h17 h16 h15 h13 h11 h10 h8 h7 h6 h5 h3 h2 h1
              exact term_two_loss_cut_3 o g a h m k P loss R th ep pb g1 zz e2 wp yd j w fw x cost orderH charge branch1 premise0 h32 h31 h27 h24 h23 h22 h21 h20 h18 h17 h16 h15 h13 h11 h10 h8 h7 h6 h5 h3 h2 h1
        · rw [max_eq_left (le_of_not_ge branch3)] at h11
          by_cases branch7 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch7] at h18
            by_cases branch8 : (kap ≤ w)
            · rw [min_eq_left branch8] at h23
              clear * - premise0 branch0 h23 h20 h19 h7
              omega
            · rw [min_eq_right (le_of_not_ge branch8)] at h23
              clear * - premise0 h34 h33 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h15 h13 h11 h10 h9 h8 h5 h3 h0
              exact term_two_loss_cut_5 o g a m k P loss R th pb g1 zz e2 wp zd kap j w fw x v sc cost az orderH charge premise0 h34 h33 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h15 h13 h11 h10 h9 h8 h5 h3 h0
          · rw [min_eq_right (le_of_not_ge branch7)] at h18
            by_cases branch9 : (kap ≤ w)
            · rw [min_eq_left branch9] at h23
              clear * - branch1 premise0 h30 h27 h24 h23 h20 h19 h18 h17 h13 h10 h8 h7 h6 h5 h1
              omega
            · rw [min_eq_right (le_of_not_ge branch9)] at h23
              clear * - branch1 premise0 h32 h31 h28 h27 h26 h24 h23 h22 h21 h20 h18 h17 h16 h15 h13 h11 h10 h8 h5 h3 h1
              omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h8
        clear * - branch2 branch0 h6 h5
        omega
    · rw [if_neg branch1] at h13
      by_cases branch10 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch10] at h8
        by_cases branch11 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch11] at h11
          by_cases branch12 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch12] at h18
            by_cases branch13 : (kap ≤ w)
            · rw [min_eq_left branch13] at h23
              clear * - premise0 h30 h27 h24 h23 h20 h19 h18 h13 h10 h9 h8 h7 h6 h5 h3
              omega
            · rw [min_eq_right (le_of_not_ge branch13)] at h23
              clear * - branch1 premise0 h30 h27 h24 h23 h22 h21 h20 h18 h16 h15 h13 h11 h10 h9 h8 h7 h6 h5 h3 h2
              omega
          · rw [min_eq_right (le_of_not_ge branch12)] at h18
            by_cases branch14 : (kap ≤ w)
            · rw [min_eq_left branch14] at h23
              clear * - premise0 branch0 h23 h20 h19 h7
              omega
            · rw [min_eq_right (le_of_not_ge branch14)] at h23
              clear * - branch1 premise0 branch0 h30 h27 h24 h23 h22 h21 h20 h16 h15 h11 h8 h7 h6 h5 h3 h2
              omega
        · rw [max_eq_left (le_of_not_ge branch11)] at h11
          by_cases branch15 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch15] at h18
            by_cases branch16 : (kap ≤ w)
            · rw [min_eq_left branch16] at h23
              clear * - premise0 h30 h27 h24 h23 h20 h19 h18 h13 h10 h9 h8 h7 h6 h5 h3
              omega
            · rw [min_eq_right (le_of_not_ge branch16)] at h23
              clear * - branch1 premise0 h30 h27 h24 h23 h22 h21 h20 h18 h16 h15 h13 h11 h10 h9 h8 h7 h6 h5 h3
              omega
          · rw [min_eq_right (le_of_not_ge branch15)] at h18
            by_cases branch17 : (kap ≤ w)
            · rw [min_eq_left branch17] at h23
              clear * - premise0 branch0 h23 h20 h19 h7
              omega
            · rw [min_eq_right (le_of_not_ge branch17)] at h23
              clear * - branch1 premise0 branch0 h30 h27 h24 h23 h22 h21 h20 h16 h15 h11 h8 h7 h6 h5 h3
              omega
      · rw [max_eq_left (le_of_not_ge branch10)] at h8
        clear * - branch0 h30 h27 h24 h14 h13 h10 h8 h7 h6 h5 h1
        omega
  · clear h12
    by_cases branch18 : (g1 > 0)
    · rw [if_pos branch18] at h13
      by_cases branch19 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch19] at h8
        by_cases branch20 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch20] at h11
          by_cases branch21 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch21] at h18
            clear * - branch19 branch18 branch0 h32 h31 h27 h24 h18 h13 h10 h9 h8 h7 h6 h3
            omega
          · rw [min_eq_right (le_of_not_ge branch21)] at h18
            clear * - branch18 branch0 h30 h27 h24 h18 h17 h13 h10 h8 h7 h6 h4 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch20)] at h11
          by_cases branch22 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch22] at h18
            clear * - branch19 branch18 branch0 h32 h31 h27 h24 h18 h13 h10 h9 h8 h7 h6 h3
            omega
          · rw [min_eq_right (le_of_not_ge branch22)] at h18
            clear * - branch18 branch0 h30 h27 h24 h18 h17 h13 h10 h8 h7 h6 h4 h1
            omega
      · rw [max_eq_left (le_of_not_ge branch19)] at h8
        by_cases branch23 : (0 ≤ (th - ep - h - 1))
        · rw [max_eq_right branch23] at h11
          by_cases branch24 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch24] at h18
            clear * - branch19 h30 h27 h24 h18 h13 h10 h9 h8 h7 h6 h4 h3
            omega
          · rw [min_eq_right (le_of_not_ge branch24)] at h18
            clear * - branch18 h30 h27 h24 h18 h17 h13 h10 h8 h7 h6 h4 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch23)] at h11
          by_cases branch25 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch25] at h18
            clear * - branch19 h30 h27 h24 h18 h13 h10 h9 h8 h7 h6 h4 h3
            omega
          · rw [min_eq_right (le_of_not_ge branch25)] at h18
            clear * - branch18 h30 h27 h24 h18 h17 h13 h10 h8 h7 h6 h4 h1
            omega
    · rw [if_neg branch18] at h13
      by_cases branch26 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch26] at h8
        clear * - branch0 h30 h27 h24 h14 h13 h10 h8 h7 h6 h5 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch26)] at h8
        clear * - h30 h27 h24 h14 h13 h10 h8 h7 h6 h4 h1
        omega


end B6407TerminalOrderArithmetic
