import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace B6407TerminalOrderArithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem term_six_small_cut_2 (o g a m k P loss R th pb g1 zz e2 wp zd kap fw x sc cost charge : ℤ)
    (premise1 : ((th - m - 0 - a) = (2 * R)))
    (premise0 : (charge ≥ (g1 - 8)))
    (branch0 : ((g1 % 16) ≠ 0))
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h32 : ((g1 % 8) = 0))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h26 : (fw = (wp + (R - g1))))
    (h23 : (k = (2 * kap)))
    (h21 : ((g + zd) ≥ wp))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h13 : (pb = ((0 + 1) / 2)))
    (h12 : (o = ((2 * e2) + zz)))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h8 : (loss ≤ (((2 * m) - th) + 0)))
    (h6 : (th = (o + (2 * g))))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have shared_fact_0 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have shared_fact_1 : (g1 - 16*(g1 / 16)) ≤ (15:ℤ) := by
    clear * - g1
    omega
  have integer_choices : (((g1 % 16) < 0) ∧ (g1 = 0)) ∨ (((g1 % 16) < 0) ∧ (zd = 0)) ∨ (((g1 % 16) > 0) ∧ (g1 = 0)) ∨ (((g1 % 16) > 0) ∧ (zd = 0)) := by
    have original_choices_0 : (((g1 % 16) < 0)) ∨ (((g1 % 16) > 0)) := by
      clear * - branch0
      first | exact branch0 | omega
    have original_choices_1 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h11
      first | exact h11 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_35 : (g1 - 16*(g1 / 16)) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_41 := shared_fact_0
    linarith only [given_35, given_41]
  · have given_35 : (g1 - 16*(g1 / 16)) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_41 := shared_fact_0
    linarith only [given_41, given_35]
  · have given_35 : (16*(g1 / 16) - g1) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_42 := shared_fact_1
    have cut_0_strict : ((g1 / 16)) < (0:ℤ) := by
      linarith only [given_36, given_35]
    have cut_0 : ((g1 / 16)) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - (g1 / 16)) < (1:ℤ) := by
      linarith only [given_37, given_42]
    have cut_1 : (0 - (g1 / 16)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_0, cut_1]
  · have given_1 : (m + a + 2*R - th) ≤ (0:ℤ) := by
      clear * - premise1
      omega
    have given_2 : (g1 - charge) ≤ (8:ℤ) := by
      clear * - premise0
      omega
    have given_3 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
      clear * - h34
      omega
    have given_4 : (a) ≤ (1:ℤ) := by
      clear * - h33
      omega
    have given_5 : (0 - a) ≤ (-1:ℤ) := by
      clear * - h33
      omega
    have given_6 : (g1 - 8*(g1 / 8)) ≤ (0:ℤ) := by
      clear * - h32
      omega
    have given_7 : (8*(g1 / 8) - g1) ≤ (0:ℤ) := by
      clear * - g1
      omega
    have given_8 : (loss + o + 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_9 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_10 : (cost + k - loss) ≤ (0:ℤ) := by
      clear * - h30
      omega
    have given_11 : (loss - cost - k) ≤ (0:ℤ) := by
      clear * - h30
      omega
    have given_12 : (g1 + sc - R - k) ≤ (0:ℤ) := by
      clear * - h29
      omega
    have given_13 : (R + k - g1 - sc) ≤ (0:ℤ) := by
      clear * - h29
      omega
    have given_14 : (x - e2 - wp) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_15 : (e2 + wp - x) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_16 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_17 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_18 : (k - 2*kap) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_19 : (2*kap - k) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_20 : (wp - g - zd) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_21 : (g - R - P - pb) ≤ (0:ℤ) := by
      clear * - h18
      omega
    have given_22 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_23 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_24 : (zz) ≤ (1:ℤ) := by
      clear * - h16
      omega
    have given_25 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - h16
      omega
    have given_26 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h13
      omega
    have given_27 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by
      clear * - h13
      omega
    have given_28 : (o - zz - 2*e2) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_29 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_30 : (th + loss - 2*m) ≤ (0:ℤ) := by
      clear * - h8
      omega
    have given_31 : (th - o - 2*g) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_32 : (o + 2*g - th) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_33 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h0
      omega
    have given_34 : (6*charge + 16*sc + 40*x - 24*cost) ≤ (207:ℤ) := by
      clear * - failed_goal
      omega
    have given_35 : (16*(g1 / 16) - g1) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
      clear * - failed_goal
      omega
    have given_40 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - failed_goal
      omega
    have given_42 := shared_fact_1
    have cut_0_strict : (sc) < (6:ℤ) := by
      linarith only [given_5, given_15, given_25, given_22, given_26, given_36, given_12, given_1, given_10, given_20, given_29, given_31, given_17, given_2, given_21, given_8, given_33, given_30, given_39, given_34]
    have cut_0 : (sc) ≤ (5:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (pb) < (1:ℤ) := by
      linarith only [given_39, given_26]
    have cut_1 : (pb) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_39]
    have cut_2 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R) < (3:ℤ) := by
      linarith only [given_36, given_20, given_15, given_17, given_24, given_26, given_34, given_30, given_1, given_22, given_3, given_33, cut_2, given_21, given_31, given_12, given_10, given_8, given_5]
    have cut_3 : (R) ≤ (2:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : ((g1 / 8)) < (3:ℤ) := by
      linarith only [given_26, given_31, given_3, given_22, given_30, given_1, given_2, given_7, given_15, given_5, given_36, given_29, given_12, given_24, given_10, cut_2, given_8, given_17, given_34, given_20, given_21]
    have cut_4 : ((g1 / 8)) ≤ (2:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - cost) < (11:ℤ) := by
      linarith only [given_30, given_3, given_10, cut_2, given_22, given_15, given_20, given_24, given_12, given_26, given_34, given_1, given_21, given_5, given_31, given_8, given_17, given_33, given_36]
    have cut_5 : (0 - cost) ≤ (10:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (g + zd - wp) < (2:ℤ) := by
      linarith only [given_34, given_24, given_31, given_22, given_36, given_30, given_17, given_12, given_5, given_8, given_10, given_1, cut_1, given_21, given_33, given_2, given_29, given_15, given_3]
    have cut_6 : (g + zd - wp) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + P + pb - g) < (1:ℤ) := by
      linarith only [given_10, given_3, given_33, given_22, given_15, given_20, given_30, given_24, cut_1, given_5, given_17, given_34, given_2, given_29, given_31, given_12, given_8, given_1, given_36]
    have cut_7 : (R + P + pb - g) ≤ (0:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (th) < (14:ℤ) := by
      linarith only [given_26, given_4, cut_4, given_28, given_6, cut_6, given_17, given_37, given_22, given_15, given_34, given_24, given_21, given_2, given_31, cut_2, given_10, given_3, given_12, given_8]
    have cut_8 : (th) ≤ (13:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (cost) < (6:ℤ) := by
      linarith only [given_1, given_3, given_22, given_6, given_8, given_30, given_36, given_21, given_26, given_17, given_31, given_29, given_10, cut_4, given_20, given_12, given_5, cut_2, given_25]
    have cut_9 : (cost) ≤ (5:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (k) < (26:ℤ) := by
      linarith only [given_17, given_36, given_34, cut_0, given_22, given_21, given_29, given_10, given_6, given_26, given_8, given_20, cut_4, given_15, given_13, given_25, given_2, cut_2]
    have cut_10 : (k) ≤ (25:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (x) < (6:ℤ) := by
      linarith only [given_8, cut_2, given_3, given_12, given_17, given_20, given_10, given_21, given_26, given_4, given_2, cut_4, given_6, given_14, given_25, given_36, given_29, given_22, given_34]
    have cut_11 : (x) ≤ (5:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - (g1 / 8)) < (1:ℤ) := by
      linarith only [given_29, given_36, cut_5, given_3, given_25, given_22, given_20, given_4, given_21, cut_3, given_10, cut_1, given_17, given_6, given_12, given_8]
    have cut_12 : (0 - (g1 / 8)) ≤ (0:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : ((g1 / 8)) < (2:ℤ) := by
      linarith only [given_7, given_30, cut_9, cut_8, given_24, given_1, given_16, given_28, cut_10, given_9, cut_11, given_15, given_11, given_5]
    have cut_13 : ((g1 / 8)) ≤ (1:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - (g1 / 16)) < (1:ℤ) := by
      linarith only [cut_12, given_7, given_42]
    have cut_14 : (0 - (g1 / 16)) ≤ (0:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (th) < (9:ℤ) := by
      linarith only [given_24, given_34, cut_13, given_4, given_37, cut_6, given_15, given_26, given_6, given_31, given_12, given_8, given_28, given_3, given_22, given_21, given_17, given_2, given_10, cut_2]
    have cut_15 : (th) ≤ (8:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (kap) < (8:ℤ) := by
      linarith only [cut_2, given_36, given_26, cut_0, given_8, given_20, given_22, given_29, given_6, given_15, given_34, given_17, given_19, given_13, given_2, given_21, given_25, given_10, cut_13]
    have cut_16 : (kap) ≤ (7:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (0 - (g1 / 8)) < (0:ℤ) := by
      linarith only [cut_14, given_35, given_6]
    have cut_17 : (0 - (g1 / 8)) ≤ (-1:ℤ) := by
      clear * - cut_17_strict
      omega
    have cut_18_strict : (loss) < (14:ℤ) := by
      linarith only [given_30, given_18, given_8, cut_2, given_21, given_31, given_29, given_24, given_5, cut_16, cut_17, given_22, given_26, given_17, given_3, given_12, given_7, given_1]
    have cut_18 : (loss) ≤ (13:ℤ) := by
      clear * - cut_18_strict
      omega
    have cut_19_strict : (0 - loss) < (-13:ℤ) := by
      linarith only [given_23, given_9, given_27, given_30, given_40, given_28, cut_17, cut_15, given_24, given_32, given_16, given_1, cut_7, given_7, given_5]
    have cut_19 : (0 - loss) ≤ (-14:ℤ) := by
      clear * - cut_19_strict
      omega
    linarith only [cut_18, cut_19]

private theorem term_six_small_cut_8 (o g a m k P loss R th pb g1 zz e2 wp zd kap fw x sc cost charge : ℤ)
    (branch10 : (g1 > 0))
    (premise1 : ((th - m - 0 - a) = (2 * R)))
    (premise0 : (charge ≥ (g1 - 8)))
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h32 : ((g1 % 8) = 0))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h26 : (fw = (wp + (R - g1))))
    (h23 : (k = (2 * kap)))
    (h21 : ((g + zd) ≥ wp))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h13 : (pb = ((0 + 1) / 2)))
    (h12 : (o = ((2 * e2) + zz)))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h8 : (loss ≤ (((2 * m) - th) + 0)))
    (h6 : (th = (o + (2 * g))))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - g1) ≤ (-1:ℤ) := by
    clear * - branch10
    omega
  have integer_choices : ((g1 = 0)) ∨ ((zd = 0)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h11
      first | exact h11 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · have given_0 := shared_fact_0
    have given_35 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_35, given_0]
  · have given_0 := shared_fact_0
    have given_2 : (m + a + 2*R - th) ≤ (0:ℤ) := by
      clear * - premise1
      omega
    have given_3 : (g1 - charge) ≤ (8:ℤ) := by
      clear * - premise0
      omega
    have given_4 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
      clear * - h34
      omega
    have given_5 : (a) ≤ (1:ℤ) := by
      clear * - h33
      omega
    have given_6 : (0 - a) ≤ (-1:ℤ) := by
      clear * - h33
      omega
    have given_7 : (g1 - 8*(g1 / 8)) ≤ (0:ℤ) := by
      clear * - h32
      omega
    have given_8 : (8*(g1 / 8) - g1) ≤ (0:ℤ) := by
      clear * - g1
      omega
    have given_9 : (loss + o + 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_10 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_11 : (cost + k - loss) ≤ (0:ℤ) := by
      clear * - h30
      omega
    have given_13 : (g1 + sc - R - k) ≤ (0:ℤ) := by
      clear * - h29
      omega
    have given_15 : (x - e2 - wp) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_16 : (e2 + wp - x) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_17 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_18 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_19 : (k - 2*kap) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_20 : (2*kap - k) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_21 : (wp - g - zd) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_22 : (g - R - P - pb) ≤ (0:ℤ) := by
      clear * - h18
      omega
    have given_23 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_25 : (zz) ≤ (1:ℤ) := by
      clear * - h16
      omega
    have given_26 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - h16
      omega
    have given_27 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h13
      omega
    have given_29 : (o - zz - 2*e2) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_30 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_31 : (th + loss - 2*m) ≤ (0:ℤ) := by
      clear * - h8
      omega
    have given_32 : (th - o - 2*g) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_34 : (6*charge + 16*sc + 40*x - 24*cost) ≤ (207:ℤ) := by
      clear * - failed_goal
      omega
    have given_35 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
      clear * - failed_goal
      omega
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_38, given_27]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_38]
    have cut_1 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - (g1 / 8)) < (0:ℤ) := by
      linarith only [given_7, given_0]
    have cut_2 : (0 - (g1 / 8)) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (3*charge + 8*sc + 20*x - 12*cost) < (104:ℤ) := by
      linarith only [given_34]
    have cut_3 : (3*charge + 8*sc + 20*x - 12*cost) ≤ (103:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : ((g1 / 8)) < (3:ℤ) := by
      linarith only [given_8, given_22, given_9, given_4, given_25, given_23, given_21, given_32, given_11, given_18, given_31, given_2, given_16, cut_1, given_27, given_30, given_6, given_13, given_34, given_35, given_3]
    have cut_4 : ((g1 / 8)) ≤ (2:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - x) < (-2:ℤ) := by
      linarith only [given_31, given_22, cut_1, given_25, given_27, given_29, given_2, given_10, given_23, given_6, cut_2, given_16, given_8, given_17, given_32]
    have cut_5 : (0 - x) ≤ (-3:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (g1 + 2*sc + 5*x - 2*(g1 / 8) - 3*cost) < (32:ℤ) := by
      linarith only [given_7, given_3, cut_3]
    have cut_6 : (g1 + 2*sc + 5*x - 2*(g1 / 8) - 3*cost) ≤ (31:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (th) < (13:ℤ) := by
      linarith only [cut_6, given_29, given_6, given_32, given_9, given_31, cut_1, given_2, given_13, given_18, given_4, given_22, given_11, given_25, given_23, given_27, given_7, cut_4, given_16]
    have cut_7 : (th) ≤ (12:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (x) < (6:ℤ) := by
      linarith only [given_7, given_21, given_15, given_13, given_11, given_23, given_9, given_4, given_27, given_35, given_26, cut_4, given_30, given_22, given_5, cut_1, given_3, given_34, given_18]
    have cut_8 : (x) ≤ (5:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (0 - R) < (6:ℤ) := by
      linarith only [cut_0, given_34, given_16, given_4, given_13, given_26, given_3, given_5, given_11, given_23, cut_4, given_21, given_22, given_7, given_9, given_18, given_30, given_35]
    have cut_9 : (0 - R) ≤ (5:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - cost) < (1:ℤ) := by
      linarith only [cut_2, given_5, given_8, cut_5, given_34, given_3, given_4, given_25]
    have cut_10 : (0 - cost) ≤ (0:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (0 - kap) < (-7:ℤ) := by
      linarith only [given_4, given_30, given_13, given_34, given_9, given_5, given_26, given_18, given_8, given_19, given_3, cut_2, given_15, given_11, cut_5]
    have cut_11 : (0 - kap) ≤ (-8:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : ((g1 / 8)) < (2:ℤ) := by
      linarith only [cut_8, given_16, cut_9, given_2, given_29, given_6, given_25, given_10, cut_7, given_8, given_17, given_31]
    have cut_12 : ((g1 / 8)) ≤ (1:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (0 - (g1 / 8)) < (-1:ℤ) := by
      linarith only [given_11, given_21, given_18, given_23, given_30, cut_10, given_7, given_9, given_26, given_20, given_22, cut_0, cut_11, given_35]
    have cut_13 : (0 - (g1 / 8)) ≤ (-2:ℤ) := by
      clear * - cut_13_strict
      omega
    linarith only [cut_13, cut_12]

private theorem term_six_small_cut_37 (o g a k loss R g1 zz e2 wp zd kap w fw x sc cost charge : ℤ)
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h27 : (w ≥ kap))
    (h26 : (fw = (wp + (R - g1))))
    (h25 : (fw = (w - o - g)))
    (h23 : (k = (2 * kap)))
    (h20 : (wp ≥ (g + zd)))
    (h16 : (zz = 1))
    (h12 : (o = ((2 * e2) + zz)))
    (h10 : (zd ≥ 0))
    (h4 : (o ≥ 0))
    (h3 : (g ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have given_0 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
    clear * - h34
    omega
  have given_1 : (a) ≤ (1:ℤ) := by
    clear * - h33
    omega
  have given_3 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h31
    omega
  have given_5 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have given_7 : (sc + g1 - k - R) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have given_9 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_10 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_11 : (kap - w) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have given_13 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have given_15 : (w - o - fw - g) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_16 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_17 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_18 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_19 : (zz) ≤ (1:ℤ) := by
    clear * - h16
    omega
  have given_20 : (0 - zz) ≤ (-1:ℤ) := by
    clear * - h16
    omega
  have given_21 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_22 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_23 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have given_24 : (0 - o) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have given_25 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have given_26 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_27 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (207:ℤ) := by
    clear * - failed_goal
    omega
  have cut_0_strict : (kap) < (2:ℤ) := by
    linarith only [given_19, given_3, given_27, given_11, given_23, given_17, given_7, given_0, given_10, given_18, given_13, given_21, given_15, given_26, given_1, given_5]
  have cut_0 : (kap) ≤ (1:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (0 - cost) < (7:ℤ) := by
    linarith only [given_18, given_24, given_10, given_25, given_21, given_19, given_23, given_26, given_0, given_27, given_1]
  have cut_1 : (0 - cost) ≤ (6:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (0 - x) < (1:ℤ) := by
    linarith only [given_10, given_23, given_24, given_18, given_19, given_21, given_25]
  have cut_2 : (0 - x) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  linarith only [given_9, given_22, given_13, given_1, cut_2, given_5, given_20, given_16, given_0, cut_0, cut_1, given_3, given_7]

private theorem term_six_small_cut_49 (o g a m k P loss R th pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (branch47 : (g1 > 0))
    (premise45 : (((a + 4) - (4 * m)) ≥ (a + 3 + zz + (4 * (R - g1)))))
    (premise44 : ((th - m - 0 - a) = (2 * R)))
    (branch0 : (¬((g1 % 16) ≠ 0)))
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h26 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ wp))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h13 : (pb = ((0 + 1) / 2)))
    (h12 : (o = ((2 * e2) + zz)))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h8 : (loss ≤ (((2 * m) - th) + 0)))
    (h6 : (th = (o + (2 * g))))
    (h1 : (charge ≥ (g1 - 16)))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - g1) ≤ (-1:ℤ) := by
    clear * - branch47
    omega
  have integer_choices : ((g1 = 0)) ∨ ((zd = 0)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h11
      first | exact h11 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · have given_0 := shared_fact_0
    have given_34 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_0, given_34]
  · have given_0 := shared_fact_0
    have given_1 : (4*m + zz + 4*R - 4*g1) ≤ (1:ℤ) := by
      clear * - premise45
      omega
    have given_2 : (th - a - m - 2*R) ≤ (0:ℤ) := by
      clear * - premise44
      omega
    have given_3 : (a + m + 2*R - th) ≤ (0:ℤ) := by
      clear * - premise44
      omega
    have given_4 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by
      clear * - branch0
      omega
    have given_5 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by
      clear * - g1
      omega
    have given_6 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
      clear * - h34
      omega
    have given_7 : (a) ≤ (1:ℤ) := by
      clear * - h33
      omega
    have given_8 : (0 - a) ≤ (-1:ℤ) := by
      clear * - h33
      omega
    have given_9 : (loss + o + 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_10 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_11 : (cost + k - loss) ≤ (0:ℤ) := by
      clear * - h30
      omega
    have given_13 : (g1 + sc - R - k) ≤ (0:ℤ) := by
      clear * - h29
      omega
    have given_15 : (x - e2 - wp) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_16 : (e2 + wp - x) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_17 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_18 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_19 : (wp - g - zd) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_20 : (g - R - P - pb) ≤ (0:ℤ) := by
      clear * - h18
      omega
    have given_21 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_23 : (zz) ≤ (1:ℤ) := by
      clear * - h16
      omega
    have given_24 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - h16
      omega
    have given_25 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h13
      omega
    have given_27 : (o - zz - 2*e2) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_28 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_29 : (th + loss - 2*m) ≤ (0:ℤ) := by
      clear * - h8
      omega
    have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_32 : (g1 - charge) ≤ (16:ℤ) := by
      clear * - h1
      omega
    have given_33 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (207:ℤ) := by
      clear * - failed_goal
      omega
    have given_34 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
      clear * - failed_goal
      omega
    have cut_0_strict : ((g1 / 16)) < (3:ℤ) := by
      linarith only [given_23, given_20, given_19, given_3, given_34, given_5, given_18, given_33, given_21, given_6, given_30, given_9, given_37, given_28, given_32, given_16, given_29, given_11, given_25, given_8, given_13]
    have cut_0 : ((g1 / 16)) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_37]
    have cut_1 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - (g1 / 16)) < (0:ℤ) := by
      linarith only [given_4, given_0]
    have cut_2 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (m) < (43:ℤ) := by
      linarith only [given_19, cut_0, given_4, given_7, given_2, given_1, given_34, given_25, given_24, cut_1, given_20, given_21, given_31, given_28]
    have cut_3 : (m) ≤ (42:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R) < (-4:ℤ) := by
      linarith only [given_6, given_8, given_5, given_27, given_1, given_33, given_3, given_16, given_32, given_13, cut_2, given_11, given_17, given_10, given_29, given_23]
    have cut_4 : (R) ≤ (-5:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (x) < (11:ℤ) := by
      linarith only [cut_0, given_24, given_13, given_28, given_32, given_9, given_7, given_11, given_1, given_19, given_4, given_15, given_6, given_34, given_31, given_18, given_2, given_33]
    have cut_5 : (x) ≤ (10:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - x) < (-5:ℤ) := by
      linarith only [given_21, given_8, given_17, cut_1, given_3, given_10, given_5, given_16, given_25, given_29, given_23, given_34, given_20, given_1, given_19, given_27, cut_2]
    have cut_6 : (0 - x) ≤ (-6:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : ((g1 / 16)) < (2:ℤ) := by
      linarith only [cut_3, given_10, given_8, given_16, given_27, given_29, given_23, given_3, given_17, cut_5, given_5]
    have cut_7 : ((g1 / 16)) ≤ (1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - (g1 / 16)) < (-1:ℤ) := by
      linarith only [given_4, given_34, given_15, given_2, given_24, given_19, cut_4, given_7, given_1, cut_6, given_28, given_31]
    have cut_8 : (0 - (g1 / 16)) ≤ (-2:ℤ) := by
      clear * - cut_8_strict
      omega
    linarith only [cut_8, cut_7]

private theorem term_six_small_cut_60 (o g a m k P loss R th pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (branch58 : (g1 > 0))
    (premise45 : (((a + 4) - (4 * m)) ≥ (a + 3 + zz + (4 * (R - g1)))))
    (premise44 : ((th - m - 0 - a) = (2 * R)))
    (branch0 : (¬((g1 % 16) ≠ 0)))
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h26 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ wp))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 1))
    (h13 : (pb = ((0 + 1) / 2)))
    (h12 : (o = ((2 * e2) + zz)))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h8 : (loss ≤ (((2 * m) - th) + 0)))
    (h6 : (th = (o + (2 * g))))
    (h1 : (charge ≥ (g1 - 16)))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - g1) ≤ (-1:ℤ) := by
    clear * - branch58
    omega
  have integer_choices : ((g1 = 0)) ∨ ((zd = 0)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h11
      first | exact h11 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · have given_0 := shared_fact_0
    have given_34 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_34, given_0]
  · have given_0 := shared_fact_0
    have given_1 : (4*m + zz + 4*R - 4*g1) ≤ (1:ℤ) := by
      clear * - premise45
      omega
    have given_2 : (th - a - m - 2*R) ≤ (0:ℤ) := by
      clear * - premise44
      omega
    have given_3 : (a + m + 2*R - th) ≤ (0:ℤ) := by
      clear * - premise44
      omega
    have given_4 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by
      clear * - branch0
      omega
    have given_5 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by
      clear * - g1
      omega
    have given_6 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
      clear * - h34
      omega
    have given_7 : (a) ≤ (1:ℤ) := by
      clear * - h33
      omega
    have given_8 : (0 - a) ≤ (-1:ℤ) := by
      clear * - h33
      omega
    have given_9 : (loss + o + 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_10 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
      clear * - h31
      omega
    have given_11 : (cost + k - loss) ≤ (0:ℤ) := by
      clear * - h30
      omega
    have given_13 : (g1 + sc - R - k) ≤ (0:ℤ) := by
      clear * - h29
      omega
    have given_15 : (x - e2 - wp) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_16 : (e2 + wp - x) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_17 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_18 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_19 : (wp - g - zd) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_20 : (g - R - P - pb) ≤ (0:ℤ) := by
      clear * - h18
      omega
    have given_21 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_23 : (zz) ≤ (1:ℤ) := by
      clear * - h16
      omega
    have given_24 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - h16
      omega
    have given_25 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h13
      omega
    have given_27 : (o - zz - 2*e2) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_28 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
      clear * - h12
      omega
    have given_29 : (th + loss - 2*m) ≤ (0:ℤ) := by
      clear * - h8
      omega
    have given_30 : (th - o - 2*g) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_31 : (o + 2*g - th) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_32 : (g1 - charge) ≤ (16:ℤ) := by
      clear * - h1
      omega
    have given_33 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (207:ℤ) := by
      clear * - failed_goal
      omega
    have given_34 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
      clear * - failed_goal
      omega
    have cut_0_strict : ((g1 / 16)) < (3:ℤ) := by
      linarith only [given_3, given_30, given_19, given_16, given_23, given_28, given_9, given_6, given_13, given_29, given_25, given_18, given_37, given_20, given_5, given_21, given_34, given_8, given_32, given_33, given_11]
    have cut_0 : ((g1 / 16)) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_37]
    have cut_1 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - (g1 / 16)) < (0:ℤ) := by
      linarith only [given_0, given_4]
    have cut_2 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (m) < (43:ℤ) := by
      linarith only [given_25, given_24, cut_1, given_20, given_28, given_34, given_31, given_7, given_4, given_21, given_1, given_2, given_19, cut_0]
    have cut_3 : (m) ≤ (42:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R) < (-4:ℤ) := by
      linarith only [given_27, cut_2, given_29, given_10, given_33, given_13, given_23, given_1, given_5, given_8, given_11, given_3, given_16, given_17, given_32, given_6]
    have cut_4 : (R) ≤ (-5:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (x) < (11:ℤ) := by
      linarith only [given_18, given_34, given_4, given_19, given_2, given_9, given_24, given_11, given_6, given_32, given_33, given_13, given_28, given_15, given_1, given_7, given_31, cut_0]
    have cut_5 : (x) ≤ (10:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - x) < (-5:ℤ) := by
      linarith only [cut_2, given_5, given_21, given_29, given_27, given_8, given_19, given_34, given_23, given_10, given_25, given_17, given_1, given_16, cut_1, given_20, given_3]
    have cut_6 : (0 - x) ≤ (-6:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : ((g1 / 16)) < (2:ℤ) := by
      linarith only [given_23, given_27, given_17, cut_5, given_16, given_3, given_8, given_10, cut_3, given_29, given_5]
    have cut_7 : ((g1 / 16)) ≤ (1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - (g1 / 16)) < (-1:ℤ) := by
      linarith only [given_15, given_31, cut_4, given_24, given_28, given_1, given_34, given_2, given_4, given_19, cut_6, given_7]
    have cut_8 : (0 - (g1 / 16)) ≤ (-2:ℤ) := by
      clear * - cut_8_strict
      omega
    linarith only [cut_8, cut_7]

private theorem term_six_small_cut_77 (o g a h yy m k P loss R th ep pb g1 zz e2 wp yd kap fw x sc cost charge : ℤ)
    (branch69 : (g > 0))
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h26 : (fw = (wp + (R - g1))))
    (h23 : (k = (2 * kap)))
    (h20 : (wp ≥ (g1 + yd)))
    (h19 : (yd ≥ 0))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 0))
    (h15 : (yy = 1))
    (h13 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h12 : (o = ((2 * e2) + zz)))
    (h9 : (g1 ≥ 0))
    (h8 : (loss ≤ (((2 * m) - th) + 0)))
    (h7 : (ep = ((m + 1) / 2)))
    (h6 : (th = (o + (2 * g))))
    (h5 : ((a + h) = ((2 * o) + yy)))
    (h4 : (o ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have given_0 : (0 - g) ≤ (-1:ℤ) := by
    clear * - branch69
    omega
  have given_1 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
    clear * - h34
    omega
  have given_2 : (a) ≤ (1:ℤ) := by
    clear * - h33
    omega
  have given_4 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h31
    omega
  have given_6 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have given_8 : (sc + g1 - k - R) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have given_11 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_13 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have given_14 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_15 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_16 : (g1 + yd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_17 : (0 - yd) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have given_18 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have given_19 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_21 : (zz) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have given_24 : (0 - yy) ≤ (-1:ℤ) := by
    clear * - h15
    omega
  have given_25 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_27 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_29 : (0 - g1) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have given_30 : (loss + th - 2*m) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_32 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_33 : (th - 2*g - o) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have given_36 : (2*o + yy - a - h) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_37 : (0 - o) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have given_38 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_39 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (207:ℤ) := by
    clear * - failed_goal
    omega
  have given_40 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have given_43 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : (0 - sc) < (-4:ℤ) := by
    linarith only [given_2, given_21, given_1]
  have cut_0 : (0 - sc) ≤ (-5:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (0 - cost) < (6:ℤ) := by
    linarith only [given_1, given_21, given_29, given_2, given_11, given_37, given_38, given_16, given_17, given_27, given_39]
  have cut_1 : (0 - cost) ≤ (5:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (0 - fw) < (1:ℤ) := by
    linarith only [given_13, given_27, given_39, given_21, given_32, given_43, given_6, cut_0, given_19, given_24, given_17, given_38, given_8, given_33, given_11, given_4, given_18, given_30, given_25, given_16, given_0, given_40, given_36, given_37, given_2]
  have cut_2 : (0 - fw) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (0 - kap) < (-2:ℤ) := by
    linarith only [given_13, given_8, given_4, cut_0, given_29, given_16, given_17, cut_1, given_6, given_37, given_14]
  have cut_3 : (0 - kap) ≤ (-3:ℤ) := by
    clear * - cut_3_strict
    omega
  linarith only [given_4, given_6, cut_1, given_15, cut_3, cut_2, given_37]

private theorem term_six_small_cut_107 (o g a k loss R g1 zz e2 wp zd kap w fw x sc cost charge : ℤ)
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h27 : (w ≥ kap))
    (h26 : (fw = (wp + (R - g1))))
    (h25 : (fw = (w - o - g)))
    (h23 : (k = (2 * kap)))
    (h20 : (wp ≥ (g + zd)))
    (h16 : (zz = 1))
    (h12 : (o = ((2 * e2) + zz)))
    (h10 : (zd ≥ 0))
    (h4 : (o ≥ 0))
    (h3 : (g ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have given_0 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
    clear * - h34
    omega
  have given_1 : (a) ≤ (1:ℤ) := by
    clear * - h33
    omega
  have given_3 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h31
    omega
  have given_5 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have given_7 : (sc + g1 - k - R) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have given_9 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_10 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_11 : (kap - w) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have given_13 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have given_15 : (w - o - fw - g) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have given_16 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_17 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_18 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_19 : (zz) ≤ (1:ℤ) := by
    clear * - h16
    omega
  have given_20 : (0 - zz) ≤ (-1:ℤ) := by
    clear * - h16
    omega
  have given_21 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_22 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_23 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have given_24 : (0 - o) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have given_25 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have given_26 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_27 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (207:ℤ) := by
    clear * - failed_goal
    omega
  have cut_0_strict : (kap) < (2:ℤ) := by
    linarith only [given_17, given_18, given_5, given_15, given_13, given_11, given_3, given_1, given_19, given_23, given_0, given_27, given_7, given_26, given_21, given_10]
  have cut_0 : (kap) ≤ (1:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (0 - cost) < (7:ℤ) := by
    linarith only [given_24, given_19, given_26, given_10, given_21, given_18, given_27, given_23, given_0, given_25, given_1]
  have cut_1 : (0 - cost) ≤ (6:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (0 - x) < (1:ℤ) := by
    linarith only [given_10, given_23, given_21, given_24, given_18, given_19, given_25]
  have cut_2 : (0 - x) ≤ (0:ℤ) := by
    clear * - cut_2_strict
    omega
  linarith only [given_1, cut_2, given_3, given_13, given_20, given_16, cut_1, given_9, cut_0, given_0, given_22, given_5, given_7]

private theorem term_six_small_cut_114 (o g a h yy m k P loss R th ep pb g1 zz e2 wp yd kap fw x sc cost charge : ℤ)
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h33 : (a = 1))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h30 : (cost = (loss - k)))
    (h29 : (sc = ((k + R) - g1)))
    (h28 : (x = (e2 + wp)))
    (h26 : (fw = (wp + (R - g1))))
    (h23 : (k = (2 * kap)))
    (h20 : (wp ≥ (g1 + yd)))
    (h19 : (yd ≥ 0))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h16 : (zz = 0))
    (h15 : (yy = 0))
    (h13 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h12 : (o = ((2 * e2) + zz)))
    (h9 : (g1 ≥ 0))
    (h8 : (loss ≤ (((2 * m) - th) + 0)))
    (h7 : (ep = ((m + 1) / 2)))
    (h6 : (th = (o + (2 * g))))
    (h5 : ((a + h) = ((2 * o) + yy)))
    (h4 : (o ≥ 0))
    (h3 : (g ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_contra failed_goal
  have given_0 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
    clear * - h34
    omega
  have given_1 : (a) ≤ (1:ℤ) := by
    clear * - h33
    omega
  have given_3 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h31
    omega
  have given_4 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h31
    omega
  have given_5 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have given_7 : (sc + g1 - k - R) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have given_8 : (k + R - sc - g1) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have given_10 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_11 : (fw + g1 - R - wp) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have given_12 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have given_13 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_14 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_15 : (g1 + yd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_16 : (0 - yd) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have given_17 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have given_18 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_20 : (zz) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have given_21 : (0 - zz) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have given_23 : (0 - yy) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have given_24 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have given_26 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_27 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have given_28 : (0 - g1) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have given_29 : (loss + th - 2*m) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_31 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have given_32 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have given_35 : (2*o + yy - a - h) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have given_36 : (0 - o) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have given_37 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have given_38 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_39 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (207:ℤ) := by
    clear * - failed_goal
    omega
  have given_40 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have given_43 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have cut_0_strict : (sc) < (6:ℤ) := by
    linarith only [given_38, given_26, given_29, given_31, given_36, given_37, given_18, given_17, given_1, given_20, given_28, given_23, given_10, given_40, given_24, given_15, given_32, given_5, given_16, given_12, given_43, given_3, given_7, given_35, given_39]
  have cut_0 : (sc) ≤ (5:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (e2) < (1:ℤ) := by
    linarith only [given_35, given_31, given_3, given_27, given_37, given_1, given_39, given_15, given_43, given_21, given_32, given_40, given_24, given_17, given_28, given_29, given_38, given_10, given_23, given_5, given_0, given_7, given_18, given_12, given_16]
  have cut_1 : (e2) ≤ (0:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (0 - sc) < (-4:ℤ) := by
    linarith only [given_20, given_0, given_1]
  have cut_2 : (0 - sc) ≤ (-5:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (0 - cost) < (6:ℤ) := by
    linarith only [given_28, given_26, given_36, given_1, given_20, given_15, given_0, given_39, given_10, given_16, given_38]
  have cut_3 : (0 - cost) ≤ (5:ℤ) := by
    clear * - cut_3_strict
    omega
  have cut_4_strict : (8*sc + 20*x + 3*charge - 12*cost) < (104:ℤ) := by
    linarith only [given_39]
  have cut_4 : (8*sc + 20*x + 3*charge - 12*cost) ≤ (103:ℤ) := by
    clear * - cut_4_strict
    omega
  have cut_5_strict : (g1) < (1:ℤ) := by
    linarith only [given_24, given_16, given_36, given_37, given_10, given_43, given_18, cut_4, cut_2, given_15, given_5, given_12, given_23, given_7, given_40, given_31, given_26, given_29, given_20, given_38, given_1, given_17, given_3, given_35, given_32]
  have cut_5 : (g1) ≤ (0:ℤ) := by
    clear * - cut_5_strict
    omega
  have cut_6_strict : (x) < (1:ℤ) := by
    linarith only [given_3, cut_1, given_12, given_31, given_36, given_24, given_5, given_38, given_35, given_7, given_43, cut_2, given_16, given_32, given_18, given_29, given_15, given_10, given_17, given_1, cut_4, given_40, given_23, given_37]
  have cut_6 : (x) ≤ (0:ℤ) := by
    clear * - cut_6_strict
    omega
  have cut_7_strict : (wp) < (1:ℤ) := by
    linarith only [given_16, given_5, given_7, given_31, cut_2, given_37, given_17, given_36, given_32, given_20, given_43, given_35, given_15, given_29, given_24, given_26, cut_4, given_23, given_12, given_10, given_40, given_38, given_3, given_1, given_18]
  have cut_7 : (wp) ≤ (0:ℤ) := by
    clear * - cut_7_strict
    omega
  have cut_8_strict : (0 - kap) < (-2:ℤ) := by
    linarith only [given_7, given_5, given_13, cut_2, given_15, given_28, given_12, given_16, given_36, cut_3, given_3]
  have cut_8 : (0 - kap) ≤ (-3:ℤ) := by
    clear * - cut_8_strict
    omega
  linarith only [cut_8, given_43, given_35, given_14, cut_6, given_37, given_32, given_18, given_40, given_11, given_31, cut_0, given_4, given_1, cut_5, given_29, given_8, cut_7, given_24, given_23, given_36, given_10, given_17]

theorem term_six_small (o g a h yy m k P loss R th ep pb g1 zz e2 wp zd yd kap j w fw x sc cost charge : ℤ)
    (h0 : (charge ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h2 : (((g1 % 16) ≠ 0) → (charge ≥ (g1 - 8))))
    (h3 : (g ≥ 0))
    (h4 : (o ≥ 0))
    (h5 : ((a + h) = ((2 * o) + yy)))
    (h6 : (th = (o + (2 * g))))
    (h7 : (ep = ((m + 1) / 2)))
    (h8 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h9 : (g1 ≥ 0))
    (h10 : (zd ≥ 0))
    (h11 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : (o = ((2 * e2) + zz)))
    (h13 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h14 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h15 : (yy = (if (g > 0) then 1 else 0)))
    (h16 : (zz = (if (g1 > 0) then 1 else 0)))
    (h17 : (P = (e2 + (2 * wp))))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h19 : (yd ≥ 0))
    (h20 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h21 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h22 : ((m > 0) → (((a + 4) - (4 * m)) ≥ (min 3 (min ((3 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h23 : (k = (2 * kap)))
    (h24 : (j = (a + (2 * R))))
    (h25 : (fw = (w - o - g)))
    (h26 : (fw = (wp + (R - g1))))
    (h27 : (w ≥ (min kap j)))
    (h28 : (x = (e2 + wp)))
    (h29 : (sc = ((k + R) - g1)))
    (h30 : (cost = (loss - k)))
    (h31 : (loss = (-(o + (2 * fw)))))
    (h32 : ((g1 % 8) = 0))
    (h33 : (a = 1))
    (h34 : ((11 + a + zz + (4 * sc)) ≥ 29))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + -208)) := by
  by_cases branch0 : ((g1 % 16) ≠ 0)
  · have premise0 := h2 branch0
    clear h2
    by_cases branch1 : (ep > (th - m))
    · have premise1 := h14 branch1
      clear h14
      by_cases branch2 : (m > 0)
      · have premise2 := h22 branch2
        clear h22
        by_cases branch3 : (g > 0)
        · rw [if_pos branch3] at h15
          by_cases branch4 : (g1 > 0)
          · rw [if_pos branch4] at h16
            by_cases branch5 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch5] at h8
              by_cases branch6 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch6] at h13
                by_cases branch7 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch7] at h20
                  clear * - branch6 premise1 premise0 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch7)] at h20
                  clear * - branch7 branch4 premise1 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h11 h7 h6 h5 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch6)] at h13
                by_cases branch8 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch8] at h20
                  by_cases branch9 : (wp ≤ (g1 + yd))
                  · rw [min_eq_left branch9] at h21
                    clear * - premise1 premise0 branch0 h34 h33 h32 h31 h30 h29 h28 h26 h23 h21 h18 h17 h16 h13 h12 h11 h8 h6 h0
                    exact term_six_small_cut_2 o g a m k P loss R th pb g1 zz e2 wp zd kap fw x sc cost charge premise1 premise0 branch0 h34 h33 h32 h31 h30 h29 h28 h26 h23 h21 h18 h17 h16 h13 h12 h11 h8 h6 h0
                  · rw [min_eq_right (le_of_not_ge branch9)] at h21
                    clear * - branch9 branch4 branch3 h34 h33 h31 h30 h29 h28 h26 h19 h18 h17 h16 h13 h12 h4 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch8)] at h20
                  clear * - branch8 branch6 branch4 branch2 premise1 h34 h33 h31 h30 h29 h28 h26 h19 h18 h17 h16 h15 h13 h12 h11 h7 h6 h5 h0
                  omega
            · rw [max_eq_left (le_of_not_ge branch5)] at h8
              clear * - branch5 branch3 branch1 h7 h6 h4
              omega
          · rw [if_neg branch4] at h16
            clear * - branch4 branch0 h9
            omega
        · rw [if_neg branch3] at h15
          by_cases branch10 : (g1 > 0)
          · rw [if_pos branch10] at h16
            by_cases branch11 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch11] at h8
              by_cases branch12 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch12] at h13
                clear * - branch12 branch10 branch3 premise1 h34 h33 h31 h30 h29 h28 h26 h16 h15 h12 h8 h7 h6 h5 h4 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch12)] at h13
                by_cases branch13 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch13] at h20
                  by_cases branch14 : (wp ≤ (g1 + yd))
                  · rw [min_eq_left branch14] at h21
                    clear * - branch10 premise1 premise0 h34 h33 h32 h31 h30 h29 h28 h26 h23 h21 h18 h17 h16 h13 h12 h11 h8 h6
                    exact term_six_small_cut_8 o g a m k P loss R th pb g1 zz e2 wp zd kap fw x sc cost charge branch10 premise1 premise0 h34 h33 h32 h31 h30 h29 h28 h26 h23 h21 h18 h17 h16 h13 h12 h11 h8 h6
                  · rw [min_eq_right (le_of_not_ge branch14)] at h21
                    clear * - branch10 branch3 h21 h19 h11
                    omega
                · rw [min_eq_right (le_of_not_ge branch13)] at h20
                  clear * - branch13 branch10 branch3 h19 h11
                  omega
            · rw [max_eq_left (le_of_not_ge branch11)] at h8
              clear * - branch11 branch2 branch1 h7
              omega
          · rw [if_neg branch10] at h16
            clear * - branch10 branch0 h9
            omega
      · clear h22
        clear * - branch2 branch1 h7 h6 h4 h3
        omega
    · clear h14
      by_cases branch15 : (m > 0)
      · have premise15 := h22 branch15
        clear h22
        by_cases branch16 : (g > 0)
        · rw [if_pos branch16] at h15
          by_cases branch17 : (g1 > 0)
          · rw [if_pos branch17] at h16
            by_cases branch18 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch18] at h8
              by_cases branch19 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch19] at h13
                by_cases branch20 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch20] at h20
                  clear * - branch18 branch1 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch20)] at h20
                  clear * - branch17 branch16 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h8 h7 h6 h5 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch19)] at h13
                by_cases branch21 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch21] at h20
                  clear * - branch19 branch16 branch1 premise0 h34 h33 h31 h30 h29 h28 h26 h20 h18 h17 h16 h15 h13 h12 h10 h8 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch21)] at h20
                  clear * - branch21 branch17 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h13 h12 h11 h4 h0
                  omega
            · rw [max_eq_left (le_of_not_ge branch18)] at h8
              by_cases branch22 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch22] at h13
                by_cases branch23 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch23] at h20
                  clear * - branch18 branch15 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch23)] at h20
                  clear * - branch17 h34 h33 h31 h30 h29 h28 h26 h20 h19 h16 h12 h8 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch22)] at h13
                by_cases branch24 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch24] at h20
                  clear * - branch22 branch16 branch1 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch24)] at h20
                  clear * - branch24 branch17 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h13 h12 h11 h4 h0
                  omega
          · rw [if_neg branch17] at h16
            clear * - branch17 branch0 h9
            omega
        · rw [if_neg branch16] at h15
          by_cases branch25 : (g1 > 0)
          · rw [if_pos branch25] at h16
            by_cases branch26 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch26] at h8
              by_cases branch27 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch27] at h13
                clear * - branch27 branch16 branch15 branch1 h33 h15 h7 h6 h5
                omega
              · rw [max_eq_left (le_of_not_ge branch27)] at h13
                by_cases branch28 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch28] at h20
                  clear * - branch26 branch1 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch28)] at h20
                  clear * - branch28 branch25 branch16 h19 h11
                  omega
            · rw [max_eq_left (le_of_not_ge branch26)] at h8
              by_cases branch29 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch29] at h13
                clear * - branch29 branch26 branch16 branch15 h33 h15 h7 h6 h5
                omega
              · rw [max_eq_left (le_of_not_ge branch29)] at h13
                by_cases branch30 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch30] at h20
                  clear * - branch26 branch15 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch30)] at h20
                  clear * - branch30 branch25 branch16 h19 h11
                  omega
          · rw [if_neg branch25] at h16
            clear * - branch25 branch0 h9
            omega
      · clear h22
        by_cases branch31 : (g > 0)
        · rw [if_pos branch31] at h15
          by_cases branch32 : (g1 > 0)
          · rw [if_pos branch32] at h16
            by_cases branch33 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch33] at h8
              clear * - branch33 branch31 branch15 h6 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch33)] at h8
              by_cases branch34 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch34] at h13
                by_cases branch35 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch35] at h20
                  clear * - branch31 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch35)] at h20
                  clear * - branch32 h34 h33 h31 h30 h29 h28 h26 h20 h19 h16 h12 h8 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch34)] at h13
                by_cases branch36 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch36] at h20
                  clear * - branch34 branch31 branch15 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch36)] at h20
                  clear * - branch36 branch34 branch32 branch15 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h11 h7 h6 h5 h0
                  omega
          · rw [if_neg branch32] at h16
            clear * - branch32 branch0 h9
            omega
        · rw [if_neg branch31] at h15
          by_cases branch37 : (g1 > 0)
          · rw [if_pos branch37] at h16
            by_cases branch38 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch38] at h8
              clear * - branch38 branch15 h16 h12 h6 h4 h3
              omega
            · rw [max_eq_left (le_of_not_ge branch38)] at h8
              by_cases branch39 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch39] at h13
                by_cases branch40 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch40] at h20
                  by_cases branch41 : (wp ≤ (g1 + yd))
                  · rw [min_eq_left branch41] at h21
                    by_cases branch42 : (kap ≤ j)
                    · rw [min_eq_left branch42] at h27
                      clear * - h34 h33 h31 h30 h29 h28 h27 h26 h25 h23 h20 h16 h12 h10 h4 h3 h0
                      exact term_six_small_cut_37 o g a k loss R g1 zz e2 wp zd kap w fw x sc cost charge h34 h33 h31 h30 h29 h28 h27 h26 h25 h23 h20 h16 h12 h10 h4 h3 h0
                    · rw [min_eq_right (le_of_not_ge branch42)] at h27
                      clear * - branch37 h34 h33 h31 h30 h29 h28 h27 h26 h25 h24 h20 h16 h12 h10 h8 h0
                      omega
                  · rw [min_eq_right (le_of_not_ge branch41)] at h21
                    clear * - branch37 branch31 h21 h19 h11
                    omega
                · rw [min_eq_right (le_of_not_ge branch40)] at h20
                  clear * - branch40 branch37 branch31 h19 h11
                  omega
              · rw [max_eq_left (le_of_not_ge branch39)] at h13
                by_cases branch43 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch43] at h20
                  clear * - branch39 branch15 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h3 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch43)] at h20
                  clear * - branch43 branch37 branch31 h19 h11
                  omega
          · rw [if_neg branch37] at h16
            clear * - branch37 branch0 h9
            omega
  · clear h2
    by_cases branch44 : (ep > (th - m))
    · have premise44 := h14 branch44
      clear h14
      by_cases branch45 : (m > 0)
      · have premise45 := h22 branch45
        clear h22
        by_cases branch46 : (g > 0)
        · rw [if_pos branch46] at h15
          by_cases branch47 : (g1 > 0)
          · rw [if_pos branch47] at h16
            by_cases branch48 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch48] at h8
              by_cases branch49 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch49] at h13
                by_cases branch50 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch50] at h20
                  clear * - branch49 premise44 branch0 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h4 h1 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch50)] at h20
                  clear * - branch50 branch47 premise44 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h11 h7 h6 h5 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch49)] at h13
                by_cases branch51 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch51] at h20
                  by_cases branch52 : (wp ≤ (g1 + yd))
                  · rw [min_eq_left branch52] at h21
                    by_cases branch53 : (kap ≤ j)
                    · rw [min_eq_left branch53] at h27
                      clear * - branch53 branch47 premise44 branch44 h34 h33 h31 h30 h29 h28 h26 h24 h23 h20 h16 h12 h10 h7 h6 h0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch53)] at h27
                      by_cases branch54 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                      · rw [min_eq_left branch54] at premise45
                        clear * - branch54 branch49 branch46 premise44 h34 h33 h31 h30 h29 h28 h26 h20 h18 h17 h16 h15 h13 h10 h7 h6 h5 h0
                        omega
                      · rw [min_eq_right (le_of_not_ge branch54)] at premise45
                        by_cases branch55 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                        · rw [min_eq_left branch55] at premise45
                          clear * - branch46 premise45 branch44 h33 h7 h6 h4
                          omega
                        · rw [min_eq_right (le_of_not_ge branch55)] at premise45
                          clear * - branch47 premise45 premise44 branch0 h34 h33 h31 h30 h29 h28 h26 h21 h18 h17 h16 h13 h12 h11 h8 h6 h1
                          exact term_six_small_cut_49 o g a m k P loss R th pb g1 zz e2 wp zd fw x sc cost charge branch47 premise45 premise44 branch0 h34 h33 h31 h30 h29 h28 h26 h21 h18 h17 h16 h13 h12 h11 h8 h6 h1
                  · rw [min_eq_right (le_of_not_ge branch52)] at h21
                    clear * - branch52 branch47 branch46 h34 h33 h31 h30 h29 h28 h26 h19 h18 h17 h16 h13 h12 h4 h0
                    omega
                · rw [min_eq_right (le_of_not_ge branch51)] at h20
                  clear * - branch51 branch49 branch47 branch45 premise44 h34 h33 h31 h30 h29 h28 h26 h19 h18 h17 h16 h15 h13 h12 h11 h7 h6 h5 h0
                  omega
            · rw [max_eq_left (le_of_not_ge branch48)] at h8
              clear * - branch48 branch46 branch44 h7 h6 h4
              omega
          · rw [if_neg branch47] at h16
            by_cases branch56 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch56] at h8
              by_cases branch57 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch57] at h13
                clear * - branch47 branch46 premise44 branch44 h34 h33 h31 h30 h29 h28 h26 h18 h17 h16 h15 h13 h12 h7 h6 h5 h4 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch57)] at h13
                clear * - branch57 branch47 branch46 branch45 premise44 h34 h33 h31 h30 h29 h28 h26 h18 h17 h16 h15 h13 h12 h7 h6 h5 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch56)] at h8
              clear * - branch56 branch46 branch44 h7 h6 h4
              omega
        · rw [if_neg branch46] at h15
          by_cases branch58 : (g1 > 0)
          · rw [if_pos branch58] at h16
            by_cases branch59 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch59] at h8
              by_cases branch60 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch60] at h13
                clear * - branch60 branch58 branch46 premise44 h34 h33 h31 h30 h29 h28 h26 h16 h15 h12 h8 h7 h6 h5 h4 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch60)] at h13
                by_cases branch61 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch61] at h20
                  by_cases branch62 : (wp ≤ (g1 + yd))
                  · rw [min_eq_left branch62] at h21
                    by_cases branch63 : (kap ≤ j)
                    · rw [min_eq_left branch63] at h27
                      clear * - branch63 premise44 branch44 h34 h33 h31 h30 h29 h28 h26 h24 h23 h18 h17 h16 h13 h12 h7 h6 h1 h0
                      omega
                    · rw [min_eq_right (le_of_not_ge branch63)] at h27
                      by_cases branch64 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
                      · rw [min_eq_left branch64] at premise45
                        clear * - branch64 branch58 branch46 premise44 h16 h15 h6 h5
                        omega
                      · rw [min_eq_right (le_of_not_ge branch64)] at premise45
                        by_cases branch65 : (3 ≤ (a + 3 + zz + (4 * (R - g1))))
                        · rw [min_eq_left branch65] at premise45
                          clear * - branch58 premise45 premise44 branch44 h33 h21 h18 h17 h16 h13 h12 h11 h7 h6
                          omega
                        · rw [min_eq_right (le_of_not_ge branch65)] at premise45
                          clear * - branch58 premise45 premise44 branch0 h34 h33 h31 h30 h29 h28 h26 h21 h18 h17 h16 h13 h12 h11 h8 h6 h1
                          exact term_six_small_cut_60 o g a m k P loss R th pb g1 zz e2 wp zd fw x sc cost charge branch58 premise45 premise44 branch0 h34 h33 h31 h30 h29 h28 h26 h21 h18 h17 h16 h13 h12 h11 h8 h6 h1
                  · rw [min_eq_right (le_of_not_ge branch62)] at h21
                    clear * - branch58 branch46 h21 h19 h11
                    omega
                · rw [min_eq_right (le_of_not_ge branch61)] at h20
                  clear * - branch61 branch58 branch46 h19 h11
                  omega
            · rw [max_eq_left (le_of_not_ge branch59)] at h8
              clear * - branch59 branch45 branch44 h7
              omega
          · rw [if_neg branch58] at h16
            by_cases branch66 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch66] at h8
              by_cases branch67 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch67] at h13
                clear * - branch58 branch46 branch45 premise44 h34 h33 h31 h30 h29 h28 h26 h18 h17 h16 h15 h13 h12 h7 h6 h5 h4 h0
                omega
              · rw [max_eq_left (le_of_not_ge branch67)] at h13
                clear * - branch67 branch58 branch45 premise44 h34 h33 h31 h30 h29 h28 h26 h18 h17 h16 h15 h13 h12 h7 h6 h5 h3 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch66)] at h8
              clear * - branch66 branch44 h7 h6 h4 h3
              omega
      · clear h22
        clear * - branch45 branch44 h7 h6 h4 h3
        omega
    · clear h14
      by_cases branch68 : (m > 0)
      · have premise68 := h22 branch68
        clear h22
        by_cases branch69 : (g > 0)
        · rw [if_pos branch69] at h15
          by_cases branch70 : (g1 > 0)
          · rw [if_pos branch70] at h16
            by_cases branch71 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch71] at h8
              by_cases branch72 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch72] at h13
                by_cases branch73 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch73] at h20
                  clear * - branch71 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch73)] at h20
                  clear * - branch73 branch70 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h11 h8 h7 h6 h5 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch72)] at h13
                by_cases branch74 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch74] at h20
                  clear * - branch72 branch69 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch74)] at h20
                  clear * - branch74 branch70 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h13 h12 h11 h4 h0
                  omega
            · rw [max_eq_left (le_of_not_ge branch71)] at h8
              by_cases branch75 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch75] at h13
                by_cases branch76 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch76] at h20
                  clear * - branch71 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch76)] at h20
                  clear * - branch70 h34 h33 h31 h30 h29 h28 h26 h20 h19 h16 h12 h8 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch75)] at h13
                by_cases branch77 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch77] at h20
                  clear * - branch75 branch69 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch77)] at h20
                  clear * - branch77 branch70 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h13 h12 h11 h4 h0
                  omega
          · rw [if_neg branch70] at h16
            by_cases branch78 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch78] at h8
              by_cases branch79 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch79] at h13
                by_cases branch80 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch80] at h20
                  clear * - branch70 branch69 h34 h33 h31 h30 h29 h28 h26 h20 h18 h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch80)] at h20
                  clear * - branch69 h34 h33 h31 h30 h29 h28 h26 h23 h20 h19 h18 h17 h16 h15 h13 h12 h9 h8 h7 h6 h5 h4 h0
                  exact term_six_small_cut_77 o g a h yy m k P loss R th ep pb g1 zz e2 wp yd kap fw x sc cost charge branch69 h34 h33 h31 h30 h29 h28 h26 h23 h20 h19 h18 h17 h16 h15 h13 h12 h9 h8 h7 h6 h5 h4 h0
              · rw [max_eq_left (le_of_not_ge branch79)] at h13
                by_cases branch81 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch81] at h20
                  clear * - branch79 branch69 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch81)] at h20
                  clear * - branch79 branch69 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h9 h7 h6 h5 h0
                  omega
            · rw [max_eq_left (le_of_not_ge branch78)] at h8
              by_cases branch82 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch82] at h13
                by_cases branch83 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch83] at h20
                  clear * - branch78 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch83)] at h20
                  clear * - h34 h33 h31 h30 h29 h28 h26 h23 h20 h19 h16 h12 h9 h8 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch82)] at h13
                by_cases branch84 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch84] at h20
                  clear * - branch69 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch84)] at h20
                  clear * - branch82 branch69 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h9 h7 h6 h5 h0
                  omega
        · rw [if_neg branch69] at h15
          by_cases branch85 : (g1 > 0)
          · rw [if_pos branch85] at h16
            by_cases branch86 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch86] at h8
              by_cases branch87 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch87] at h13
                clear * - branch87 branch69 branch68 branch44 h33 h15 h7 h6 h5
                omega
              · rw [max_eq_left (le_of_not_ge branch87)] at h13
                by_cases branch88 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch88] at h20
                  clear * - branch86 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch88)] at h20
                  clear * - branch88 branch85 branch69 h19 h11
                  omega
            · rw [max_eq_left (le_of_not_ge branch86)] at h8
              by_cases branch89 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch89] at h13
                clear * - branch89 branch86 branch69 branch68 h33 h15 h7 h6 h5
                omega
              · rw [max_eq_left (le_of_not_ge branch89)] at h13
                by_cases branch90 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch90] at h20
                  clear * - branch86 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch90)] at h20
                  clear * - branch90 branch85 branch69 h19 h11
                  omega
          · rw [if_neg branch85] at h16
            by_cases branch91 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch91] at h8
              by_cases branch92 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch92] at h13
                clear * - branch92 branch69 branch68 branch44 h33 h15 h7 h6 h5
                omega
              · rw [max_eq_left (le_of_not_ge branch92)] at h13
                by_cases branch93 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch93] at h20
                  clear * - branch85 branch68 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h18 h17 h16 h13 h12 h10 h7 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch93)] at h20
                  clear * - branch69 branch68 branch44 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h13 h12 h9 h7 h6 h0
                  omega
            · rw [max_eq_left (le_of_not_ge branch91)] at h8
              by_cases branch94 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch94] at h13
                clear * - branch94 branch91 branch69 branch68 h33 h15 h7 h6 h5
                omega
              · rw [max_eq_left (le_of_not_ge branch94)] at h13
                by_cases branch95 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch95] at h20
                  clear * - branch91 branch85 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h18 h17 h16 h13 h12 h10 h6 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch95)] at h20
                  clear * - branch91 branch69 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h13 h12 h9 h6 h0
                  omega
      · clear h22
        by_cases branch96 : (g > 0)
        · rw [if_pos branch96] at h15
          by_cases branch97 : (g1 > 0)
          · rw [if_pos branch97] at h16
            by_cases branch98 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch98] at h8
              clear * - branch98 branch96 branch68 h6 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch98)] at h8
              by_cases branch99 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch99] at h13
                by_cases branch100 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch100] at h20
                  clear * - branch96 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch100)] at h20
                  clear * - branch97 h34 h33 h31 h30 h29 h28 h26 h20 h19 h16 h12 h8 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch99)] at h13
                by_cases branch101 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch101] at h20
                  clear * - branch99 branch96 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch101)] at h20
                  clear * - branch101 branch99 branch97 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h11 h7 h6 h5 h0
                  omega
          · rw [if_neg branch97] at h16
            by_cases branch102 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch102] at h8
              clear * - branch102 branch96 branch68 h6 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch102)] at h8
              by_cases branch103 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch103] at h13
                by_cases branch104 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch104] at h20
                  clear * - branch96 h34 h33 h31 h30 h29 h28 h26 h20 h16 h12 h10 h8 h4 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch104)] at h20
                  clear * - h34 h33 h31 h30 h29 h28 h26 h23 h20 h19 h16 h12 h9 h8 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch103)] at h13
                by_cases branch105 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch105] at h20
                  clear * - branch103 branch96 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch105)] at h20
                  clear * - branch103 branch96 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h19 h16 h15 h12 h9 h8 h7 h6 h5 h0
                  omega
        · rw [if_neg branch96] at h15
          by_cases branch106 : (g1 > 0)
          · rw [if_pos branch106] at h16
            by_cases branch107 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch107] at h8
              clear * - branch107 branch68 h16 h12 h6 h4 h3
              omega
            · rw [max_eq_left (le_of_not_ge branch107)] at h8
              by_cases branch108 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch108] at h13
                by_cases branch109 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch109] at h20
                  by_cases branch110 : (wp ≤ (g1 + yd))
                  · rw [min_eq_left branch110] at h21
                    by_cases branch111 : (kap ≤ j)
                    · rw [min_eq_left branch111] at h27
                      clear * - h34 h33 h31 h30 h29 h28 h27 h26 h25 h23 h20 h16 h12 h10 h4 h3 h0
                      exact term_six_small_cut_107 o g a k loss R g1 zz e2 wp zd kap w fw x sc cost charge h34 h33 h31 h30 h29 h28 h27 h26 h25 h23 h20 h16 h12 h10 h4 h3 h0
                    · rw [min_eq_right (le_of_not_ge branch111)] at h27
                      clear * - branch111 branch106 h34 h33 h31 h30 h29 h28 h26 h24 h23 h16 h12 h8 h0
                      omega
                  · rw [min_eq_right (le_of_not_ge branch110)] at h21
                    clear * - branch106 branch96 h21 h19 h11
                    omega
                · rw [min_eq_right (le_of_not_ge branch109)] at h20
                  clear * - branch109 branch106 branch96 h19 h11
                  omega
              · rw [max_eq_left (le_of_not_ge branch108)] at h13
                by_cases branch112 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch112] at h20
                  clear * - branch108 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h16 h15 h12 h10 h8 h7 h6 h5 h3 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch112)] at h20
                  clear * - branch112 branch106 branch96 h19 h11
                  omega
          · rw [if_neg branch106] at h16
            by_cases branch113 : (0 ≤ ((2 * m) - th))
            · rw [max_eq_right branch113] at h8
              by_cases branch114 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch114] at h13
                by_cases branch115 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch115] at h20
                  clear * - branch68 h34 h33 h31 h30 h29 h28 h26 h23 h20 h16 h12 h10 h8 h6 h4 h3 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch115)] at h20
                  clear * - h34 h33 h31 h30 h29 h28 h26 h23 h20 h19 h18 h17 h16 h15 h13 h12 h9 h8 h7 h6 h5 h4 h3 h0
                  exact term_six_small_cut_114 o g a h yy m k P loss R th ep pb g1 zz e2 wp yd kap fw x sc cost charge h34 h33 h31 h30 h29 h28 h26 h23 h20 h19 h18 h17 h16 h15 h13 h12 h9 h8 h7 h6 h5 h4 h3 h0
              · rw [max_eq_left (le_of_not_ge branch114)] at h13
                clear * - branch114 branch113 branch68 h33 h15 h7 h6 h5 h3
                omega
            · rw [max_eq_left (le_of_not_ge branch113)] at h8
              by_cases branch116 : (0 ≤ (th - ep - h - 0))
              · rw [max_eq_right branch116] at h13
                by_cases branch117 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch117] at h20
                  clear * - h34 h33 h31 h30 h29 h28 h26 h23 h20 h16 h12 h10 h8 h4 h3 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch117)] at h20
                  clear * - h34 h33 h31 h30 h29 h28 h26 h23 h20 h19 h16 h12 h9 h8 h4 h0
                  omega
              · rw [max_eq_left (le_of_not_ge branch116)] at h13
                by_cases branch118 : ((g + zd) ≤ (g1 + yd))
                · rw [min_eq_left branch118] at h20
                  clear * - branch116 branch106 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h18 h17 h16 h15 h13 h12 h10 h7 h6 h5 h3 h0
                  omega
                · rw [min_eq_right (le_of_not_ge branch118)] at h20
                  clear * - branch116 branch68 h34 h33 h31 h30 h29 h28 h26 h20 h19 h18 h17 h16 h15 h13 h12 h9 h7 h6 h5 h3 h0
                  omega

theorem term_six_fourth_den (o g a k P R g1 zz e2 wp zd yd kap j w fw x v sc en bn : ℤ)
    (h0 : (o ≥ 0))
    (h1 : ((zz = 0) ∨ (zz = 1)))
    (h2 : (zd ≥ 0))
    (h3 : (o = ((2 * e2) + zz)))
    (h4 : (P = (e2 + (2 * wp))))
    (h5 : (P ≥ 0))
    (h6 : (yd ≥ 0))
    (h7 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h8 : (k = (2 * kap)))
    (h9 : (j = (a + (2 * R))))
    (h10 : (fw = (w - o - g)))
    (h11 : (fw = (wp + (R - g1))))
    (h12 : (j ≥ (min kap w)))
    (h13 : (x = (e2 + wp)))
    (h14 : (v = (kap - (2 * x))))
    (h15 : (sc = ((k + R) - g1)))
    (h16 : (en = (max 0 (g1 - (3 * x)))))
    (h17 : (bn = (max 0 (-v))))
    (h18 : (a ≥ 1))
    (h19 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h20 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + zd + a + (2 * (g1 - (3 * x))) + (2 * sc) + (-v)))) := by
  by_cases branch0 : (wp ≤ (g1 + yd))
  · rw [min_eq_left branch0] at h7
    by_cases branch1 : (kap ≤ w)
    · rw [min_eq_left branch1] at h12
      by_cases branch2 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch2] at h16
        by_cases branch3 : (0 ≤ (-v))
        · rw [max_eq_right branch3] at h17
          clear * - branch3 h20 h19 h18 h17 h16 h2 h1
          omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h17
          clear * - h20 h19 h18 h17 h16 h15 h14 h13 h12 h9 h8 h5 h4 h3 h2 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h16
        clear * - h20 h16
        omega
    · rw [min_eq_right (le_of_not_ge branch1)] at h12
      by_cases branch4 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch4] at h16
        by_cases branch5 : (0 ≤ (-v))
        · rw [max_eq_right branch5] at h17
          clear * - branch5 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h3 h2
          omega
        · rw [max_eq_left (le_of_not_ge branch5)] at h17
          clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h3 h2 h1
          omega
      · rw [max_eq_left (le_of_not_ge branch4)] at h16
        clear * - h20 h16
        omega
  · rw [min_eq_right (le_of_not_ge branch0)] at h7
    by_cases branch6 : (kap ≤ w)
    · rw [min_eq_left branch6] at h12
      by_cases branch7 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch7] at h16
        clear * - branch0 h20 h16 h13 h6 h5 h4 h3 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h16
        clear * - h20 h16
        omega
    · rw [min_eq_right (le_of_not_ge branch6)] at h12
      by_cases branch8 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch8] at h16
        clear * - branch0 h20 h16 h13 h6 h5 h4 h3 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch8)] at h16
        clear * - h20 h16
        omega

theorem term_six_fourth_num (o a h yy g1 zz e2 wp yd x v sc en bn : ℤ)
    (h0 : (o ≥ 0))
    (h1 : ((a + h) = ((2 * o) + yy)))
    (h2 : ((yy = 0) ∨ (yy = 1)))
    (h3 : (o = ((2 * e2) + zz)))
    (h4 : (zz = (if (g1 > 0) then 1 else 0)))
    (h5 : (wp ≥ 0))
    (h6 : (yd ≥ 0))
    (h7 : (x = (e2 + wp)))
    (h8 : (en = (max 0 (g1 - (3 * x)))))
    (h9 : (bn = (max 0 (-v))))
    (h10 : (h ≥ 2))
    (h11 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h12 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h4
    by_cases branch1 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch1] at h8
      by_cases branch2 : (0 ≤ (-v))
      · rw [max_eq_right branch2] at h9
        clear * - branch2 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h9
        clear * - branch2 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h8
      clear * - h12 h8
      omega
  · rw [if_neg branch0] at h4
    by_cases branch3 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch3] at h8
      clear * - branch0 h12 h8 h7 h5 h4 h3 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch3)] at h8
      clear * - h12 h8
      omega

theorem term_six_log_near_first (o g a h yy m k P loss R th ep pb g1 zz e2 wp zd kap j w fw x v sc cost : ℤ)
    (h0 : ((a + h) = ((2 * o) + yy)))
    (h1 : (th = (o + (2 * g))))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h5 : (zd ≥ 0))
    (h6 : (o = ((2 * e2) + zz)))
    (h7 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h8 : (yy = (if (g > 0) then 1 else 0)))
    (h9 : (zz = (if (g1 > 0) then 1 else 0)))
    (h10 : (wp ≥ 0))
    (h11 : (P = (e2 + (2 * wp))))
    (h12 : (P ≥ (g - 0 - R - pb)))
    (h13 : (k = (2 * kap)))
    (h14 : (j = (a + (2 * R))))
    (h15 : (fw = (w - o - g)))
    (h16 : (fw = (wp + (R - g1))))
    (h17 : (w ≥ (min kap j)))
    (h18 : (x = (e2 + wp)))
    (h19 : (v = (kap - (2 * x))))
    (h20 : (sc = ((k + R) - g1)))
    (h21 : (cost = (loss - k)))
    (h22 : (loss = (-(o + (2 * fw)))))
    (h23 : (a ≥ 1))
    (h24 : (h ≥ 2))
    (h25 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h26 : (g1 > 0))
    : (((g1 + 7) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_cases branch0 : (g > 0)
  · rw [if_pos branch0] at h8
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h9
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h4
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h7
          by_cases branch4 : (kap ≤ j)
          · rw [min_eq_left branch4] at h17
            clear * - h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at h17
            clear * - h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h9 h7 h6 h5 h4 h3 h2 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h7
          by_cases branch5 : (kap ≤ j)
          · rw [min_eq_left branch5] at h17
            clear * - branch0 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h10 h9 h8 h7 h5 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch5)] at h17
            clear * - h25 h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h9 h7 h6 h5 h4 h2 h1
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h4
        clear * - h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h13 h10 h9 h8 h6 h5 h4 h0
        omega
    · rw [if_neg branch1] at h9
      clear * - branch1 h26
      omega
  · rw [if_neg branch0] at h8
    by_cases branch6 : (g1 > 0)
    · rw [if_pos branch6] at h9
      by_cases branch7 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch7] at h4
        by_cases branch8 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch8] at h7
          clear * - branch8 branch7 branch0 h25 h24 h22 h21 h20 h19 h18 h16 h13 h12 h11 h10 h9 h8 h7 h5 h4 h3 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch8)] at h7
          by_cases branch9 : (kap ≤ j)
          · rw [min_eq_left branch9] at h17
            clear * - h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h11 h10 h9 h8 h7 h5 h4 h2 h1 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch9)] at h17
            clear * - h25 h23 h22 h21 h20 h19 h18 h17 h16 h15 h14 h13 h12 h11 h9 h7 h6 h5 h4 h2 h1
            omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h4
        clear * - h26 h25 h24 h23 h22 h21 h20 h19 h18 h16 h13 h10 h9 h8 h6 h5 h4 h0
        omega
    · rw [if_neg branch6] at h9
      clear * - branch6 h26
      omega

theorem term_six_log_near_second (o g a h yy m k loss R th g1 zz e2 wp Pi zd yd kap j w fw x sc cost : ℤ)
    (h0 : ((a + h) = ((2 * o) + yy)))
    (h1 : (th = (o + (2 * g))))
    (h2 : (m ≤ (2 * th)))
    (h3 : (zd ≥ 0))
    (h4 : (o = ((2 * e2) + zz)))
    (h5 : (yy = (if (g > 0) then 1 else 0)))
    (h6 : (zz = (if (g1 > 0) then 1 else 0)))
    (h7 : (wp ≥ 0))
    (h8 : (yd ≥ 0))
    (h9 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h10 : (Pi = (max a (max ((4 * m) - 1) (((2 * m) + a) - h)))))
    (h11 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h12 : (k = (2 * kap)))
    (h13 : (j = (a + (2 * R))))
    (h14 : (fw = (w - o - g)))
    (h15 : (fw = (wp + (R - g1))))
    (h16 : (j ≥ (min kap w)))
    (h17 : (x = (e2 + wp)))
    (h18 : (sc = ((k + R) - g1)))
    (h19 : (cost = (loss - k)))
    (h20 : (loss = (-(o + (2 * fw)))))
    (h21 : (a ≥ 1))
    (h22 : (h ≥ 2))
    (h23 : ((11 + a + zz + (4 * sc)) ≥ 29))
    : (((g1 + 7) - (3 * x) - (1 * (kap - cost))) ≤ ((g1 + yd) - wp)) := by
  by_cases branch0 : (g > 0)
  · rw [if_pos branch0] at h5
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h6
      by_cases branch2 : ((g + zd) ≤ (g1 + yd))
      · rw [min_eq_left branch2] at h9
        by_cases branch3 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch3] at h10
          by_cases branch4 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch4] at h10
            clear * - branch4 branch3 branch0 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h10
            clear * - branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h10
          by_cases branch5 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch5] at h10
            clear * - branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h3 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch5)] at h10
            clear * - branch5 branch3 branch0 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h3 h0
            omega
      · rw [min_eq_right (le_of_not_ge branch2)] at h9
        by_cases branch6 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch6] at h10
          by_cases branch7 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch7] at h10
            clear * - branch7 branch6 branch1 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch7)] at h10
            clear * - branch1 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch6)] at h10
          by_cases branch8 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch8] at h10
            by_cases branch9 : (kap ≤ w)
            · rw [min_eq_left branch9] at h16
              clear * - branch1 h23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h9 h8 h6 h5 h4 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch9)] at h16
              clear * - branch9 branch1 branch0 h22 h21 h20 h19 h17 h16 h15 h14 h13 h12 h9 h8 h6 h5 h4 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch8)] at h10
            clear * - branch8 branch6 branch1 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h0
            omega
    · rw [if_neg branch1] at h6
      by_cases branch10 : ((g + zd) ≤ (g1 + yd))
      · rw [min_eq_left branch10] at h9
        by_cases branch11 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch11] at h10
          by_cases branch12 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch12] at h10
            clear * - branch12 branch11 branch10 branch1 branch0 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h9 h6 h5 h4 h3 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch12)] at h10
            clear * - branch10 branch1 branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h6 h5 h4 h3 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch11)] at h10
          by_cases branch13 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch13] at h10
            clear * - branch10 branch1 branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h6 h5 h4 h3 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch13)] at h10
            clear * - branch13 branch11 branch10 branch1 branch0 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h6 h5 h4 h3 h0
            omega
      · rw [min_eq_right (le_of_not_ge branch10)] at h9
        by_cases branch14 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch14] at h10
          by_cases branch15 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch15] at h10
            clear * - branch15 branch14 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch15)] at h10
            clear * - h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch14)] at h10
          by_cases branch16 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch16] at h10
            by_cases branch17 : (kap ≤ w)
            · rw [min_eq_left branch17] at h16
              clear * - branch1 h23 h22 h21 h20 h19 h18 h17 h16 h15 h13 h12 h8 h7 h6 h5 h4 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch17)] at h16
              clear * - branch17 branch1 branch0 h22 h21 h20 h19 h17 h16 h15 h14 h13 h12 h8 h7 h6 h5 h4 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch16)] at h10
            clear * - branch16 branch14 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
  · rw [if_neg branch0] at h5
    by_cases branch18 : (g1 > 0)
    · rw [if_pos branch18] at h6
      by_cases branch19 : ((g + zd) ≤ (g1 + yd))
      · rw [min_eq_left branch19] at h9
        by_cases branch20 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch20] at h10
          by_cases branch21 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch21] at h10
            clear * - branch21 branch20 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch21)] at h10
            clear * - h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch20)] at h10
          by_cases branch22 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch22] at h10
            clear * - branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch22)] at h10
            clear * - branch22 branch20 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
      · rw [min_eq_right (le_of_not_ge branch19)] at h9
        by_cases branch23 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch23] at h10
          by_cases branch24 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch24] at h10
            clear * - branch24 branch23 branch18 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch24)] at h10
            clear * - branch18 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch23)] at h10
          by_cases branch25 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch25] at h10
            clear * - branch18 branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch25)] at h10
            clear * - branch25 branch23 branch18 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h9 h8 h6 h5 h4 h0
            omega
    · rw [if_neg branch18] at h6
      by_cases branch26 : ((g + zd) ≤ (g1 + yd))
      · rw [min_eq_left branch26] at h9
        by_cases branch27 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch27] at h10
          by_cases branch28 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch28] at h10
            clear * - branch28 branch27 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch28)] at h10
            clear * - h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch27)] at h10
          by_cases branch29 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch29] at h10
            clear * - branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch29)] at h10
            clear * - branch29 branch27 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
      · rw [min_eq_right (le_of_not_ge branch26)] at h9
        by_cases branch30 : (((4 * m) - 1) ≤ (((2 * m) + a) - h))
        · rw [max_eq_right branch30] at h10
          by_cases branch31 : (a ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch31] at h10
            clear * - branch31 branch30 h23 h22 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch31)] at h10
            clear * - h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch30)] at h10
          by_cases branch32 : (a ≤ ((4 * m) - 1))
          · rw [max_eq_right branch32] at h10
            clear * - branch0 h23 h22 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          · rw [max_eq_left (le_of_not_ge branch32)] at h10
            clear * - branch32 branch30 h23 h21 h20 h19 h18 h17 h15 h12 h11 h10 h8 h7 h6 h5 h4 h0
            omega

theorem term_six_log_zero_plus (o g a h yy m k loss R th ep g1 zz e2 wp kap fw x sc cost : ℤ)
    (h0 : (g ≥ 0))
    (h1 : ((a + h) = ((2 * o) + yy)))
    (h2 : (th = (o + (2 * g))))
    (h3 : (m ≥ 0))
    (h4 : (ep = ((m + 1) / 2)))
    (h5 : (o = ((2 * e2) + zz)))
    (h6 : ((a + (2 * R)) ≥ ((min ep (th - m)) - 0)))
    (h7 : (yy = (if (g > 0) then 1 else 0)))
    (h8 : (zz = (if (g1 > 0) then 1 else 0)))
    (h9 : (wp ≥ 0))
    (h10 : ((m > 0) → (((a + 4) - (4 * m)) ≥ (min 3 (min ((3 + h) - (2 * m)) (a + 3 + zz + (4 * (R - g1))))))))
    (h11 : (k = (2 * kap)))
    (h12 : (fw = (wp + (R - g1))))
    (h13 : (x = (e2 + wp)))
    (h14 : (cost = (loss - k)))
    (h15 : (loss = (-(o + (2 * fw)))))
    (h16 : (a ≥ 1))
    (h17 : (h ≥ 2))
    (h18 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h19 : (g1 = 0))
    : ((((g1 + 7) - (3 * x) - (1 * (kap - cost))) + ((3 * kap) - (2 * x) - sc - zz)) ≤ 0) := by
  by_cases branch0 : (m > 0)
  · have premise0 := h10 branch0
    clear h10
    by_cases branch1 : (g > 0)
    · rw [if_pos branch1] at h7
      by_cases branch2 : (g1 > 0)
      · rw [if_pos branch2] at h8
        clear * - branch2 h19
        omega
      · rw [if_neg branch2] at h8
        by_cases branch3 : (ep ≤ (th - m))
        · rw [min_eq_left branch3] at h6
          clear * - branch0 h19 h18 h17 h16 h15 h14 h13 h12 h11 h9 h8 h7 h6 h5 h4 h1
          omega
        · rw [min_eq_right (le_of_not_ge branch3)] at h6
          by_cases branch4 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
          · rw [min_eq_left branch4] at premise0
            by_cases branch5 : (3 ≤ ((3 + h) - (2 * m)))
            · rw [min_eq_left branch5] at premise0
              clear * - branch3 branch1 premise0 branch0 h17 h7 h4 h2 h1
              omega
            · rw [min_eq_right (le_of_not_ge branch5)] at premise0
              clear * - branch3 branch1 premise0 h19 h18 h17 h15 h14 h13 h12 h11 h9 h8 h7 h6 h5 h4 h2 h1
              omega
          · rw [min_eq_right (le_of_not_ge branch4)] at premise0
            clear * - branch4 branch1 h19 h8 h7 h6 h2 h1
            omega
    · rw [if_neg branch1] at h7
      by_cases branch6 : (g1 > 0)
      · rw [if_pos branch6] at h8
        clear * - branch6 h19
        omega
      · rw [if_neg branch6] at h8
        by_cases branch7 : (ep ≤ (th - m))
        · rw [min_eq_left branch7] at h6
          clear * - branch0 h19 h18 h17 h16 h15 h14 h13 h12 h11 h9 h8 h7 h6 h5 h4 h1
          omega
        · rw [min_eq_right (le_of_not_ge branch7)] at h6
          by_cases branch8 : (((3 + h) - (2 * m)) ≤ (a + 3 + zz + (4 * (R - g1))))
          · rw [min_eq_left branch8] at premise0
            by_cases branch9 : (3 ≤ ((3 + h) - (2 * m)))
            · rw [min_eq_left branch9] at premise0
              clear * - branch7 premise0 branch0 h17 h7 h4 h2 h1 h0
              omega
            · rw [min_eq_right (le_of_not_ge branch9)] at premise0
              clear * - branch7 premise0 h19 h18 h17 h15 h14 h13 h12 h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
              omega
          · rw [min_eq_right (le_of_not_ge branch8)] at premise0
            clear * - branch8 h19 h8 h7 h6 h2 h1 h0
            omega
  · clear h10
    by_cases branch10 : (g > 0)
    · rw [if_pos branch10] at h7
      by_cases branch11 : (g1 > 0)
      · rw [if_pos branch11] at h8
        clear * - branch11 h19
        omega
      · rw [if_neg branch11] at h8
        by_cases branch12 : (ep ≤ (th - m))
        · rw [min_eq_left branch12] at h6
          clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h9 h8 h7 h6 h5 h4 h3 h1
          omega
        · rw [min_eq_right (le_of_not_ge branch12)] at h6
          clear * - branch12 branch10 branch0 h17 h16 h7 h4 h2 h1
          omega
    · rw [if_neg branch10] at h7
      by_cases branch13 : (g1 > 0)
      · rw [if_pos branch13] at h8
        clear * - branch13 h19
        omega
      · rw [if_neg branch13] at h8
        by_cases branch14 : (ep ≤ (th - m))
        · rw [min_eq_left branch14] at h6
          clear * - h19 h18 h17 h16 h15 h14 h13 h12 h11 h9 h8 h7 h6 h5 h4 h3 h1
          omega
        · rw [min_eq_right (le_of_not_ge branch14)] at h6
          clear * - branch14 branch0 h17 h16 h7 h4 h2 h1 h0
          omega

theorem term_six_log_zero_minus (o g a k loss R g1 zz e2 wp kap j w fw x sc cost : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (o = ((2 * e2) + zz)))
    (h3 : (zz = (if (g1 > 0) then 1 else 0)))
    (h4 : (wp ≥ 0))
    (h5 : (k = (2 * kap)))
    (h6 : (j = (a + (2 * R))))
    (h7 : (fw = (w - o - g)))
    (h8 : (fw = (wp + (R - g1))))
    (h9 : (kap ≥ (min j w)))
    (h10 : (x = (e2 + wp)))
    (h11 : (sc = ((k + R) - g1)))
    (h12 : (cost = (loss - k)))
    (h13 : (loss = (-(o + (2 * fw)))))
    (h14 : (a = 1))
    (h15 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h16 : (g1 = 0))
    : ((((g1 + 7) - (3 * x) - (1 * (kap - cost))) + (-((3 * kap) - (2 * x) - sc - zz))) ≤ 0) := by
  by_cases branch0 : (g1 > 0)
  · rw [if_pos branch0] at h3
    clear * - branch0 h16
    omega
  · rw [if_neg branch0] at h3
    by_cases branch1 : (j ≤ w)
    · rw [min_eq_left branch1] at h9
      clear * - h16 h15 h14 h13 h12 h11 h10 h9 h8 h6 h5 h4 h3 h2 h1
      omega
    · rw [min_eq_right (le_of_not_ge branch1)] at h9
      clear * - h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h5 h4 h3 h2 h1 h0
      omega

private theorem term_six_loss_cut_0 (o g a h yy m k P loss R th ep pb g1 zz e2 wp zd kap fw x v sc cost az orderH charge : ℤ)
    (premise0 : ((th - m - 0 - a) = (2 * R)))
    (h32 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    (h31 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h30 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h29 : (charge ≥ (g1 - orderH)))
    (h28 : (charge ≥ 0))
    (h27 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h25 : (a = 1))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h23 : (cost = (loss - k)))
    (h22 : (sc = ((k + R) - g1)))
    (h21 : (v = (kap - (2 * x))))
    (h20 : (x = (e2 + wp)))
    (h19 : (fw = (wp + (R - g1))))
    (h18 : (k = (2 * kap)))
    (h17 : (wp ≥ (g + zd)))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h14 : (P = (e2 + (2 * wp))))
    (h12 : (zz = 1))
    (h10 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h9 : (o = ((2 * e2) + zz)))
    (h8 : (zd ≥ 0))
    (h7 : ((yy = 0) ∨ (yy = 1)))
    (h6 : (loss ≤ (((2 * m) - th) + 0)))
    (h5 : (ep = ((m + 1) / 2)))
    (h4 : (m ≤ (2 * th)))
    (h3 : (th = (o + (2 * g))))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h1 : (o ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have shared_fact_3 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15 h14 h10
    omega
  have shared_fact_14 : (0 - e2) ≤ (0:ℤ) := by
    clear * - h9 h1 h12
    omega
  have shared_fact_28 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15 h10 h14
    omega
  have shared_fact_32 : (0 - e2) ≤ (0:ℤ) := by
    clear * - h9 h12 h1
    omega
  have shared_fact_36 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h10 h15 h14
    omega
  have shared_fact_40 : (0 - e2) ≤ (0:ℤ) := by
    clear * - h1 h9 h12
    omega
  have shared_fact_60 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h10 h14 h15
    omega
  have shared_fact_64 : (0 - e2) ≤ (0:ℤ) := by
    clear * - h1 h12 h9
    omega
  have shared_fact_74 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h14 h10 h15
    omega
  have shared_fact_91 : (g1 - charge - orderH) ≤ (0:ℤ) := by
    clear * - h29
    omega
  have integer_choices : (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (yy = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (yy = 1)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (yy = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (yy = 1)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (yy = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (yy = 1)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (yy = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (yy = 1)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (yy = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (yy = 1)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (yy = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (yy = 1)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (yy = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (yy = 1)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (yy = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (yy = 1)) := by
    have original_choices_0 : (((16 * az) ≤ (5 * orderH))) ∨ (((16 * az) ≥ (6 * orderH))) := by
      clear * - h32
      first | exact h32 | omega
    have original_choices_1 : ((g1 ≤ orderH)) ∨ ((g1 ≥ (2 * orderH))) := by
      clear * - h31
      first | exact h31 | omega
    have original_choices_2 : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
      clear * - h30
      first | exact h30 | omega
    have original_choices_3 : ((yy = 0)) ∨ ((yy = 1)) := by
      clear * - h7
      first | exact h7 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1 <;> rcases original_choices_2 with choice_2 | choice_2 <;> rcases original_choices_3 with choice_3 | choice_3
    · exact Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1, choice_2, choice_3⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1, choice_2, choice_3⟩)))))))))))))))
  rcases integer_choices with chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen | chosen
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h18 h12 h22 h25 h26
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h21 h12 h17 h18 h27 h20 h22
      omega
    have given_4 := shared_fact_3
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h18 h21 h27 h20 h22 h8 h12
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h12 h3 h25 premise0 h19 h9 h6 h24
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h3 h4 h12 h25 premise0 h9
      omega
    have given_8 : (0 - e2) ≤ (0:ℤ) := by
      clear * - h12 h1 h9
      omega
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h18 h23 h9 h12 h24 failed_goal h20 h19
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (1:ℤ) := by
      clear * - h5 h25 h12 chosen h9 h3 h2 premise0
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_6, given_7, given_9, given_12, given_3, given_13, given_4, given_8, given_1]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_4, given_5, given_6, given_13, given_3, given_9, given_1, given_12, given_2]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (wp) < (1:ℤ) := by
      linarith only [given_8, given_7, given_12, given_9, given_3, given_1, given_5, given_2]
    have cut_2 : (wp) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_6, given_3, given_1, given_12, given_9, given_13, given_2, given_5, given_8]
    have cut_3 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + e2 + g) < (1:ℤ) := by
      linarith only [given_1, given_9, given_12, given_3, given_2, given_6, given_5]
    have cut_4 : (R + e2 + g) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - R - wp) < (1:ℤ) := by
      linarith only [given_7, given_13, given_4]
    have cut_5 : (0 - R - wp) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (2*e2 + wp + g - R - g1) < (1:ℤ) := by
      linarith only [given_8, given_1, given_4, cut_5, cut_3, given_2, cut_2, given_9]
    have cut_6 : (2*e2 + wp + g - R - g1) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [cut_0, given_9, given_7, given_1, given_3, given_6, given_2]
    have cut_7 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_9, cut_5, given_1, given_4, given_6, given_5, cut_3, given_8, cut_0]
    have cut_8 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [cut_2, given_5, given_1, given_6, given_9, given_7, given_2, cut_1]
    have cut_9 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (R + 5*az + 3*e2 + wp + g - 2*g1) < (2:ℤ) := by
      linarith only [cut_1, given_4, given_3, cut_7, cut_3, cut_8, cut_6]
    have cut_10 : (R + 5*az + 3*e2 + wp + g - 2*g1) ≤ (1:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (2*g1 - R - 5*az - 3*e2 - wp - g) < (-1:ℤ) := by
      linarith only [cut_9, given_6, given_2, given_8, cut_4, cut_7]
    have cut_11 : (2*g1 - R - 5*az - 3*e2 - wp - g) ≤ (-2:ℤ) := by
      clear * - cut_11_strict
      omega
    linarith only [cut_10, cut_11]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h26 h22 h18 h12 h25
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h20 h17 h21 h27 h12 h18 h22
      omega
    have given_4 := shared_fact_3
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h20 h27 h18 h8 h12 h21 h22
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - premise0 h6 h3 h9 h25 h19 h12 h24
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h4 h12 premise0 h3 h9 h25
      omega
    have given_8 := shared_fact_14
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h24 h19 h9 h12 h23 h20 failed_goal h18
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (0:ℤ) := by
      clear * - h3 premise0 chosen h2 h25 h5 h9 h12
      omega
    have cut_0_strict : (0 - R) < (1:ℤ) := by
      linarith only [given_13, given_1, given_7, given_9, given_2, given_4, given_12, given_8]
    have cut_0 : (0 - R) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [given_8, given_1, given_3, given_12, given_9, given_6, given_2, given_13, given_5]
    have cut_1 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_9, given_1, given_5, given_13, given_4, given_12, given_3, given_8, given_6]
    have cut_2 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (2*e2 + wp + g - R - g1) < (2:ℤ) := by
      linarith only [given_4, given_1, given_12, given_3, given_8, given_5, given_9, given_13, given_2]
    have cut_3 : (2*e2 + wp + g - R - g1) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (g1 + e2 + (((th - ep - h - 0) + 1) / 2) - 2*R - az - kap - 2*wp) < (-2:ℤ) := by
      linarith only [given_4, given_5, given_13, given_2, given_3, given_6]
    have cut_4 : (g1 + e2 + (((th - ep - h - 0) + 1) / 2) - 2*R - az - kap - 2*wp) ≤ (-3:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : ((((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [given_5, given_3, cut_4, cut_2, cut_1, given_8, cut_3]
    have cut_5 : ((((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [cut_0, given_6, given_7, given_9, given_2, given_1, given_4]
    have cut_6 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_6, cut_5]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h29 chosen
      omega
    have given_1 : (0 - sc) ≤ (-4:ℤ) := by
      clear * - h12 h25 h26
      omega
    have given_2 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h27 h21 h12 h17 h20
      omega
    have given_4 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h12 h21 h27 h8 h20
      omega
    have given_5 : (2*R + 2*kap - sc - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h3 h6 h19 h24 h18 premise0 h9 h12 h25 h22
      omega
    have given_8 : (7*charge + 56*sc + 104*e2 + 104*wp - 56*kap) ≤ (139:ℤ) := by
      clear * - h19 h18 failed_goal h22 h23 h24 h12 h20 h9
      omega
    have given_9 : (16*az + 5*sc - 5*R - 10*kap) ≤ (0:ℤ) := by
      clear * - h18 chosen h22
      omega
    linarith only [given_8, given_9, given_0, given_2, given_4, given_5, given_1]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h29
      omega
    have given_1 : (0 - sc) ≤ (-4:ℤ) := by
      clear * - h25 h12 h26
      omega
    have given_2 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h20 h12 h17 h27 h21
      omega
    have given_4 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h27 h21 h20 h12 h8
      omega
    have given_5 : (2*R + 2*kap - sc - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h3 h18 h19 h25 h6 h24 h9 h12 premise0 h22
      omega
    have given_8 : (7*charge + 56*sc + 104*e2 + 104*wp - 56*kap) ≤ (139:ℤ) := by
      clear * - failed_goal h20 h19 h23 h24 h18 h9 h22 h12
      omega
    have given_9 : (16*az + 5*sc - 5*R - 10*kap) ≤ (0:ℤ) := by
      clear * - h22 h18 chosen
      omega
    linarith only [given_0, given_9, given_4, given_5, given_2, given_8, given_1]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h26 h18 h25 h22 h12
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h12 h20 h21 h17 h22 h18 h27
      omega
    have given_4 := shared_fact_28
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h8 h21 h12 h18 h27 h22 h20
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h9 h24 premise0 h25 h12 h19 h6 h3
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h9 premise0 h25 h3 h4 h12
      omega
    have given_8 := shared_fact_32
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - failed_goal h12 h18 h19 h20 h24 h23 h9
      omega
    have given_10 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_11 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (1:ℤ) := by
      clear * - premise0 h12 chosen h3 h2 h25 h9 h5
      omega
    have cut_0_strict : (az) < (0:ℤ) := by
      linarith only [given_5, given_1, given_10, given_3, given_6, given_2, given_9, given_11]
    have cut_0 : (az) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_5, given_4, given_11, given_1, given_3, given_10, given_9, given_13, given_6, given_2]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_13, given_8, given_12, given_5, given_3, given_9, given_6, given_1, given_2]
    have cut_2 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_9, given_7, given_11, given_1, given_2, given_6, given_10, given_5, given_4]
    have cut_3 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_9, given_10, given_2, given_11, given_7, given_5, given_6, given_1]
    have cut_4 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (2*e2 + wp + g - R - g1) < (2:ℤ) := by
      linarith only [given_13, given_3, given_10, given_5, given_9, given_2, given_1, given_8, given_11, given_4]
    have cut_5 : (2*e2 + wp + g - R - g1) ≤ (1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (R + e2 + g) < (1:ℤ) := by
      linarith only [given_3, given_5, given_6, given_1, given_9, given_2, given_12]
    have cut_6 : (R + e2 + g) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (2:ℤ) := by
      linarith only [given_3, given_8, given_5, given_6, given_1, given_13, given_12, given_2, given_9]
    have cut_7 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_10, given_6, given_3, given_2, given_9, given_1, given_11, given_7]
    have cut_8 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (R) < (4:ℤ) := by
      linarith only [given_9, cut_2, given_1, cut_8, given_4, cut_4, given_6, given_2]
    have cut_9 : (R) ≤ (3:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (kap) < (0:ℤ) := by
      linarith only [given_1, cut_6, cut_4, given_9, given_5, cut_5, cut_0]
    have cut_10 : (kap) ≤ (-1:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (0 - g1) < (11:ℤ) := by
      linarith only [cut_2, given_4, given_6, given_9, cut_8, cut_4, given_1, given_2]
    have cut_11 : (0 - g1) ≤ (10:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - g) < (4:ℤ) := by
      linarith only [cut_1, given_9, cut_2, cut_8, given_4, given_2, cut_4, given_6, given_1]
    have cut_12 : (0 - g) ≤ (3:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (2*e2 + wp + g - R - g1) < (1:ℤ) := by
      linarith only [given_1, given_4, cut_2, cut_8, cut_0, given_2, given_9, cut_4]
    have cut_13 : (2*e2 + wp + g - R - g1) ≤ (0:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_6, given_1, cut_0, cut_8, cut_2, given_9, given_4, cut_4]
    have cut_14 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (az) < (-1:ℤ) := by
      linarith only [given_6, cut_4, cut_8, given_4, given_2, cut_10, cut_2]
    have cut_15 : (az) ≤ (-2:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (wp) < (-1:ℤ) := by
      linarith only [given_2, cut_6, cut_7, cut_3, cut_10, cut_13, given_8]
    have cut_16 : (wp) ≤ (-2:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (g) < (-1:ℤ) := by
      linarith only [given_8, cut_13, cut_10, given_2, given_3, given_5, cut_6]
    have cut_17 : (g) ≤ (-2:ℤ) := by
      clear * - cut_17_strict
      omega
    have cut_18_strict : (0 - az) < (3:ℤ) := by
      linarith only [cut_11, given_2, cut_9, cut_4, cut_13]
    have cut_18 : (0 - az) ≤ (2:ℤ) := by
      clear * - cut_18_strict
      omega
    have cut_19_strict : (R) < (3:ℤ) := by
      linarith only [cut_16, cut_1, cut_14, cut_17, cut_18, given_3, given_6]
    have cut_19 : (R) ≤ (2:ℤ) := by
      clear * - cut_19_strict
      omega
    have cut_20_strict : (0 - R) < (-2:ℤ) := by
      linarith only [cut_12, given_4, cut_15, cut_4, given_2, cut_2, given_8, cut_13]
    have cut_20 : (0 - R) ≤ (-3:ℤ) := by
      clear * - cut_20_strict
      omega
    linarith only [cut_19, cut_20]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h25 h18 h26 h12 h22
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h27 h21 h17 h18 h20 h12 h22
      omega
    have given_4 := shared_fact_36
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h22 h20 h12 h18 h21 h27 h8
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h12 h19 h6 h3 h24 h25 h9 premise0
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h3 h9 premise0 h12 h4 h25
      omega
    have given_8 := shared_fact_40
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h24 h9 h19 failed_goal h23 h12 h18 h20
      omega
    have given_10 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_11 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (0:ℤ) := by
      clear * - h5 h2 chosen premise0 h12 h25 h3 h9
      omega
    have cut_0_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_6, given_5, given_1, given_11, given_2, given_4, given_10, given_9, given_7]
    have cut_0 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_11, given_7, given_9, given_5, given_6, given_1, given_2, given_10]
    have cut_1 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_9, given_6, given_3, given_1, given_7, given_11, given_2, given_10]
    have cut_2 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (2*e2 + wp + g - R - g1) < (1:ℤ) := by
      linarith only [given_2, given_10, given_11, given_9, given_5, given_1, given_8, given_4, given_13, given_3]
    have cut_3 : (2*e2 + wp + g - R - g1) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [given_9, given_6, given_2, given_8, given_3, given_5, given_1, given_13, given_12]
    have cut_4 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_10, given_5, given_1, given_8, given_13, given_11, given_4, given_3, given_6, given_9]
    have cut_5 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (g1 + az + g - R - 2*kap - 2*wp) < (-3:ℤ) := by
      linarith only [given_3, given_13, given_2, given_6, given_5, given_4]
    have cut_6 : (g1 + az + g - R - 2*kap - 2*wp) ≤ (-4:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_4, cut_5, given_8, cut_2, cut_1, cut_0, cut_3, cut_6]
  · have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h29 chosen
      omega
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h26 h12 h18 h22 h25
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h21 h12 h27 h18 h17 h22 h20
      omega
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h22 h18 h27 h20 h12 h8 h21
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h3 h9 h6 h12 premise0 h24 h25 h19
      omega
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h9 h18 failed_goal h24 h20 h12 h23 h19
      omega
    have given_10 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_12 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_12, given_10, given_1, given_5, given_9, given_6, given_3]
  · have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h29 chosen
      omega
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h25 h22 h12 h26 h18
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h18 h17 h20 h21 h27 h12 h22
      omega
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h20 h12 h21 h22 h8 h18 h27
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - premise0 h6 h3 h19 h24 h12 h9 h25
      omega
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h24 failed_goal h9 h20 h19 h12 h18 h23
      omega
    have given_10 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_12 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_5, given_9, given_2, given_1, given_3, given_12, given_10, given_6]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h12 h26 h18 h22 h25
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h17 h22 h27 h21 h20 h18 h12
      omega
    have given_4 := shared_fact_36
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h18 h8 h22 h27 h12 h21 h20
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h25 h3 h24 h6 h12 premise0 h19 h9
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h9 h25 h12 h4 h3 premise0
      omega
    have given_8 := shared_fact_40
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h12 failed_goal h18 h9 h24 h19 h23 h20
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (1:ℤ) := by
      clear * - h3 premise0 h5 chosen h25 h2 h9 h12
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_12, given_4, given_8, given_13, given_9, given_3, given_7, given_6, given_1]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_4, given_5, given_6, given_12, given_9, given_13, given_2, given_1, given_3]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (wp) < (1:ℤ) := by
      linarith only [given_7, given_8, given_12, given_5, given_3, given_9, given_2, given_1]
    have cut_2 : (wp) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_12, given_9, given_13, given_5, given_8, given_3, given_6, given_2, given_1]
    have cut_3 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + 2*kap - g1) < (6:ℤ) := by
      linarith only [given_9, given_3, given_12, given_5, given_8, given_1, given_13, given_4, given_6]
    have cut_4 : (R + 2*kap - g1) ≤ (5:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + e2 + g) < (1:ℤ) := by
      linarith only [given_12, given_2, given_1, given_6, given_5, given_9, given_3]
    have cut_5 : (R + e2 + g) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (kap) < (2:ℤ) := by
      linarith only [given_5, given_1, given_9, cut_2, cut_0, cut_1]
    have cut_6 : (kap) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (g1 + g - R - az - kap - 2*e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) < (-2:ℤ) := by
      linarith only [given_9, given_8, given_6, given_5, cut_5, given_2, cut_2, given_4, given_1]
    have cut_7 : (g1 + g - R - az - kap - 2*e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (-3:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_9, cut_2, given_6, given_1, given_5, cut_1, given_2, given_7]
    have cut_8 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_6, given_2, cut_0, given_3, given_7, given_9, given_1]
    have cut_9 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_9_strict
      omega
    linarith only [cut_8, cut_7, cut_3, cut_4, cut_9, given_9, given_1, cut_1, cut_6]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h25 h22 h18 h26 h12
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h17 h12 h22 h27 h21 h20 h18
      omega
    have given_4 := shared_fact_60
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h22 h18 h20 h27 h21 h8 h12
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h25 h19 premise0 h24 h6 h3 h9 h12
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - premise0 h3 h9 h12 h25 h4
      omega
    have given_8 := shared_fact_64
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h19 h20 failed_goal h23 h18 h24 h12 h9
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (0:ℤ) := by
      clear * - h5 premise0 h2 h12 h3 h9 h25 chosen
      omega
    have cut_0_strict : (0 - R) < (1:ℤ) := by
      linarith only [given_12, given_9, given_2, given_13, given_8, given_4, given_7, given_1]
    have cut_0 : (0 - R) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [given_3, given_5, given_6, given_2, given_13, given_9, given_1, given_12, given_8]
    have cut_1 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (2*e2 + wp + g - R - g1) < (2:ℤ) := by
      linarith only [given_1, given_8, given_4, given_9, given_2, given_3, given_5, given_12, given_13]
    have cut_2 : (2*e2 + wp + g - R - g1) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_5, given_4, given_12, given_8, given_6, given_1, given_3, given_13, given_9]
    have cut_3 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (g1 + e2 + (((th - ep - h - 0) + 1) / 2) - 2*R - az - kap - 2*wp) < (-2:ℤ) := by
      linarith only [given_4, given_6, given_5, given_3, given_13, given_2]
    have cut_4 : (g1 + e2 + (((th - ep - h - 0) + 1) / 2) - 2*R - az - kap - 2*wp) ≤ (-3:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : ((((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [cut_4, given_8, given_3, cut_3, cut_1, given_5, cut_2]
    have cut_5 : ((((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_7, given_9, given_6, given_4, cut_0, given_2, given_1]
    have cut_6 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_6, cut_5]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h29 chosen
      omega
    have given_1 : (0 - sc) ≤ (-4:ℤ) := by
      clear * - h12 h26 h25
      omega
    have given_2 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h17 h12 h20 h27 h21
      omega
    have given_3 := shared_fact_3
    have given_4 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h8 h27 h21 h12 h20
      omega
    have given_5 : (2*R + 2*kap - sc - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h24 premise0 h25 h22 h19 h6 h9 h12 h18 h3
      omega
    have given_6 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - premise0 h25 h12 h4 h9 h3
      omega
    have given_7 := shared_fact_64
    have given_8 : (7*charge + 56*sc + 104*e2 + 104*wp - 56*kap) ≤ (139:ℤ) := by
      clear * - h9 failed_goal h22 h18 h12 h23 h19 h24 h20
      omega
    have given_9 : (3*R + 6*kap - 8*az - 3*sc) ≤ (0:ℤ) := by
      clear * - h18 h22 chosen
      omega
    have given_10 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (1:ℤ) := by
      clear * - premise0 h3 h12 h5 h2 chosen h25 h9
      omega
    have cut_0_strict : (e2) < (1:ℤ) := by
      linarith only [given_6, given_5, given_10, given_1, given_0, given_2, given_8, given_3, given_9]
    have cut_0 : (e2) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (g) < (8:ℤ) := by
      linarith only [given_10, given_7, given_6, given_9, given_3, given_0, given_8, given_2, given_5]
    have cut_1 : (g) ≤ (7:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_2, given_9, given_7, given_10, given_8, given_1, given_0, given_5, given_4]
    have cut_2 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - R - wp) < (1:ℤ) := by
      linarith only [given_3, given_6, given_10]
    have cut_3 : (0 - R - wp) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (4*az + sc + 2*e2 + 2*wp - 3*kap) < (1:ℤ) := by
      linarith only [given_9, given_1, given_8, given_5, given_0, given_6, given_2]
    have cut_4 : (4*az + sc + 2*e2 + 2*wp - 3*kap) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (az) < (6:ℤ) := by
      linarith only [given_7, cut_4, given_2, given_9, cut_3, given_5, given_8, given_0]
    have cut_5 : (az) ≤ (5:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (sc) < (7:ℤ) := by
      linarith only [given_7, given_5, given_2, given_4, cut_3, given_8, given_0, cut_1]
    have cut_6 : (sc) ≤ (6:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - kap) < (5:ℤ) := by
      linarith only [given_8, given_1, cut_2, given_0, given_7, cut_3, given_3, given_5]
    have cut_7 : (0 - kap) ≤ (4:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - g) < (4:ℤ) := by
      linarith only [given_4, given_1, given_2, given_0, given_7, given_5, given_8, cut_3]
    have cut_8 : (0 - g) ≤ (3:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (8*az + 3*sc - 3*R - 6*kap) < (6:ℤ) := by
      linarith only [given_1, given_3, cut_2, given_5, given_8, given_0, given_7, cut_3, given_2]
    have cut_9 : (8*az + 3*sc - 3*R - 6*kap) ≤ (5:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (kap) < (12:ℤ) := by
      linarith only [given_8, cut_3, given_9, cut_5, given_0, given_7, cut_6]
    have cut_10 : (kap) ≤ (11:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (0 - R) < (5:ℤ) := by
      linarith only [given_9, given_8, given_6, given_2, cut_3, cut_5, given_0, given_7]
    have cut_11 : (0 - R) ≤ (4:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - az) < (3:ℤ) := by
      linarith only [given_8, given_0, cut_7, given_4, given_1]
    have cut_12 : (0 - az) ≤ (2:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (az) < (5:ℤ) := by
      linarith only [given_2, cut_11, given_5, cut_10]
    have cut_13 : (az) ≤ (4:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - kap) < (3:ℤ) := by
      linarith only [cut_12, cut_2, given_5, given_7, given_3, given_2, given_1, cut_8]
    have cut_14 : (0 - kap) ≤ (2:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (0 - g) < (3:ℤ) := by
      linarith only [given_0, given_5, given_8, cut_12, given_1, cut_9, given_6, cut_0]
    have cut_15 : (0 - g) ≤ (2:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (8*az + 3*sc - 3*R - 6*kap) < (5:ℤ) := by
      linarith only [cut_3, given_2, given_0, cut_12, given_5, given_8, given_1, given_7]
    have cut_16 : (8*az + 3*sc - 3*R - 6*kap) ≤ (4:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (sc) < (6:ℤ) := by
      linarith only [given_7, cut_13, given_4, given_8, cut_2, given_5, given_3, given_0, cut_3]
    have cut_17 : (sc) ≤ (5:ℤ) := by
      clear * - cut_17_strict
      omega
    have cut_18_strict : (0 - az) < (2:ℤ) := by
      linarith only [given_8, cut_14, given_1, given_4, given_0]
    have cut_18 : (0 - az) ≤ (1:ℤ) := by
      clear * - cut_18_strict
      omega
    have cut_19_strict : (kap) < (10:ℤ) := by
      linarith only [cut_17, given_9, cut_11, cut_13]
    have cut_19 : (kap) ≤ (9:ℤ) := by
      clear * - cut_19_strict
      omega
    have cut_20_strict : (0 - kap) < (1:ℤ) := by
      linarith only [given_5, cut_15, cut_18, given_2, given_1, given_3, cut_2, given_7]
    have cut_20 : (0 - kap) ≤ (0:ℤ) := by
      clear * - cut_20_strict
      omega
    have cut_21_strict : (0 - g) < (2:ℤ) := by
      linarith only [given_6, cut_18, given_1, cut_0, given_5, cut_16, given_0, given_8]
    have cut_21 : (0 - g) ≤ (1:ℤ) := by
      clear * - cut_21_strict
      omega
    have cut_22_strict : (az) < (4:ℤ) := by
      linarith only [cut_2, given_3, given_5, given_2, cut_19, given_1, given_6]
    have cut_22 : (az) ≤ (3:ℤ) := by
      clear * - cut_22_strict
      omega
    have cut_23_strict : (0 - az) < (1:ℤ) := by
      linarith only [given_8, cut_20, given_1, given_4, given_0]
    have cut_23 : (0 - az) ≤ (0:ℤ) := by
      clear * - cut_23_strict
      omega
    have cut_24_strict : (8*az + 3*sc - 3*R - 6*kap) < (4:ℤ) := by
      linarith only [given_0, cut_21, given_5, given_8, cut_3, given_7, given_2, given_1]
    have cut_24 : (8*az + 3*sc - 3*R - 6*kap) ≤ (3:ℤ) := by
      clear * - cut_24_strict
      omega
    have cut_25_strict : (kap) < (8:ℤ) := by
      linarith only [given_4, given_1, cut_22, given_0, given_8]
    have cut_25 : (kap) ≤ (7:ℤ) := by
      clear * - cut_25_strict
      omega
    have cut_26_strict : (0 - kap) < (-1:ℤ) := by
      linarith only [given_3, cut_21, given_1, given_5, given_2, cut_23, given_7, cut_2]
    have cut_26 : (0 - kap) ≤ (-2:ℤ) := by
      clear * - cut_26_strict
      omega
    have cut_27_strict : (0 - g) < (1:ℤ) := by
      linarith only [given_5, cut_0, cut_23, given_0, cut_24, given_6, given_8, given_1]
    have cut_27 : (0 - g) ≤ (0:ℤ) := by
      clear * - cut_27_strict
      omega
    have cut_28_strict : (az) < (3:ℤ) := by
      linarith only [cut_25, given_1, given_6, cut_2, given_5, given_3, given_2]
    have cut_28 : (az) ≤ (2:ℤ) := by
      clear * - cut_28_strict
      omega
    have cut_29_strict : (wp) < (3:ℤ) := by
      linarith only [given_1, given_7, given_8, given_0, cut_25]
    have cut_29 : (wp) ≤ (2:ℤ) := by
      clear * - cut_29_strict
      omega
    have cut_30_strict : (0 - az) < (0:ℤ) := by
      linarith only [given_4, cut_26, given_1, given_0, given_8]
    have cut_30 : (0 - az) ≤ (-1:ℤ) := by
      clear * - cut_30_strict
      omega
    have cut_31_strict : (kap) < (6:ℤ) := by
      linarith only [cut_0, given_8, cut_29, cut_28, given_0, given_4]
    have cut_31 : (kap) ≤ (5:ℤ) := by
      clear * - cut_31_strict
      omega
    have cut_32_strict : (0 - kap) < (-3:ℤ) := by
      linarith only [given_3, given_5, given_7, given_2, cut_30, given_1, cut_27, cut_2]
    have cut_32 : (0 - kap) ≤ (-4:ℤ) := by
      clear * - cut_32_strict
      omega
    have cut_33_strict : (az) < (2:ℤ) := by
      linarith only [given_5, cut_2, given_6, given_1, cut_31, given_3, given_2]
    have cut_33 : (az) ≤ (1:ℤ) := by
      clear * - cut_33_strict
      omega
    have cut_34_strict : (0 - az) < (-1:ℤ) := by
      linarith only [cut_32, given_1, given_8, given_4, given_0]
    have cut_34 : (0 - az) ≤ (-2:ℤ) := by
      clear * - cut_34_strict
      omega
    linarith only [cut_34, cut_33]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h29
      omega
    have given_1 : (0 - sc) ≤ (-4:ℤ) := by
      clear * - h26 h25 h12
      omega
    have given_2 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h21 h20 h27 h12 h17
      omega
    have given_3 := shared_fact_74
    have given_4 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h12 h21 h8 h27 h20
      omega
    have given_5 : (2*R + 2*kap - sc - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h25 h6 h3 h24 h22 premise0 h12 h9 h18 h19
      omega
    have given_6 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h3 premise0 h12 h9 h25 h4
      omega
    have given_7 := shared_fact_64
    have given_8 : (7*charge + 56*sc + 104*e2 + 104*wp - 56*kap) ≤ (139:ℤ) := by
      clear * - h9 h23 h24 h22 h20 h19 h18 h12 failed_goal
      omega
    have given_9 : (3*R + 6*kap - 8*az - 3*sc) ≤ (0:ℤ) := by
      clear * - h18 h22 chosen
      omega
    have given_10 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (0:ℤ) := by
      clear * - h2 h3 h25 h9 chosen premise0 h5 h12
      omega
    have cut_0_strict : (sc) < (7:ℤ) := by
      linarith only [given_3, given_9, given_7, given_10, given_6, given_2, given_8, given_0, given_5]
    have cut_0 : (sc) ≤ (6:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_6, given_2, given_9, given_0, given_10, given_1, given_8, given_5, given_3]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (wp) < (7:ℤ) := by
      linarith only [given_8, given_10, given_2, given_9, given_3, given_5, given_6, given_7, given_0]
    have cut_2 : (wp) ≤ (6:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_9, given_5, given_10, given_2, given_4, given_8, given_7, given_1, given_0]
    have cut_3 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (2:ℤ) := by
      linarith only [given_6, given_2, given_5, given_9, given_1, given_8, given_3, given_0]
    have cut_4 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + e2 + g) < (1:ℤ) := by
      linarith only [given_9, given_0, given_2, given_1, given_8, given_5, given_4]
    have cut_5 : (R + e2 + g) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (az) < (7:ℤ) := by
      linarith only [given_5, cut_0, given_6, cut_2, cut_1, given_3, given_2, cut_3]
    have cut_6 : (az) ≤ (6:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (e2 + (((th - ep - h - 0) + 1) / 2) - R - g) < (1:ℤ) := by
      linarith only [given_10, given_6]
    have cut_7 : (e2 + (((th - ep - h - 0) + 1) / 2) - R - g) ≤ (0:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + g - e2 - (((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_9, given_2, given_5, given_0, given_3, given_7, given_8, cut_5, given_1]
    have cut_8 : (R + g - e2 - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (az) < (6:ℤ) := by
      linarith only [cut_4, given_8, given_7, given_9, given_2, given_3, cut_7, given_0, given_5]
    have cut_9 : (az) ≤ (5:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (g) < (5:ℤ) := by
      linarith only [given_8, given_2, given_9, cut_0, given_3, cut_6, given_0, given_7, cut_7]
    have cut_10 : (g) ≤ (4:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [given_5, given_7, given_2, given_10, given_9, given_8, cut_7, given_0, given_1]
    have cut_11 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - R) < (5:ℤ) := by
      linarith only [given_9, given_2, given_6, cut_7, given_7, given_3, cut_9, given_8, given_0]
    have cut_12 : (0 - R) ≤ (4:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (R + 2*kap - 3*az - sc) < (0:ℤ) := by
      linarith only [cut_4, given_0, given_4, cut_5, cut_11, given_9, given_1, given_8]
    have cut_13 : (R + 2*kap - 3*az - sc) ≤ (-1:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (3*az + sc - R - 2*kap) < (2:ℤ) := by
      linarith only [given_7, cut_12, cut_7, given_6, given_0, given_5, given_3, given_2, given_8]
    have cut_14 : (3*az + sc - R - 2*kap) ≤ (1:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (sc) < (5:ℤ) := by
      linarith only [cut_8, cut_1, given_8, given_0, cut_14, given_4, given_9, cut_11]
    have cut_15 : (sc) ≤ (4:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (3*kap - 4*az - sc - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [cut_13, given_9, given_5, given_8, given_4, given_6, given_0]
    have cut_16 : (3*kap - 4*az - sc - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (4*az + sc + 2*e2 + 2*wp - 3*kap) < (0:ℤ) := by
      linarith only [cut_11, given_8, cut_14, given_1, cut_4, given_2, given_0, cut_10, cut_1]
    have cut_17 : (4*az + sc + 2*e2 + 2*wp - 3*kap) ≤ (-1:ℤ) := by
      clear * - cut_17_strict
      omega
    linarith only [cut_16, cut_15, cut_13, cut_17, given_3, cut_3, given_5]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h12 h26 h22 h18 h25
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h18 h21 h20 h22 h17 h27 h12
      omega
    have given_4 := shared_fact_60
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h27 h22 h20 h18 h8 h21 h12
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h3 h24 premise0 h25 h6 h19 h9 h12
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h25 h4 h9 h3 h12 premise0
      omega
    have given_8 := shared_fact_32
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h9 h24 h20 h19 h23 h12 failed_goal h18
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (1:ℤ) := by
      clear * - h9 h25 chosen premise0 h2 h12 h3 h5
      omega
    have given_14 : (R + g - 3*e2 - 2*(((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - premise0 h3 h2 chosen h9 h12 h5 h25
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_6, given_4, given_3, given_13, given_1, given_7, given_8, given_12, given_9]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_4, given_9, given_13, given_5, given_2, given_1, given_3, given_12, given_6]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (wp) < (1:ℤ) := by
      linarith only [given_1, given_9, given_7, given_8, given_5, given_3, given_2, given_12]
    have cut_2 : (wp) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_9, given_13, given_5, given_3, given_8, given_2, given_6, given_1, given_12]
    have cut_3 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - R - wp) < (1:ℤ) := by
      linarith only [given_13, given_7, given_4]
    have cut_4 : (0 - R - wp) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (g1 + g - R - az - kap - 2*e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) < (-2:ℤ) := by
      linarith only [given_6, given_5, given_3, given_2, given_4, given_14]
    have cut_5 : (g1 + g - R - az - kap - 2*e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (-3:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (R + 2*kap - g1) < (6:ℤ) := by
      linarith only [given_8, given_3, given_9, given_5, given_13, given_12, given_4, given_6, given_1]
    have cut_6 : (R + 2*kap - g1) ≤ (5:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [cut_0, given_8, given_6, given_9, cut_5, given_1, given_3, cut_4, cut_6]
    have cut_7 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [given_9, cut_2, given_7, given_6, cut_1, cut_3, given_2, given_1]
    have cut_8 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    linarith only [cut_8, cut_7]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h26 h25 h22 h18 h12
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h21 h18 h12 h22 h20 h27 h17
      omega
    have given_4 := shared_fact_74
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h18 h20 h22 h12 h21 h8 h27
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h6 h25 h24 h19 premise0 h12 h3 h9
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h4 h3 h12 premise0 h9 h25
      omega
    have given_8 := shared_fact_64
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - failed_goal h18 h24 h12 h19 h20 h23 h9
      omega
    have given_12 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (0:ℤ) := by
      clear * - h12 h3 h5 h25 chosen h2 h9 premise0
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_12, given_1, given_7, given_13, given_9, given_6, given_3, given_4, given_8]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_6, given_13, given_9, given_5, given_2, given_3, given_4, given_12, given_1]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (wp) < (1:ℤ) := by
      linarith only [given_9, given_7, given_5, given_2, given_3, given_1, given_8, given_12]
    have cut_2 : (wp) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_1, given_5, given_9, given_6, given_2, given_3, given_8, given_13, given_12]
    have cut_3 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - R) < (1:ℤ) := by
      linarith only [given_9, given_2, given_8, given_7, given_13, given_4, given_12, given_1]
    have cut_4 : (0 - R) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - kap) < (5:ℤ) := by
      linarith only [given_3, given_6, given_9, given_2, given_5, given_13, given_1, given_4, given_8]
    have cut_5 : (0 - kap) ≤ (4:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_6, given_1, given_5, given_12, given_13, given_8, given_9, given_3, given_4]
    have cut_6 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [given_8, given_12, given_9, given_1, given_3, given_2, given_13, given_5, given_6]
    have cut_7 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (kap) < (2:ℤ) := by
      linarith only [cut_0, cut_6, cut_2, given_5, cut_1]
    have cut_8 : (kap) ≤ (1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (0 - az) < (3:ℤ) := by
      linarith only [given_1, given_5, given_9, cut_5, given_2]
    have cut_9 : (0 - az) ≤ (2:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_9, given_2, given_4, given_1, given_7, cut_4, given_6]
    have cut_10 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (2*e2 + wp + g - R - g1) < (1:ℤ) := by
      linarith only [given_2, cut_3, given_4, given_1, given_13, given_9, given_8, cut_4]
    have cut_11 : (2*e2 + wp + g - R - g1) ≤ (0:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_7, given_9, given_3, given_1, cut_0, given_2, given_6]
    have cut_12 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_1, given_6, cut_4, given_7, given_5, given_9, given_2]
    have cut_13 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (az) < (0:ℤ) := by
      linarith only [cut_8, cut_3, cut_13, given_2, cut_12, given_6, given_4]
    have cut_14 : (az) ≤ (-1:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (g) < (0:ℤ) := by
      linarith only [given_3, given_8, cut_8, given_2, given_5, cut_11, cut_7, cut_10]
    have cut_15 : (g) ≤ (-1:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (0 - g1) < (7:ℤ) := by
      linarith only [cut_13, cut_9, given_6, given_4, cut_12, cut_3, cut_6]
    have cut_16 : (0 - g1) ≤ (6:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (0 - g) < (3:ℤ) := by
      linarith only [given_4, cut_1, cut_6, cut_12, cut_13, cut_3, given_6, cut_9]
    have cut_17 : (0 - g) ≤ (2:ℤ) := by
      clear * - cut_17_strict
      omega
    have cut_18_strict : (wp) < (-1:ℤ) := by
      linarith only [given_8, cut_13, given_2, cut_11, cut_7, cut_10, cut_14, cut_15]
    have cut_18 : (wp) ≤ (-2:ℤ) := by
      clear * - cut_18_strict
      omega
    have cut_19_strict : (g) < (-1:ℤ) := by
      linarith only [cut_14, given_3, cut_11, given_5, cut_10, given_8, given_2, cut_7]
    have cut_19 : (g) ≤ (-2:ℤ) := by
      clear * - cut_19_strict
      omega
    have cut_20_strict : (0 - R) < (-1:ℤ) := by
      linarith only [cut_17, cut_14, given_2, cut_3, given_4, cut_13, cut_11, given_8]
    have cut_20 : (0 - R) ≤ (-2:ℤ) := by
      clear * - cut_20_strict
      omega
    have cut_21_strict : (0 - az) < (2:ℤ) := by
      linarith only [given_2, cut_10, cut_7, given_5, cut_15, cut_1, given_3, cut_16]
    have cut_21 : (0 - az) ≤ (1:ℤ) := by
      clear * - cut_21_strict
      omega
    linarith only [cut_18, cut_1, cut_21, cut_19, cut_6, given_3, cut_20, given_6]
  · have given_0 := shared_fact_91
    have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h29
      omega
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h26 h22 h12 h18 h25
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h18 h21 h17 h27 h12 h20 h22
      omega
    have given_4 := shared_fact_28
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h20 h21 h18 h27 h22 h8 h12
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h3 h24 h19 h12 h6 premise0 h25 h9
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h9 h4 h25 h12 h3 premise0
      omega
    have given_8 := shared_fact_14
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - failed_goal h19 h18 h12 h23 h20 h24 h9
      omega
    have given_10 : (3*orderH - 8*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_11 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (1:ℤ) := by
      clear * - h5 h12 premise0 h3 h9 chosen h2 h25
      omega
    have given_14 : (R + g - 3*e2 - 2*(((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h12 h3 chosen premise0 h25 h2 h5 h9
      omega
    have cut_0_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_6, given_13, given_11, given_2, given_5, given_3, given_10, given_8, given_9, given_0]
    have cut_0 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (R + 2*kap - g1) < (6:ℤ) := by
      linarith only [given_5, given_3, given_13, given_9, given_8, given_11, given_4, given_1, given_0, given_6]
    have cut_1 : (R + 2*kap - g1) ≤ (5:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - R - wp) < (1:ℤ) := by
      linarith only [given_7, given_13, given_4]
    have cut_2 : (0 - R - wp) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (7*R + 7*kap + 13*e2 + 13*wp - 7*g1) < (18:ℤ) := by
      linarith only [given_1, given_9]
    have cut_3 : (7*R + 7*kap + 13*e2 + 13*wp - 7*g1) ≤ (17:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (3:ℤ) := by
      linarith only [given_2, given_5, given_11, given_7, given_10, given_9, given_6, given_0]
    have cut_4 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (2:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + az + kap + 2*e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g1 - g) < (4:ℤ) := by
      linarith only [given_13, given_6, given_0, given_7, given_4, given_1, given_11, given_9, given_3, given_8]
    have cut_5 : (R + az + kap + 2*e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g1 - g) ≤ (3:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (g1 + g - R - az - kap - 2*e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) < (-2:ℤ) := by
      linarith only [given_14, given_6, given_3, given_2, given_5, given_4]
    have cut_6 : (g1 + g - R - az - kap - 2*e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (-3:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [cut_2, given_11, given_1, given_9, cut_6, given_6, given_8, given_3, given_0, cut_1]
    have cut_7 : (g - R - e2 - 2*wp - (((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [cut_4, given_9, given_11, cut_0, given_8, cut_3, given_2, given_0, given_6, cut_5]
    have cut_8 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    linarith only [cut_8, cut_7]
  · have given_0 := shared_fact_91
    have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h29
      omega
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h22 h25 h12 h18 h26
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h20 h21 h22 h12 h27 h18 h17
      omega
    have given_4 := shared_fact_36
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h21 h12 h18 h22 h27 h8 h20
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h6 h24 premise0 h12 h9 h25 h3 h19
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h12 premise0 h3 h25 h9 h4
      omega
    have given_8 := shared_fact_32
    have given_9 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h12 h18 h20 h23 h24 h9 h19 failed_goal
      omega
    have given_10 : (3*orderH - 8*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_11 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_13 : (3*e2 + 2*(((th - ep - h - 0) + 1) / 2) - R - g) ≤ (0:ℤ) := by
      clear * - h25 chosen h5 h12 h3 h2 h9 premise0
      omega
    have cut_0_strict : (e2) < (1:ℤ) := by
      linarith only [given_9, given_2, given_4, given_10, given_5, given_6, given_11, given_3, given_0, given_13]
    have cut_0 : (e2) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [given_3, given_8, given_5, given_11, given_13, given_2, given_6, given_0, given_9, given_10]
    have cut_1 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (2:ℤ) := by
      linarith only [given_4, given_10, given_7, given_6, given_3, given_2, given_0, given_11, given_9]
    have cut_2 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R + wp) < (1:ℤ) := by
      linarith only [given_5, given_6, given_10, given_11, given_3, given_9, given_8, given_0, given_2]
    have cut_3 : (R + wp) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) < (1:ℤ) := by
      linarith only [given_9, given_10, given_3, given_6, given_8, given_5, given_11, given_13, given_0, given_2]
    have cut_4 : (R + e2 + 2*wp + (((th - ep - h - 0) + 1) / 2) - g) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + az) < (1:ℤ) := by
      linarith only [given_11, given_6, given_9, given_3, given_0, given_1, given_5, given_10]
    have cut_5 : (R + az) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - R - az) < (1:ℤ) := by
      linarith only [given_7, given_9, given_5, given_4, given_0, given_11, given_2, given_13, given_1, given_8]
    have cut_6 : (0 - R - az) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_4, given_1, given_9, given_3, given_5, given_11, given_8, given_0, given_6, given_13]
    have cut_7 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_7, given_2, cut_5, given_1, given_3, given_0, given_9, given_11]
    have cut_8 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [cut_7, given_5, given_6, cut_6, cut_2, cut_4]
    have cut_9 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (2*e2 + wp + g - R - g1) < (1:ℤ) := by
      linarith only [given_13, cut_0, given_4, cut_7, given_3, cut_3, cut_6]
    have cut_10 : (2*e2 + wp + g - R - g1) ≤ (0:ℤ) := by
      clear * - cut_10_strict
      omega
    linarith only [cut_8, cut_5, given_2, given_4, cut_9, cut_1, cut_10]

private theorem term_six_loss_cut_2 (o g a m k P loss R th pb g1 zz e2 wp zd kap fw x v sc cost az orderH charge : ℤ)
    (premise0 : ((th - m - 0 - a) = (2 * R)))
    (h32 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    (h31 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h30 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h29 : (charge ≥ (g1 - orderH)))
    (h28 : (charge ≥ 0))
    (h27 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h25 : (a = 1))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h23 : (cost = (loss - k)))
    (h22 : (sc = ((k + R) - g1)))
    (h21 : (v = (kap - (2 * x))))
    (h20 : (x = (e2 + wp)))
    (h19 : (fw = (wp + (R - g1))))
    (h18 : (k = (2 * kap)))
    (h17 : (wp ≥ (g + zd)))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h14 : (P = (e2 + (2 * wp))))
    (h12 : (zz = 1))
    (h10 : (pb = ((0 + 1) / 2)))
    (h9 : (o = ((2 * e2) + zz)))
    (h8 : (zd ≥ 0))
    (h6 : (loss ≤ (((2 * m) - th) + 0)))
    (h4 : (m ≤ (2 * th)))
    (h3 : (th = (o + (2 * g))))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have shared_fact_3 : (g - R - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h14 h15 h10
    omega
  have shared_fact_15 : (g - R - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h10 h15 h14
    omega
  have integer_choices : (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH)) := by
    have original_choices_0 : (((16 * az) ≤ (5 * orderH))) ∨ (((16 * az) ≥ (6 * orderH))) := by
      clear * - h32
      first | exact h32 | omega
    have original_choices_1 : ((g1 ≤ orderH)) ∨ ((g1 ≥ (2 * orderH))) := by
      clear * - h31
      first | exact h31 | omega
    have original_choices_2 : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
      clear * - h30
      first | exact h30 | omega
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
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h18 h26 h22 h12 h25
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h22 h17 h18 h12 h20 h27 h21
      omega
    have given_4 := shared_fact_3
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h27 h8 h12 h20 h21 h18 h22
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h9 h24 h19 h6 premise0 h3 h12 h25
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h9 h4 h25 h3 h12 premise0
      omega
    have given_8 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h19 h9 h12 h18 h20 h23 h24 failed_goal
      omega
    have given_11 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_11, given_6, given_1, given_8, given_3, given_4, given_7]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (3:ℤ) := by
      linarith only [given_5, given_2, given_1, given_7, given_6, given_11, given_8]
    have cut_1 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (2:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (2*e2 + wp + g - R - g1) < (2:ℤ) := by
      linarith only [given_4, given_8, given_11, given_7, given_2, given_1]
    have cut_2 : (2*e2 + wp + g - R - g1) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R + 2*kap - g1) < (6:ℤ) := by
      linarith only [given_6, given_7, given_8, given_11, given_1, given_4]
    have cut_3 : (R + 2*kap - g1) ≤ (5:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - R) < (1:ℤ) := by
      linarith only [given_2, cut_0, given_7, cut_2, given_4, cut_1]
    have cut_4 : (0 - R) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (2*R + az + kap - e2 - g) < (3:ℤ) := by
      linarith only [given_1, given_3, given_7, cut_3, cut_0, given_8, given_6]
    have cut_5 : (2*R + az + kap - e2 - g) ≤ (2:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (e2 + g - 2*R - az - kap) < (-1:ℤ) := by
      linarith only [cut_1, given_5, given_2, given_4, cut_2]
    have cut_6 : (e2 + g - 2*R - az - kap) ≤ (-2:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_1, given_3, given_6, given_8, cut_0, given_7, given_2]
    have cut_7 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + g1 - 2*e2 - wp - g) < (0:ℤ) := by
      linarith only [cut_1, given_2, given_4, cut_5, given_5]
    have cut_8 : (R + g1 - 2*e2 - wp - g) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (2*e2 + wp + g - R - g1) < (1:ℤ) := by
      linarith only [given_8, given_1, cut_7, given_4, cut_4, cut_6, cut_3]
    have cut_9 : (2*e2 + wp + g - R - g1) ≤ (0:ℤ) := by
      clear * - cut_9_strict
      omega
    linarith only [cut_8, cut_9]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h29 chosen
      omega
    have given_1 : (0 - sc) ≤ (-4:ℤ) := by
      clear * - h25 h26 h12
      omega
    have given_2 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h21 h27 h17 h12 h20
      omega
    have given_4 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h8 h27 h20 h21 h12
      omega
    have given_5 : (2*R + 2*kap - sc - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h24 h6 h18 h12 h25 h22 h3 h19 premise0 h9
      omega
    have given_7 : (7*charge + 56*sc + 104*e2 + 104*wp - 56*kap) ≤ (139:ℤ) := by
      clear * - h9 h24 failed_goal h12 h18 h23 h22 h20 h19
      omega
    have given_8 : (16*az + 5*sc - 5*R - 10*kap) ≤ (0:ℤ) := by
      clear * - h18 h22 chosen
      omega
    linarith only [given_2, given_0, given_8, given_7, given_5, given_4, given_1]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h18 h12 h22 h25 h26
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h27 h12 h17 h21 h18 h22 h20
      omega
    have given_4 := shared_fact_15
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h20 h18 h8 h12 h21 h22 h27
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h19 h12 premise0 h24 h25 h6 h3 h9
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h9 h25 h3 h4 h12 premise0
      omega
    have given_8 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - failed_goal h12 h18 h23 h24 h9 h19 h20
      omega
    have given_9 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_10 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_11 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (az) < (0:ℤ) := by
      linarith only [given_8, given_10, given_2, given_1, given_6, given_3, given_9, given_5]
    have cut_0 : (az) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_5, given_1, given_7, given_8, given_2, given_10, given_9, given_6]
    have cut_1 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + 2*kap - g1) < (6:ℤ) := by
      linarith only [given_6, given_7, given_11, given_1, given_4, given_8]
    have cut_2 : (R + 2*kap - g1) ≤ (5:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_7, given_10, given_6, given_9, given_8, given_3, given_2, given_1]
    have cut_3 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (3*az + e2 + g - 2*kap) < (-3:ℤ) := by
      linarith only [given_3, given_6, given_2, given_4, given_5]
    have cut_4 : (3*az + e2 + g - 2*kap) ≤ (-4:ℤ) := by
      clear * - cut_4_strict
      omega
    linarith only [cut_3, cut_1, cut_4, given_8, given_1, cut_2, cut_0]
  · have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - chosen h29
      omega
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h22 h12 h18 h26 h25
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h21 h27 h17 h12 h22 h20 h18
      omega
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h12 h21 h20 h22 h8 h18 h27
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h3 h6 h12 h9 h24 premise0 h25 h19
      omega
    have given_8 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h18 h19 h24 h12 h20 h9 failed_goal h23
      omega
    have given_9 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_11 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_5, given_3, given_1, given_11, given_6, given_9, given_2, given_8]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h26 h12 h18 h25 h22
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h17 h22 h12 h27 h21 h20 h18
      omega
    have given_4 := shared_fact_15
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h22 h8 h12 h21 h27 h18 h20
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h12 premise0 h6 h19 h3 h25 h9 h24
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h25 premise0 h3 h9 h4 h12
      omega
    have given_8 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - failed_goal h23 h9 h12 h18 h24 h19 h20
      omega
    have given_11 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_6, given_8, given_1, given_7, given_3, given_11, given_4]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - R) < (2:ℤ) := by
      linarith only [given_7, given_1, given_4, given_8, given_2, given_11]
    have cut_1 : (0 - R) ≤ (1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + 2*kap - g1) < (6:ℤ) := by
      linarith only [given_8, given_11, given_7, given_6, given_1, given_4]
    have cut_2 : (R + 2*kap - g1) ≤ (5:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (kap) < (2:ℤ) := by
      linarith only [given_11, given_5, cut_0, given_1, given_8, cut_1]
    have cut_3 : (kap) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (3*az + e2 + g - 2*kap) < (-3:ℤ) := by
      linarith only [given_3, given_6, given_2, given_4, given_5]
    have cut_4 : (3*az + e2 + g - 2*kap) ≤ (-4:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_1, given_8, given_6, cut_0, given_7, given_3, given_2]
    have cut_5 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [cut_3, given_2, given_8, given_6, given_7, given_5, given_1]
    have cut_6 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + 4*az + 2*e2 + wp + g - g1 - kap) < (-1:ℤ) := by
      linarith only [given_8, cut_3, cut_5, cut_2, given_1, cut_4]
    have cut_7 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-2:ℤ) := by
      clear * - cut_7_strict
      omega
    linarith only [cut_7, cut_6]
  · have given_0 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h29 chosen
      omega
    have given_1 : (0 - sc) ≤ (-4:ℤ) := by
      clear * - h26 h25 h12
      omega
    have given_2 : (4*az + sc + 2*e2 + wp + g - 3*kap) ≤ (-1:ℤ) := by
      clear * - h27 h12 h20 h21 h17
      omega
    have given_3 : (g - R - e2 - 2*wp) ≤ (0:ℤ) := by
      clear * - h15 h14 h10
      omega
    have given_4 : (3*kap - 4*az - sc - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h20 h27 h8 h12 h21
      omega
    have given_5 : (2*R + 2*kap - sc - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h6 h9 premise0 h12 h24 h25 h19 h3 h18 h22
      omega
    have given_6 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h4 h3 h12 h9 premise0 h25
      omega
    have given_7 : (7*charge + 56*sc + 104*e2 + 104*wp - 56*kap) ≤ (139:ℤ) := by
      clear * - h9 h22 h23 failed_goal h24 h12 h18 h20 h19
      omega
    have given_8 : (3*R + 6*kap - 8*az - 3*sc) ≤ (0:ℤ) := by
      clear * - h22 chosen h18
      omega
    have cut_0_strict : (0 - R - e2 - wp) < (1:ℤ) := by
      linarith only [given_6, given_3]
    have cut_0 : (0 - R - e2 - wp) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (az) < (6:ℤ) := by
      linarith only [given_8, given_2, cut_0, given_6, given_7, given_0, given_5]
    have cut_1 : (az) ≤ (5:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (sc) < (7:ℤ) := by
      linarith only [given_8, given_2, given_5, given_3, given_7, cut_0, given_0]
    have cut_2 : (sc) ≤ (6:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - kap) < (5:ℤ) := by
      linarith only [given_0, given_7, cut_0, given_3, given_1, given_5]
    have cut_3 : (0 - kap) ≤ (4:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (kap) < (12:ℤ) := by
      linarith only [cut_0, given_8, cut_1, given_0, given_7, cut_2]
    have cut_4 : (kap) ≤ (11:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - R) < (5:ℤ) := by
      linarith only [given_7, cut_1, given_6, cut_0, given_0, given_8, given_2]
    have cut_5 : (0 - R) ≤ (4:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - az) < (3:ℤ) := by
      linarith only [given_4, given_0, given_1, cut_3, given_7]
    have cut_6 : (0 - az) ≤ (2:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (az) < (5:ℤ) := by
      linarith only [cut_4, given_5, given_2, cut_5]
    have cut_7 : (az) ≤ (4:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - kap) < (3:ℤ) := by
      linarith only [given_5, given_1, given_6, given_2, cut_6, given_3]
    have cut_8 : (0 - kap) ≤ (2:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (sc) < (6:ℤ) := by
      linarith only [given_7, cut_0, cut_7, given_4, given_0, given_3, given_5]
    have cut_9 : (sc) ≤ (5:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - az) < (2:ℤ) := by
      linarith only [given_7, given_1, cut_8, given_4, given_0]
    have cut_10 : (0 - az) ≤ (1:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (kap) < (10:ℤ) := by
      linarith only [cut_9, cut_5, given_8, cut_7]
    have cut_11 : (kap) ≤ (9:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - kap) < (1:ℤ) := by
      linarith only [given_2, cut_10, given_6, given_5, given_3, given_1]
    have cut_12 : (0 - kap) ≤ (0:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (az) < (4:ℤ) := by
      linarith only [given_6, given_2, given_3, given_1, cut_11, given_5]
    have cut_13 : (az) ≤ (3:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - az) < (1:ℤ) := by
      linarith only [given_0, given_7, cut_12, given_4, given_1]
    have cut_14 : (0 - az) ≤ (0:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (kap) < (8:ℤ) := by
      linarith only [given_1, cut_13, given_7, given_4, given_0]
    have cut_15 : (kap) ≤ (7:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (0 - kap) < (-1:ℤ) := by
      linarith only [given_1, given_6, given_3, cut_14, given_5, given_2]
    have cut_16 : (0 - kap) ≤ (-2:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (az) < (3:ℤ) := by
      linarith only [given_1, given_2, cut_15, given_6, given_5, given_3]
    have cut_17 : (az) ≤ (2:ℤ) := by
      clear * - cut_17_strict
      omega
    have cut_18_strict : (0 - az) < (0:ℤ) := by
      linarith only [given_0, given_1, cut_16, given_7, given_4]
    have cut_18 : (0 - az) ≤ (-1:ℤ) := by
      clear * - cut_18_strict
      omega
    have cut_19_strict : (kap) < (6:ℤ) := by
      linarith only [given_7, given_1, given_4, given_0, cut_17]
    have cut_19 : (kap) ≤ (5:ℤ) := by
      clear * - cut_19_strict
      omega
    have cut_20_strict : (0 - kap) < (-3:ℤ) := by
      linarith only [given_6, given_2, given_5, given_3, given_1, cut_18]
    have cut_20 : (0 - kap) ≤ (-4:ℤ) := by
      clear * - cut_20_strict
      omega
    have cut_21_strict : (az) < (2:ℤ) := by
      linarith only [cut_19, given_3, given_5, given_2, given_1, given_6]
    have cut_21 : (az) ≤ (1:ℤ) := by
      clear * - cut_21_strict
      omega
    have cut_22_strict : (0 - az) < (-1:ℤ) := by
      linarith only [given_7, given_1, cut_20, given_4, given_0]
    have cut_22 : (0 - az) ≤ (-2:ℤ) := by
      clear * - cut_22_strict
      omega
    linarith only [cut_21, cut_22]
  · have given_1 := shared_fact_0
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h25 h26 h12 h18 h22
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h17 h21 h12 h20 h22 h27 h18
      omega
    have given_4 : (g - R - e2 - 2*wp) ≤ (0:ℤ) := by
      clear * - h14 h10 h15
      omega
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h20 h21 h18 h8 h12 h22 h27
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - premise0 h25 h12 h19 h24 h6 h3 h9
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - h12 premise0 h9 h3 h25 h4
      omega
    have given_8 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - h20 h12 h9 h24 h23 failed_goal h18 h19
      omega
    have given_11 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_7, given_6, given_3, given_11, given_8, given_4, given_1]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - R) < (2:ℤ) := by
      linarith only [given_7, given_1, given_11, given_8, given_2, given_4]
    have cut_1 : (0 - R) ≤ (1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + e2 + g) < (1:ℤ) := by
      linarith only [given_1, given_11, given_8, given_6, given_2, given_5, given_3]
    have cut_2 : (R + e2 + g) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - R - e2 - wp) < (1:ℤ) := by
      linarith only [given_4, given_7]
    have cut_3 : (0 - R - e2 - wp) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (kap) < (2:ℤ) := by
      linarith only [cut_0, given_5, given_1, cut_1, given_8, given_11]
    have cut_4 : (kap) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (g1 + g - 2*R - 3*az - 2*e2 - 3*wp) < (0:ℤ) := by
      linarith only [given_2, cut_0, given_4, given_1, given_8, given_5]
    have cut_5 : (g1 + g - 2*R - 3*az - 2*e2 - 3*wp) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (R + 2*kap - g1) < (5:ℤ) := by
      linarith only [given_1, given_5, given_6, cut_0, given_4, cut_3, given_8]
    have cut_6 : (R + 2*kap - g1) ≤ (4:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_1, given_3, cut_0, given_8, given_7, given_2, given_6]
    have cut_7 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_8, given_2, given_1, given_6, cut_4, given_5, given_7]
    have cut_8 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (R + 4*az + 2*e2 + wp + g - g1 - kap) < (-1:ℤ) := by
      linarith only [cut_5, cut_7, cut_2, given_6, cut_6]
    have cut_9 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-2:ℤ) := by
      clear * - cut_9_strict
      omega
    linarith only [cut_8, cut_9]
  · have given_0 : (g1 - charge - orderH) ≤ (0:ℤ) := by
      clear * - h29
      omega
    have given_1 : (0 - charge) ≤ (0:ℤ) := by
      clear * - h29 chosen
      omega
    have given_2 : (g1 - R - 2*kap) ≤ (-4:ℤ) := by
      clear * - h25 h26 h22 h12 h18
      omega
    have given_3 : (R + 4*az + 2*e2 + wp + g - g1 - kap) ≤ (-1:ℤ) := by
      clear * - h27 h18 h20 h17 h21 h12 h22
      omega
    have given_4 := shared_fact_3
    have given_5 : (g1 + kap - R - 4*az - 2*e2 - 2*wp) ≤ (1:ℤ) := by
      clear * - h27 h21 h18 h20 h8 h12 h22
      omega
    have given_6 : (R + g1 - 2*e2 - wp - g) ≤ (0:ℤ) := by
      clear * - h24 h9 h6 h3 premise0 h12 h19 h25
      omega
    have given_7 : (0 - R - e2 - g) ≤ (1:ℤ) := by
      clear * - premise0 h25 h9 h4 h3 h12
      omega
    have given_8 : (56*R + 7*charge + 56*kap + 104*e2 + 104*wp - 56*g1) ≤ (139:ℤ) := by
      clear * - failed_goal h18 h24 h20 h23 h12 h9 h19
      omega
    have given_10 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (2*kap - 3*az - e2 - g) < (5:ℤ) := by
      linarith only [given_1, given_4, given_6, given_7, given_0, given_10, given_5, given_8]
    have cut_0 : (2*kap - 3*az - e2 - g) ≤ (4:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (3*az + e2 + g - 2*kap) < (-3:ℤ) := by
      linarith only [given_2, given_4, given_5, given_3, given_6]
    have cut_1 : (3*az + e2 + g - 2*kap) ≤ (-4:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (R + 2*kap - g1) < (6:ℤ) := by
      linarith only [given_8, given_4, given_10, given_7, given_6, given_1, given_0]
    have cut_2 : (R + 2*kap - g1) ≤ (5:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (g1 + kap - R - 4*az - 2*e2 - wp - g) < (2:ℤ) := by
      linarith only [given_2, cut_0, given_5, given_4, given_6]
    have cut_3 : (g1 + kap - R - 4*az - 2*e2 - wp - g) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + e2 + g) < (0:ℤ) := by
      linarith only [given_10, given_1, given_5, cut_2, given_0, given_6, cut_1, given_8]
    have cut_4 : (R + e2 + g) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + 4*az + 2*e2 + 2*wp - g1 - kap) < (0:ℤ) := by
      linarith only [given_0, given_3, given_8, given_6, given_10, cut_1, given_1, given_7]
    have cut_5 : (R + 4*az + 2*e2 + 2*wp - g1 - kap) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    linarith only [cut_3, cut_5, cut_4, given_4]

private theorem term_six_loss_cut_5 (o g a h yy m k P loss R th ep pb g1 zz e2 wp kap fw x sc cost charge : ℤ)
    (branch1 : (¬(g1 > 0)))
    (h28 : (charge ≥ 0))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h25 : (a = 1))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h23 : (cost = (loss - k)))
    (h22 : (sc = ((k + R) - g1)))
    (h20 : (x = (e2 + wp)))
    (h19 : (fw = (wp + (R - g1))))
    (h18 : (k = (2 * kap)))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h14 : (P = (e2 + (2 * wp))))
    (h13 : (wp ≥ 0))
    (h12 : (zz = 0))
    (h10 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h9 : (o = ((2 * e2) + zz)))
    (h7 : ((yy = 0) ∨ (yy = 1)))
    (h6 : (loss ≤ (((2 * m) - th) + 0)))
    (h5 : (ep = ((m + 1) / 2)))
    (h4 : (m ≤ (2 * th)))
    (h3 : (th = (o + (2 * g))))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h1 : (o ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_contra failed_goal
  have shared_fact_0 : (g1) ≤ (0:ℤ) := by
    clear * - branch1
    omega
  have shared_fact_1 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have shared_fact_2 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
    clear * - h26
    omega
  have shared_fact_3 : (a) ≤ (1:ℤ) := by
    clear * - h25
    omega
  have shared_fact_4 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_5 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_6 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_7 : (g1 + sc - k - R) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (k + R - g1 - sc) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have shared_fact_10 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_11 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_12 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_13 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_14 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_15 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_16 : (0 - wp) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have shared_fact_17 : (zz) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have shared_fact_18 : (0 - zz) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have shared_fact_19 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_20 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_21 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_22 : (loss + th - 2*m) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_23 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_24 : (m - 2*th) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_25 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_26 : (2*o + yy - a - h) ≤ (0:ℤ) := by
    clear * - h2
    omega
  have shared_fact_27 : (0 - o) ≤ (0:ℤ) := by
    clear * - h1
    omega
  have shared_fact_28 : (7*charge + 48*x - 28*cost) ≤ (167:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_29 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_30 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have integer_choices : ((yy = 0)) ∨ ((yy = 1)) := by
    have original_choices_0 : ((yy = 0)) ∨ ((yy = 1)) := by
      clear * - h7
      first | exact h7 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_5 := shared_fact_4
    have given_6 := shared_fact_5
    have given_7 := shared_fact_6
    have given_9 := shared_fact_7
    have given_10 := shared_fact_8
    have given_12 := shared_fact_9
    have given_13 := shared_fact_10
    have given_14 := shared_fact_11
    have given_15 := shared_fact_12
    have given_16 := shared_fact_13
    have given_17 := shared_fact_14
    have given_18 := shared_fact_15
    have given_20 := shared_fact_16
    have given_21 := shared_fact_17
    have given_22 := shared_fact_18
    have given_23 := shared_fact_19
    have given_25 := shared_fact_20
    have given_26 := shared_fact_21
    have given_27 := shared_fact_22
    have given_29 := shared_fact_23
    have given_30 := shared_fact_24
    have given_31 := shared_fact_25
    have given_34 := shared_fact_26
    have given_35 := shared_fact_27
    have given_36 := shared_fact_28
    have given_38 : (0 - yy) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_29
    have given_42 := shared_fact_30
    have cut_0_strict : (e2) < (1:ℤ) := by
      linarith only [given_12, given_1, given_34, given_42, given_18, given_5, given_20, given_38, given_9, given_36, given_2, given_27, given_3, given_17, given_29, given_14, given_23, given_26, given_0, given_31, given_22, given_7, given_30, given_39]
    have cut_0 : (e2) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (kap) < (4:ℤ) := by
      linarith only [given_25, given_29, given_27, given_14, given_21, given_12, given_7, given_1, given_16, given_17, given_34, given_0, given_36, given_3, given_31, given_39, given_20, given_30, given_35, given_42, given_18, given_5, given_23, given_38]
    have cut_1 : (kap) ≤ (3:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - sc) < (-4:ℤ) := by
      linarith only [given_21, given_3, given_2]
    have cut_2 : (0 - sc) ≤ (-5:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - cost) < (6:ℤ) := by
      linarith only [given_1, given_21, given_35, given_12, given_25, given_36, given_20]
    have cut_3 : (0 - cost) ≤ (5:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (sc) < (6:ℤ) := by
      linarith only [given_5, given_15, given_20, given_35, given_9, cut_1, cut_3, given_14, given_7]
    have cut_4 : (sc) ≤ (5:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (wp) < (1:ℤ) := by
      linarith only [cut_3, given_15, cut_1, given_5, given_9, given_7, given_14, cut_2, given_35]
    have cut_5 : (wp) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - fw) < (1:ℤ) := by
      linarith only [cut_0, given_31, given_9, given_23, given_29, given_15, given_6, given_18, cut_2, given_39, given_27, given_14, given_3, given_17, given_38, given_34, given_30, cut_1, given_42, given_0, given_35]
    have cut_6 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - kap) < (-2:ℤ) := by
      linarith only [cut_3, given_9, given_35, given_7, given_14, given_5, cut_2, given_15, given_20]
    have cut_7 : (0 - kap) ≤ (-3:ℤ) := by
      clear * - cut_7_strict
      omega
    linarith only [given_16, cut_7, given_13, cut_5, cut_4, given_10, cut_6]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_5 := shared_fact_4
    have given_6 := shared_fact_5
    have given_7 := shared_fact_6
    have given_9 := shared_fact_7
    have given_10 := shared_fact_8
    have given_12 := shared_fact_9
    have given_13 := shared_fact_10
    have given_14 := shared_fact_11
    have given_15 := shared_fact_12
    have given_16 := shared_fact_13
    have given_17 := shared_fact_14
    have given_18 := shared_fact_15
    have given_20 := shared_fact_16
    have given_21 := shared_fact_17
    have given_22 := shared_fact_18
    have given_23 := shared_fact_19
    have given_25 := shared_fact_20
    have given_26 := shared_fact_21
    have given_27 := shared_fact_22
    have given_29 := shared_fact_23
    have given_30 := shared_fact_24
    have given_31 := shared_fact_25
    have given_34 := shared_fact_26
    have given_35 := shared_fact_27
    have given_36 := shared_fact_28
    have given_38 : (0 - yy) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_29
    have given_42 := shared_fact_30
    have cut_0_strict : (k) < (7:ℤ) := by
      linarith only [given_20, given_18, given_1, given_30, given_7, given_14, given_3, given_12, given_42, given_21, given_36, given_29, given_5, given_23, given_17, given_27, given_35, given_34, given_31, given_39, given_0, given_38, given_25]
    have cut_0 : (k) ≤ (6:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_20, given_1, given_17, given_38, given_12, given_9, given_14, given_36, given_3, given_22, given_7, given_26, given_27, given_34, given_42, given_31, given_23, given_39, given_0, given_2, given_29, given_30, given_18, given_5]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - sc) < (-4:ℤ) := by
      linarith only [given_21, given_3, given_2]
    have cut_2 : (0 - sc) ≤ (-5:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - cost) < (6:ℤ) := by
      linarith only [given_12, given_21, given_1, given_25, given_36, given_35, given_20]
    have cut_3 : (0 - cost) ≤ (5:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (sc) < (6:ℤ) := by
      linarith only [cut_3, given_20, given_5, given_35, given_9, given_7, cut_0, given_14]
    have cut_4 : (sc) ≤ (5:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (wp) < (1:ℤ) := by
      linarith only [given_5, cut_0, cut_2, given_7, given_9, cut_3, given_14, given_35]
    have cut_5 : (wp) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - fw) < (1:ℤ) := by
      linarith only [given_6, given_42, given_27, given_39, cut_0, given_17, given_14, given_31, cut_2, given_0, given_18, given_30, given_23, given_29, given_34, given_38, given_9, given_35, given_3, cut_1]
    have cut_6 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - kap) < (-2:ℤ) := by
      linarith only [given_5, given_35, cut_3, given_15, given_9, given_20, given_14, given_7, cut_2]
    have cut_7 : (0 - kap) ≤ (-3:ℤ) := by
      clear * - cut_7_strict
      omega
    linarith only [cut_7, given_16, given_10, given_13, cut_5, cut_6, cut_4]

private theorem term_six_loss_cut_10 (o g a h yy m k loss R th ep g1 zz e2 wp fw x sc cost charge : ℤ)
    (branch10 : (¬(0 ≤ (th - ep - h - 0))))
    (branch9 : (0 ≤ ((2 * m) - th)))
    (branch0 : (¬(ep > (th - m))))
    (h28 : (charge ≥ 0))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h25 : (a = 1))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h23 : (cost = (loss - k)))
    (h22 : (sc = ((k + R) - g1)))
    (h20 : (x = (e2 + wp)))
    (h19 : (fw = (wp + (R - g1))))
    (h13 : (wp ≥ 0))
    (h12 : (zz = 1))
    (h9 : (o = ((2 * e2) + zz)))
    (h7 : ((yy = 0) ∨ (yy = 1)))
    (h6 : (loss ≤ (((2 * m) - th) + 0)))
    (h5 : (ep = ((m + 1) / 2)))
    (h3 : (th = (o + (2 * g))))
    (h2 : ((a + h) = ((2 * o) + yy)))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_contra failed_goal
  have shared_fact_0 : (th - ep - h) ≤ (-1:ℤ) := by
    clear * - branch10
    omega
  have shared_fact_1 : (th - 2*m) ≤ (0:ℤ) := by
    clear * - branch9
    omega
  have shared_fact_2 : (ep + m - th) ≤ (0:ℤ) := by
    clear * - branch0
    omega
  have shared_fact_3 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have shared_fact_4 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
    clear * - h26
    omega
  have shared_fact_5 : (0 - a) ≤ (-1:ℤ) := by
    clear * - h25
    omega
  have shared_fact_6 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_7 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_8 : (sc + g1 - k - R) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have shared_fact_10 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_11 : (0 - wp) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have shared_fact_12 : (zz) ≤ (1:ℤ) := by
    clear * - h12
    omega
  have shared_fact_13 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_14 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_15 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_16 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_17 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_18 : (h + a - 2*o - yy) ≤ (0:ℤ) := by
    clear * - h2
    omega
  have shared_fact_19 : (7*charge + 48*x - 28*cost) ≤ (167:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_20 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have integer_choices : ((yy = 0)) ∨ ((yy = 1)) := by
    have original_choices_0 : ((yy = 0)) ∨ ((yy = 1)) := by
      clear * - h7
      first | exact h7 | omega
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
    have given_9 := shared_fact_7
    have given_11 := shared_fact_8
    have given_14 := shared_fact_9
    have given_16 := shared_fact_10
    have given_17 := shared_fact_11
    have given_18 := shared_fact_12
    have given_20 := shared_fact_13
    have given_22 := shared_fact_14
    have given_24 := shared_fact_15
    have given_25 := shared_fact_16
    have given_26 := shared_fact_17
    have given_27 := shared_fact_18
    have given_29 := shared_fact_19
    have given_30 : (yy) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_33 := shared_fact_20
    have cut_0_strict : (x) < (1:ℤ) := by
      linarith only [given_11, given_2, given_9, given_16, given_30, given_24, given_18, given_4, given_33, given_17, given_3, given_7, given_27, given_0, given_22, given_29]
    have cut_0 : (x) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (g) < (0:ℤ) := by
      linarith only [given_2, given_1, cut_0, given_18, given_27, given_17, given_20, given_14, given_30, given_0, given_6, given_26]
    have cut_1 : (g) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - g) < (1:ℤ) := by
      linarith only [given_20, cut_0, given_2, given_24, given_18, given_14, given_17, given_1, given_25, given_33]
    have cut_2 : (0 - g) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [cut_1, cut_2]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_4 := shared_fact_4
    have given_5 : (a) ≤ (1:ℤ) := by
      clear * - h25
      omega
    have given_6 := shared_fact_5
    have given_7 := shared_fact_6
    have given_8 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
      clear * - h24
      omega
    have given_9 := shared_fact_7
    have given_11 := shared_fact_8
    have given_14 := shared_fact_9
    have given_16 := shared_fact_10
    have given_17 := shared_fact_11
    have given_18 := shared_fact_12
    have given_19 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - h12
      omega
    have given_20 := shared_fact_13
    have given_21 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
      clear * - h9
      omega
    have given_22 := shared_fact_14
    have given_23 : (ep - ((m + 1) / 2)) ≤ (0:ℤ) := by
      clear * - h5
      omega
    have given_24 := shared_fact_15
    have given_25 := shared_fact_16
    have given_26 := shared_fact_17
    have given_27 := shared_fact_18
    have given_29 := shared_fact_19
    have given_30 : (yy) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_32 : (2*((m + 1) / 2) - m) ≤ (1:ℤ) := by
      clear * - m
      omega
    have given_33 := shared_fact_20
    have cut_0_strict : (ep) < (3:ℤ) := by
      linarith only [given_30, given_14, given_16, given_2, given_22, given_23, given_18, given_7, given_11, given_4, given_9, given_32, given_29, given_0, given_27, given_3, given_20, given_17, given_6]
    have cut_0 : (ep) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - o) < (0:ℤ) := by
      linarith only [given_1, given_2, given_30, given_6, given_24, given_33, given_27, given_0]
    have cut_1 : (0 - o) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - fw) < (3:ℤ) := by
      linarith only [given_2, given_11, given_27, given_18, given_6, given_20, given_16, given_7, given_24, given_29, given_33, given_4, given_9, given_3, given_0, given_30, given_17, given_22, given_14]
    have cut_2 : (0 - fw) ≤ (2:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - x) < (1:ℤ) := by
      linarith only [given_2, given_33, given_20, given_17, given_14, given_27, given_1, given_30, given_24, given_6, given_18, given_0]
    have cut_3 : (0 - x) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (e2) < (1:ℤ) := by
      linarith only [given_17, given_4, given_7, given_14, given_5, given_9, given_3, given_11, given_19, given_16, given_21, cut_2, given_29]
    have cut_4 : (e2) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (g) < (2:ℤ) := by
      linarith only [cut_2, given_29, given_26, given_18, given_11, given_14, given_17, given_27, given_6, given_3, given_30, given_16, cut_0, given_7, given_20, given_4, given_0, given_9]
    have cut_5 : (g) ≤ (1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - cost) < (6:ℤ) := by
      linarith only [given_29, given_3, cut_3]
    have cut_6 : (0 - cost) ≤ (5:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - k) < (-3:ℤ) := by
      linarith only [given_4, given_18, cut_3, given_17, given_29, given_5, given_11, given_3, given_7, given_16, given_9, cut_1]
    have cut_7 : (0 - k) ≤ (-4:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (g) < (1:ℤ) := by
      linarith only [given_30, given_26, given_1, given_27, given_6, given_2, given_18, given_0, cut_4, given_20]
    have cut_8 : (g) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (0 - fw) < (1:ℤ) := by
      linarith only [given_8, given_27, given_33, cut_4, given_6, given_18, given_2, given_20, given_0, given_22, given_24, given_30]
    have cut_9 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - g) < (1:ℤ) := by
      linarith only [given_18, given_1, given_33, given_20, given_24, given_2, cut_4, given_25]
    have cut_10 : (0 - g) ≤ (0:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (th - ep - m) < (1:ℤ) := by
      linarith only [given_33, given_25, given_24, cut_5, given_20, given_1, given_18, cut_4]
    have cut_11 : (th - ep - m) ≤ (0:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (2*m - th) < (1:ℤ) := by
      linarith only [given_18, given_20, given_6, given_33, cut_4, given_27, given_0, given_2, given_30, given_24]
    have cut_12 : (2*m - th) ≤ (0:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (ep) < (1:ℤ) := by
      linarith only [given_9, given_1, given_2, cut_9, cut_7, cut_6, cut_8, given_7, given_25]
    have cut_13 : (ep) ≤ (0:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - ep) < (0:ℤ) := by
      linarith only [given_26, cut_12, cut_11, cut_1, cut_10]
    have cut_14 : (0 - ep) ≤ (-1:ℤ) := by
      clear * - cut_14_strict
      omega
    linarith only [cut_14, cut_13]

private theorem term_six_loss_cut_11 (o g a k loss R g1 zz e2 wp zd kap fw x v sc cost az orderH charge : ℤ)
    (branch8 : (g1 > 0))
    (h30 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h29 : (charge ≥ (g1 - orderH)))
    (h27 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h25 : (a = 1))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h23 : (cost = (loss - k)))
    (h22 : (sc = ((k + R) - g1)))
    (h21 : (v = (kap - (2 * x))))
    (h20 : (x = (e2 + wp)))
    (h19 : (fw = (wp + (R - g1))))
    (h18 : (k = (2 * kap)))
    (h17 : (wp ≥ (g + zd)))
    (h12 : (zz = 1))
    (h9 : (o = ((2 * e2) + zz)))
    (h8 : (zd ≥ 0))
    (h6 : (loss ≤ (0 + 0)))
    (h1 : (o ≥ 0))
    (h0 : (g ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_contra failed_goal
  have integer_choices : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
    have original_choices_0 : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
      clear * - h30
      first | exact h30 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · have given_0 : (0 - g1) ≤ (-1:ℤ) := by
      clear * - branch8
      omega
    have given_31 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_0, given_31]
  · have given_1 : (g1 - charge - orderH) ≤ (0:ℤ) := by
      clear * - h29
      omega
    have given_2 : (4*az + sc + zz - zd - 4*x - 3*v) ≤ (0:ℤ) := by
      clear * - h27
      omega
    have given_3 : (zd + 4*x + 3*v - 4*az - sc - zz) ≤ (0:ℤ) := by
      clear * - h27
      omega
    have given_4 : (0 - 4*sc - zz - a) ≤ (-18:ℤ) := by
      clear * - h26
      omega
    have given_5 : (a) ≤ (1:ℤ) := by
      clear * - h25
      omega
    have given_7 : (loss + o + 2*fw) ≤ (0:ℤ) := by
      clear * - h24
      omega
    have given_8 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
      clear * - h24
      omega
    have given_9 : (cost + k - loss) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_11 : (g1 + sc - k - R) ≤ (0:ℤ) := by
      clear * - h22
      omega
    have given_12 : (k + R - g1 - sc) ≤ (0:ℤ) := by
      clear * - h22
      omega
    have given_13 : (2*x + v - kap) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_14 : (kap - 2*x - v) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_15 : (x - e2 - wp) ≤ (0:ℤ) := by
      clear * - h20
      omega
    have given_16 : (e2 + wp - x) ≤ (0:ℤ) := by
      clear * - h20
      omega
    have given_17 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
      clear * - h19
      omega
    have given_18 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
      clear * - h19
      omega
    have given_19 : (k - 2*kap) ≤ (0:ℤ) := by
      clear * - h18
      omega
    have given_20 : (2*kap - k) ≤ (0:ℤ) := by
      clear * - h18
      omega
    have given_21 : (zd + g - wp) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_22 : (zz) ≤ (1:ℤ) := by
      clear * - h12
      omega
    have given_23 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - h12
      omega
    have given_24 : (o - zz - 2*e2) ≤ (0:ℤ) := by
      clear * - h9
      omega
    have given_25 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
      clear * - h9
      omega
    have given_26 : (0 - zd) ≤ (0:ℤ) := by
      clear * - h8
      omega
    have given_27 : (loss) ≤ (0:ℤ) := by
      clear * - h6
      omega
    have given_28 : (0 - o) ≤ (0:ℤ) := by
      clear * - h1
      omega
    have given_29 : (0 - g) ≤ (0:ℤ) := by
      clear * - h0
      omega
    have given_30 : (7*charge + 48*x - 28*cost) ≤ (167:ℤ) := by
      clear * - failed_goal
      omega
    have given_31 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have cut_0_strict : (az) < (1:ℤ) := by
      linarith only [given_20, given_22, given_8, given_13, given_28, given_24, given_30, given_27, given_12, given_9, given_1, given_2, given_29, given_31, given_16, given_26, given_21, given_17]
    have cut_0 : (az) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - x) < (1:ℤ) := by
      linarith only [given_21, given_28, given_24, given_29, given_22, given_16, given_26]
    have cut_1 : (0 - x) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - v) < (-1:ℤ) := by
      linarith only [given_18, given_27, given_9, given_7, given_30, given_14, given_4, given_25, given_19, given_1, given_23, given_31, given_5, given_11, given_15]
    have cut_2 : (0 - v) ≤ (-2:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - cost) < (7:ℤ) := by
      linarith only [given_31, given_30, given_22, given_1, given_21, given_26, given_29, given_28, given_24, given_16]
    have cut_3 : (0 - cost) ≤ (6:ℤ) := by
      clear * - cut_3_strict
      omega
    linarith only [given_22, cut_2, given_15, given_9, given_3, cut_0, given_11, cut_3, given_14, given_25, given_26, given_7, given_18, given_19, cut_1]

private theorem term_six_loss_cut_13 (o g a k loss R g1 zz e2 wp zd kap fw x v sc cost az charge : ℤ)
    (h28 : (charge ≥ 0))
    (h27 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h25 : (a = 1))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h23 : (cost = (loss - k)))
    (h22 : (sc = ((k + R) - g1)))
    (h21 : (v = (kap - (2 * x))))
    (h20 : (x = (e2 + wp)))
    (h19 : (fw = (wp + (R - g1))))
    (h18 : (k = (2 * kap)))
    (h17 : (wp ≥ (g + zd)))
    (h12 : (zz = 1))
    (h9 : (o = ((2 * e2) + zz)))
    (h8 : (zd ≥ 0))
    (h6 : (loss ≤ (0 + 0)))
    (h1 : (o ≥ 0))
    (h0 : (g ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_contra failed_goal
  have given_0 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have given_1 : (4*az + sc + zz - zd - 4*x - 3*v) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have given_2 : (zd + 4*x + 3*v - 4*az - sc - zz) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have given_3 : (0 - 4*sc - zz - a) ≤ (-18:ℤ) := by
    clear * - h26
    omega
  have given_4 : (a) ≤ (1:ℤ) := by
    clear * - h25
    omega
  have given_6 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_7 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have given_8 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have given_10 : (sc + g1 - k - R) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_11 : (k + R - sc - g1) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have given_12 : (2*x + v - kap) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_13 : (kap - 2*x - v) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have given_14 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_15 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have given_16 : (fw + g1 - R - wp) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have given_17 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have given_18 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have given_19 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have given_20 : (zd + g - wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have given_21 : (zz) ≤ (1:ℤ) := by
    clear * - h12
    omega
  have given_22 : (0 - zz) ≤ (-1:ℤ) := by
    clear * - h12
    omega
  have given_23 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have given_24 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have given_25 : (0 - zd) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have given_26 : (loss) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have given_27 : (0 - o) ≤ (0:ℤ) := by
    clear * - h1
    omega
  have given_28 : (0 - g) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have given_29 : (7*charge + 48*x - 28*cost) ≤ (167:ℤ) := by
    clear * - failed_goal
    omega
  have cut_0_strict : (az) < (1:ℤ) := by
    linarith only [given_16, given_25, given_27, given_11, given_1, given_21, given_7, given_8, given_29, given_28, given_19, given_23, given_12, given_0, given_26, given_15, given_20]
  have cut_0 : (az) ≤ (0:ℤ) := by
    clear * - cut_0_strict
    omega
  have cut_1_strict : (0 - x) < (1:ℤ) := by
    linarith only [given_20, given_28, given_21, given_25, given_15, given_23, given_27]
  have cut_1 : (0 - x) ≤ (0:ℤ) := by
    clear * - cut_1_strict
    omega
  have cut_2_strict : (0 - v) < (-1:ℤ) := by
    linarith only [given_8, given_6, given_10, given_0, given_29, given_26, given_17, given_13, given_4, given_14, given_22, given_18, given_3, given_24]
  have cut_2 : (0 - v) ≤ (-2:ℤ) := by
    clear * - cut_2_strict
    omega
  have cut_3_strict : (0 - cost) < (7:ℤ) := by
    linarith only [given_28, given_29, given_15, given_21, given_23, given_0, given_20, given_25, given_27]
  have cut_3 : (0 - cost) ≤ (6:ℤ) := by
    clear * - cut_3_strict
    omega
  linarith only [cut_1, given_25, cut_3, given_13, given_8, given_24, cut_0, given_2, cut_2, given_21, given_6, given_14, given_10, given_18, given_17]

private theorem term_six_loss_cut_15 (o g a h yy m k P loss R th ep pb g1 zz e2 wp kap fw x sc cost charge : ℤ)
    (branch8 : (¬(g1 > 0)))
    (branch0 : (¬(ep > (th - m))))
    (h28 : (charge ≥ 0))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h25 : (a = 1))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h23 : (cost = (loss - k)))
    (h22 : (sc = ((k + R) - g1)))
    (h20 : (x = (e2 + wp)))
    (h19 : (fw = (wp + (R - g1))))
    (h18 : (k = (2 * kap)))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h14 : (P = (e2 + (2 * wp))))
    (h13 : (wp ≥ 0))
    (h12 : (zz = 0))
    (h10 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h9 : (o = ((2 * e2) + zz)))
    (h7 : ((yy = 0) ∨ (yy = 1)))
    (h6 : (loss ≤ (((2 * m) - th) + 0)))
    (h5 : (ep = ((m + 1) / 2)))
    (h3 : (th = (o + (2 * g))))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h1 : (o ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_contra failed_goal
  have shared_fact_0 : (g1) ≤ (0:ℤ) := by
    clear * - branch8
    omega
  have shared_fact_1 : (ep + m - th) ≤ (0:ℤ) := by
    clear * - branch0
    omega
  have shared_fact_2 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have shared_fact_3 : (0 - a - zz - 4*sc) ≤ (-18:ℤ) := by
    clear * - h26
    omega
  have shared_fact_4 : (a) ≤ (1:ℤ) := by
    clear * - h25
    omega
  have shared_fact_5 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_6 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_7 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_8 : (g1 + sc - k - R) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have shared_fact_10 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_11 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_12 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_13 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_14 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_15 : (0 - wp) ≤ (0:ℤ) := by
    clear * - h13
    omega
  have shared_fact_16 : (zz) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have shared_fact_17 : (0 - zz) ≤ (0:ℤ) := by
    clear * - h12
    omega
  have shared_fact_18 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_19 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_20 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_21 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_22 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_23 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_24 : (2*o + yy - a - h) ≤ (0:ℤ) := by
    clear * - h2
    omega
  have shared_fact_25 : (0 - o) ≤ (0:ℤ) := by
    clear * - h1
    omega
  have shared_fact_26 : (7*charge + 48*x - 28*cost) ≤ (167:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_27 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_28 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have integer_choices : ((yy = 0)) ∨ ((yy = 1)) := by
    have original_choices_0 : ((yy = 0)) ∨ ((yy = 1)) := by
      clear * - h7
      first | exact h7 | omega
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
    have given_10 := shared_fact_8
    have given_13 := shared_fact_9
    have given_15 := shared_fact_10
    have given_16 := shared_fact_11
    have given_17 := shared_fact_12
    have given_18 := shared_fact_13
    have given_19 := shared_fact_14
    have given_21 := shared_fact_15
    have given_22 := shared_fact_16
    have given_23 := shared_fact_17
    have given_24 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_30 := shared_fact_22
    have given_31 := shared_fact_23
    have given_34 := shared_fact_24
    have given_35 := shared_fact_25
    have given_36 := shared_fact_26
    have given_38 : (0 - yy) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_27
    have given_42 := shared_fact_28
    have cut_0_strict : (k) < (7:ℤ) := by
      linarith only [given_6, given_4, given_21, given_34, given_30, given_39, given_19, given_42, given_1, given_35, given_31, given_15, given_38, given_28, given_0, given_8, given_13, given_2, given_36, given_22, given_24, given_26, given_18]
    have cut_0 : (k) ≤ (6:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (e2) < (1:ℤ) := by
      linarith only [given_36, given_38, given_4, given_31, given_30, given_3, given_2, given_24, given_10, given_39, given_42, given_23, given_1, given_15, given_27, given_0, given_19, given_28, given_8, given_18, given_13, given_6, given_34, given_21]
    have cut_1 : (e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - sc) < (-4:ℤ) := by
      linarith only [given_3, given_4, given_22]
    have cut_2 : (0 - sc) ≤ (-5:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - cost) < (6:ℤ) := by
      linarith only [given_26, given_35, given_21, given_22, given_13, given_36, given_2]
    have cut_3 : (0 - cost) ≤ (5:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - fw) < (1:ℤ) := by
      linarith only [cut_2, given_4, given_0, given_31, given_15, given_42, given_1, given_38, given_24, given_7, given_39, cut_0, given_19, given_18, given_34, given_10, cut_1, given_30, given_28]
    have cut_4 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - kap) < (-2:ℤ) := by
      linarith only [cut_3, given_35, given_10, given_6, given_8, given_16, cut_2, given_21, given_15]
    have cut_5 : (0 - kap) ≤ (-3:ℤ) := by
      clear * - cut_5_strict
      omega
    linarith only [given_35, cut_3, cut_5, given_8, cut_4, given_17, given_6]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_4 := shared_fact_4
    have given_6 := shared_fact_5
    have given_7 := shared_fact_6
    have given_8 := shared_fact_7
    have given_10 := shared_fact_8
    have given_13 := shared_fact_9
    have given_15 := shared_fact_10
    have given_16 := shared_fact_11
    have given_17 := shared_fact_12
    have given_18 := shared_fact_13
    have given_19 := shared_fact_14
    have given_21 := shared_fact_15
    have given_22 := shared_fact_16
    have given_23 := shared_fact_17
    have given_24 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_30 := shared_fact_22
    have given_31 := shared_fact_23
    have given_34 := shared_fact_24
    have given_35 := shared_fact_25
    have given_36 := shared_fact_26
    have given_38 : (0 - yy) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_27
    have given_42 := shared_fact_28
    have cut_0_strict : (0 - sc) < (-4:ℤ) := by
      linarith only [given_4, given_3, given_22]
    have cut_0 : (0 - sc) ≤ (-5:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - fw) < (1:ℤ) := by
      linarith only [given_42, given_23, given_3, given_1, given_2, given_24, given_36, given_31, given_0, given_27, given_28, given_35, given_8, given_30, given_18, given_38, given_19, given_13, given_15, given_34, given_4, given_7, given_39, given_10]
    have cut_1 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - cost) < (6:ℤ) := by
      linarith only [given_22, given_13, given_2, given_36, given_35, given_26, given_21]
    have cut_2 : (0 - cost) ≤ (5:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (kap) < (3:ℤ) := by
      linarith only [given_17, cut_2, given_35, given_8, cut_1, given_6]
    have cut_3 : (kap) ≤ (2:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - kap) < (-2:ℤ) := by
      linarith only [given_6, given_21, given_8, given_35, given_15, cut_0, given_10, cut_2, given_16]
    have cut_4 : (0 - kap) ≤ (-3:ℤ) := by
      clear * - cut_4_strict
      omega
    linarith only [cut_4, cut_3]

theorem term_six_loss (o g a h yy m k P loss R th ep pb g1 zz e2 wp zd yd kap fw x v sc cost az orderH charge : ℤ)
    (h0 : (g ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : ((a + h) = ((2 * o) + yy)))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≤ (2 * th)))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h7 : ((yy = 0) ∨ (yy = 1)))
    (h8 : (zd ≥ 0))
    (h9 : (o = ((2 * e2) + zz)))
    (h10 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h11 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h12 : (zz = (if (g1 > 0) then 1 else 0)))
    (h13 : (wp ≥ 0))
    (h14 : (P = (e2 + (2 * wp))))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h16 : (yd ≥ 0))
    (h17 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h18 : (k = (2 * kap)))
    (h19 : (fw = (wp + (R - g1))))
    (h20 : (x = (e2 + wp)))
    (h21 : (v = (kap - (2 * x))))
    (h22 : (sc = ((k + R) - g1)))
    (h23 : (cost = (loss - k)))
    (h24 : (loss = (-(o + (2 * fw)))))
    (h25 : (a = 1))
    (h26 : ((11 + a + zz + (4 * sc)) ≥ 29))
    (h27 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h28 : (charge ≥ 0))
    (h29 : (charge ≥ (g1 - orderH)))
    (h30 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h31 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h32 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + -168)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h11 branch0
    clear h11
    by_cases branch1 : (g1 > 0)
    · rw [if_pos branch1] at h12
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h6
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h10
          by_cases branch4 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch4] at h17
            clear * - premise0 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h15 h14 h12 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
            exact term_six_loss_cut_0 o g a h yy m k P loss R th ep pb g1 zz e2 wp zd kap fw x v sc cost az orderH charge premise0 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h15 h14 h12 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1
          · rw [min_eq_right (le_of_not_ge branch4)] at h17
            clear * - branch1 premise0 h28 h26 h25 h24 h23 h22 h20 h19 h17 h16 h15 h14 h12 h10 h9 h7 h5 h4 h3 h2 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h10
          by_cases branch5 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch5] at h17
            clear * - premise0 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h15 h14 h12 h10 h9 h8 h6 h4 h3
            exact term_six_loss_cut_2 o g a m k P loss R th pb g1 zz e2 wp zd kap fw x v sc cost az orderH charge premise0 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h15 h14 h12 h10 h9 h8 h6 h4 h3
          · rw [min_eq_right (le_of_not_ge branch5)] at h17
            clear * - branch1 premise0 h28 h26 h25 h24 h23 h22 h20 h19 h17 h16 h15 h14 h12 h10 h9 h4 h3 h1
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h6
        clear * - branch2 branch0 h5 h3 h1 h0
        omega
    · rw [if_neg branch1] at h12
      by_cases branch6 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch6] at h6
        by_cases branch7 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch7] at h10
          clear * - branch1 h28 h26 h25 h24 h23 h22 h20 h19 h18 h15 h14 h13 h12 h10 h9 h7 h6 h5 h4 h3 h2 h1
          exact term_six_loss_cut_5 o g a h yy m k P loss R th ep pb g1 zz e2 wp kap fw x sc cost charge branch1 h28 h26 h25 h24 h23 h22 h20 h19 h18 h15 h14 h13 h12 h10 h9 h7 h6 h5 h4 h3 h2 h1
        · rw [max_eq_left (le_of_not_ge branch7)] at h10
          clear * - branch1 premise0 branch0 h28 h26 h25 h24 h23 h22 h20 h19 h15 h14 h12 h10 h9 h5 h4 h3
          omega
      · rw [max_eq_left (le_of_not_ge branch6)] at h6
        clear * - branch6 branch0 h5 h3 h1 h0
        omega
  · clear h11
    by_cases branch8 : (g1 > 0)
    · rw [if_pos branch8] at h12
      by_cases branch9 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch9] at h6
        by_cases branch10 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch10] at h10
          by_cases branch11 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch11] at h17
            clear * - branch9 branch8 branch0 h30 h29 h26 h25 h24 h23 h22 h20 h19 h17 h12 h9 h8 h6 h5 h3
            omega
          · rw [min_eq_right (le_of_not_ge branch11)] at h17
            clear * - branch8 branch0 h28 h26 h25 h24 h23 h22 h20 h19 h17 h16 h15 h14 h12 h10 h9 h7 h6 h5 h3 h2 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch10)] at h10
          clear * - branch10 branch9 branch0 h28 h26 h25 h24 h23 h22 h20 h19 h13 h12 h9 h7 h6 h5 h3 h2
          exact term_six_loss_cut_10 o g a h yy m k loss R th ep g1 zz e2 wp fw x sc cost charge branch10 branch9 branch0 h28 h26 h25 h24 h23 h22 h20 h19 h13 h12 h9 h7 h6 h5 h3 h2
      · rw [max_eq_left (le_of_not_ge branch9)] at h6
        by_cases branch12 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch12] at h10
          by_cases branch13 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch13] at h17
            clear * - branch8 h30 h29 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h12 h9 h8 h6 h1 h0
            exact term_six_loss_cut_11 o g a k loss R g1 zz e2 wp zd kap fw x v sc cost az orderH charge branch8 h30 h29 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h12 h9 h8 h6 h1 h0
          · rw [min_eq_right (le_of_not_ge branch13)] at h17
            clear * - branch8 h30 h29 h26 h25 h24 h23 h22 h20 h19 h17 h16 h12 h9 h6 h1
            omega
        · rw [max_eq_left (le_of_not_ge branch12)] at h10
          by_cases branch14 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch14] at h17
            clear * - h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h12 h9 h8 h6 h1 h0
            exact term_six_loss_cut_13 o g a k loss R g1 zz e2 wp zd kap fw x v sc cost az charge h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h12 h9 h8 h6 h1 h0
          · rw [min_eq_right (le_of_not_ge branch14)] at h17
            clear * - branch12 branch9 branch8 h28 h26 h25 h24 h23 h22 h20 h19 h17 h16 h12 h9 h7 h6 h5 h3 h2 h0
            omega
    · rw [if_neg branch8] at h12
      by_cases branch15 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch15] at h6
        by_cases branch16 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch16] at h10
          clear * - branch8 branch0 h28 h26 h25 h24 h23 h22 h20 h19 h18 h15 h14 h13 h12 h10 h9 h7 h6 h5 h3 h2 h1
          exact term_six_loss_cut_15 o g a h yy m k P loss R th ep pb g1 zz e2 wp kap fw x sc cost charge branch8 branch0 h28 h26 h25 h24 h23 h22 h20 h19 h18 h15 h14 h13 h12 h10 h9 h7 h6 h5 h3 h2 h1
        · rw [max_eq_left (le_of_not_ge branch16)] at h10
          clear * - branch16 branch0 h28 h26 h25 h24 h23 h22 h20 h19 h13 h12 h9 h7 h6 h5 h3 h2 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch15)] at h6
        clear * - h28 h26 h25 h24 h23 h22 h20 h19 h18 h13 h12 h9 h6 h1
        omega


end B6407TerminalOrderArithmetic
