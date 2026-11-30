import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace B6407TerminalOrderArithmetic
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
set_option Elab.async false

private theorem term_exterior_small_cut_0 (o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise1 : ((th - m - 0 - a) = (2 * R)))
    (premise0 : (charge ≥ (g1 - 8)))
    (h27 : ((g1 % 8) = 0))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ wp))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h7 : (th = (o + (2 * g))))
    (h6 : (h ≥ 0))
    (h5 : (o ≥ 0))
    (h4 : (a ≥ 0))
    (h3 : (g ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise1
    omega
  have shared_fact_1 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_2 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_3 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_4 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_5 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_6 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_7 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_9 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_10 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_11 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_12 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_13 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_14 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_15 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_16 : (0 - h) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_17 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_18 : (0 - a) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_19 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_20 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_21 : (6*charge + 16*sc + 40*x - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_22 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_23 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_24 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_25 : (th - m - a - 2*R) ≤ (0:ℤ) := by
    clear * - premise1
    omega
  have shared_fact_26 : (g1 - charge) ≤ (8:ℤ) := by
    clear * - premise0
    omega
  have shared_fact_27 : (g1 - 8*(g1 / 8)) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have shared_fact_28 : (8*(g1 / 8) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have shared_fact_29 : (loss - cost - k) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_30 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_31 : (wp - g - zd) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_32 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_33 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_1 := shared_fact_0
    have given_5 := shared_fact_1
    have given_6 := shared_fact_2
    have given_7 := shared_fact_3
    have given_10 := shared_fact_4
    have given_12 := shared_fact_5
    have given_13 := shared_fact_6
    have given_14 := shared_fact_7
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_19 := shared_fact_10
    have given_21 := shared_fact_11
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_33 := shared_fact_20
    have given_34 := shared_fact_21
    have given_35 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_40 := shared_fact_22
    have given_43 := shared_fact_23
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_24, given_32, given_17, given_7, given_35, given_12, given_31, given_40, given_26, given_29, given_30, given_1, given_23, given_43, given_33, given_21, given_16, given_13, given_10, given_34, given_6, given_37, given_19]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - pb) < (0:ℤ) := by
      linarith only [given_12, given_32, given_5, given_28, given_14, given_26, given_10, given_23, given_33, given_17, given_37, given_43, given_24, given_30, given_7, given_35, given_21, given_16, given_34]
    have cut_1 : (0 - pb) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_0, cut_1]
  · have given_1 := shared_fact_0
    have given_5 := shared_fact_1
    have given_7 := shared_fact_3
    have given_10 := shared_fact_4
    have given_12 := shared_fact_5
    have given_14 := shared_fact_7
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_19 := shared_fact_10
    have given_21 := shared_fact_11
    have given_22 := shared_fact_24
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_33 := shared_fact_20
    have given_34 := shared_fact_21
    have given_35 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_40 := shared_fact_22
    have given_43 := shared_fact_23
    have cut_0_strict : (e2) < (0:ℤ) := by
      linarith only [given_22, given_17, given_32, given_12, given_10, given_14, given_24, given_16, given_31, given_1, given_40, given_38, given_26, given_23, given_29, given_19, given_7, given_35, given_43, given_5, given_33, given_34, given_28]
    have cut_0 : (e2) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_37, given_30, given_21]
    have cut_1 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_0 := shared_fact_25
    have given_1 := shared_fact_0
    have given_2 := shared_fact_26
    have given_3 := shared_fact_27
    have given_4 := shared_fact_28
    have given_5 := shared_fact_1
    have given_6 := shared_fact_2
    have given_7 := shared_fact_3
    have given_8 := shared_fact_29
    have given_10 := shared_fact_4
    have given_11 := shared_fact_30
    have given_12 := shared_fact_5
    have given_13 := shared_fact_6
    have given_14 := shared_fact_7
    have given_15 := shared_fact_31
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_18 := shared_fact_32
    have given_19 := shared_fact_10
    have given_21 := shared_fact_11
    have given_22 := shared_fact_24
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_27 := shared_fact_33
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_33 := shared_fact_20
    have given_34 := shared_fact_21
    have given_35 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (0 - zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_40 := shared_fact_22
    have given_43 := shared_fact_23
    have cut_0_strict : (a) < (3:ℤ) := by
      linarith only [given_34, given_16, given_29, given_37, given_12, given_35, given_40, given_33, given_7, given_28, given_10, given_43, given_17, given_6, given_23, given_15, given_24, given_2, given_26, given_21, given_1, given_19, given_13]
    have cut_0 : (a) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : ((g1 / 8)) < (3:ℤ) := by
      linarith only [given_26, given_29, given_23, given_35, given_12, given_34, given_40, given_15, given_4, given_1, given_6, given_28, given_13, given_31, given_16, given_37, given_43, given_2, given_10, given_17, given_21, given_7, given_19, given_24]
    have cut_1 : ((g1 / 8)) ≤ (2:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (pb) < (2:ℤ) := by
      linarith only [given_24, given_16, given_19, given_1, given_26, given_33, given_17, given_12, given_29, given_13, given_23, given_27, given_40, given_43, given_10, given_2, given_37, given_6, given_31, given_21, given_7, given_34]
    have cut_2 : (pb) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - k) < (1:ℤ) := by
      linarith only [given_37, given_19, given_16, given_34, given_17, given_29, given_10, given_31, given_32, given_1, given_28, given_7, given_12, given_26, given_43, given_40, given_30, given_33, given_6, given_21, given_24, given_23, given_13]
    have cut_3 : (0 - k) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - x) < (1:ℤ) := by
      linarith only [given_19, given_40, given_16, given_37, given_13, given_10, given_30, given_23, given_26, given_1, given_34, given_6, given_12, given_43, given_33, given_29, given_7, given_24, given_17, given_21, given_32, given_31]
    have cut_4 : (0 - x) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - P) < (1:ℤ) := by
      linarith only [given_26, given_17, given_40, given_32, given_34, given_24, given_12, given_1, given_7, given_13, given_33, given_29, given_37, given_23, given_10, given_19, given_16, given_43, given_30, given_6, given_21, given_31]
    have cut_5 : (0 - P) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - pb) < (1:ℤ) := by
      linarith only [given_31, given_35, given_33, given_12, given_26, given_24, given_13, given_7, given_16, given_23, given_1, given_43, given_28, given_17, given_6, given_15, given_2, given_22, given_10, given_34, given_38]
    have cut_6 : (0 - pb) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + P + pb - g) < (2:ℤ) := by
      linarith only [given_26, given_1, given_24, given_34, given_37, given_19, given_29, given_40, given_13, given_12, given_6, given_43, given_33, given_31, given_2, given_23, given_21, given_28, given_7, given_10, given_17, given_15, given_35]
    have cut_7 : (R + P + pb - g) ≤ (1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (th) < (11:ℤ) := by
      linarith only [given_14, given_31, given_10, given_27, given_43, cut_1, given_19, given_37, given_5, given_16, given_24, given_12, given_23, given_34, given_17, given_1, given_29, given_40, given_2, given_21, given_3, given_26, given_7]
    have cut_8 : (th) ≤ (10:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (x) < (6:ℤ) := by
      linarith only [given_24, given_18, given_38, given_28, given_35, given_22, given_2, cut_7, given_43, given_10, given_14, given_15, given_34, cut_1, given_3, cut_6, given_7, given_26, given_0, given_11, given_5, cut_0]
    have cut_9 : (x) ≤ (5:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - R) < (6:ℤ) := by
      linarith only [given_7, given_22, given_23, given_6, given_17, given_43, given_26, given_35, given_29, given_10, given_13, given_40, given_2, given_12, given_38, given_15, given_3, given_19, given_28, given_34, given_16, cut_1, given_24]
    have cut_10 : (0 - R) ≤ (5:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (0 - cost) < (0:ℤ) := by
      linarith only [given_10, given_34, given_8, cut_4, given_33, given_12, given_21, given_37, given_6, cut_3, given_13]
    have cut_11 : (0 - cost) ≤ (-1:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - ep) < (0:ℤ) := by
      linarith only [given_23, given_32, given_17, given_12, given_13, given_10, given_43, cut_3, given_26, given_37, given_7, given_30, given_34, given_6, given_21, given_33, cut_5, given_28]
    have cut_12 : (0 - ep) ≤ (-1:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : ((g1 / 8)) < (2:ℤ) := by
      linarith only [given_23, cut_8, given_4, given_1, cut_10, given_21, given_37, given_31, cut_9, given_13, given_12, given_6]
    have cut_13 : ((g1 / 8)) ≤ (1:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - (g1 / 8)) < (0:ℤ) := by
      linarith only [given_35, given_3, given_15, cut_12, given_14, cut_11, given_5, given_7, given_38, given_22, given_16, given_24, cut_2, given_17]
    have cut_14 : (0 - (g1 / 8)) ≤ (-1:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (ep) < (6:ℤ) := by
      linarith only [given_3, given_5, given_34, cut_0, given_10, given_22, given_26, given_16, given_17, given_14, given_27, cut_13, given_7, given_24, given_35, given_33, given_38, given_0, given_19, given_43, given_12, given_29, given_40, given_15]
    have cut_15 : (ep) ≤ (5:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (0 - ep) < (-5:ℤ) := by
      linarith only [given_26, given_12, given_15, given_43, given_24, given_33, given_23, given_34, given_21, given_13, given_31, given_1, given_4, given_35, given_7, cut_14, given_28, given_6, given_10, given_37]
    have cut_16 : (0 - ep) ≤ (-6:ℤ) := by
      clear * - cut_16_strict
      omega
    linarith only [cut_15, cut_16]
  · have given_0 := shared_fact_25
    have given_1 := shared_fact_0
    have given_2 := shared_fact_26
    have given_3 := shared_fact_27
    have given_4 := shared_fact_28
    have given_5 := shared_fact_1
    have given_6 := shared_fact_2
    have given_7 := shared_fact_3
    have given_8 := shared_fact_29
    have given_10 := shared_fact_4
    have given_11 := shared_fact_30
    have given_12 := shared_fact_5
    have given_13 := shared_fact_6
    have given_14 := shared_fact_7
    have given_15 := shared_fact_31
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_18 := shared_fact_32
    have given_19 := shared_fact_10
    have given_20 : ((((th - ep - h - 0) + 1) / 2) - pb) ≤ (0:ℤ) := by
      clear * - h15
      omega
    have given_21 := shared_fact_11
    have given_22 := shared_fact_24
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_27 := shared_fact_33
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_33 := shared_fact_20
    have given_34 := shared_fact_21
    have given_35 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_40 := shared_fact_22
    have given_41 : (th - ep - h - 2*(((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - ep
      omega
    have given_43 := shared_fact_23
    have cut_0_strict : (a) < (3:ℤ) := by
      linarith only [given_2, given_1, given_37, given_24, given_6, given_23, given_13, given_19, given_34, given_43, given_26, given_17, given_29, given_21, given_35, given_16, given_33, given_10, given_12, given_40, given_15, given_28, given_7]
    have cut_0 : (a) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : ((g1 / 8)) < (3:ℤ) := by
      linarith only [given_2, given_35, given_16, given_12, given_40, given_4, given_10, given_1, given_34, given_31, given_23, given_15, given_37, given_29, given_6, given_43, given_28, given_24, given_13, given_19, given_21, given_17, given_7, given_26]
    have cut_1 : ((g1 / 8)) ≤ (2:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (pb) < (2:ℤ) := by
      linarith only [given_16, given_1, given_19, given_33, given_12, given_26, given_6, given_10, given_7, given_13, given_23, given_43, given_29, given_37, given_27, given_24, given_2, given_21, given_31, given_17, given_34, given_40]
    have cut_2 : (pb) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (h) < (3:ℤ) := by
      linarith only [given_33, given_24, given_7, given_13, given_1, given_31, given_15, given_19, given_12, given_6, given_23, given_35, given_43, given_40, given_16, given_17, given_2, given_26, given_10, given_28, given_21, given_34, given_37]
    have cut_3 : (h) ≤ (2:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - R) < (7:ℤ) := by
      linarith only [given_17, given_24, given_13, given_6, given_26, given_10, given_12, given_29, given_19, given_7, given_23, given_35, given_37, given_43, given_28, given_16, given_15, given_31, given_1, given_21, given_2, given_34, given_40]
    have cut_4 : (0 - R) ≤ (6:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - x) < (1:ℤ) := by
      linarith only [given_7, given_16, given_24, given_10, given_37, given_1, given_34, given_17, given_13, given_19, given_26, given_23, given_30, given_33, given_40, given_12, given_32, given_43, given_31, given_6, given_29, given_21]
    have cut_5 : (0 - x) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_37, given_30, given_21]
    have cut_6 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - pb) < (1:ℤ) := by
      linarith only [given_22, given_12, given_17, given_15, given_31, given_13, given_35, given_16, given_2, given_7, given_23, given_6, given_33, given_34, given_38, given_43, given_1, given_24, given_26, given_28, given_10]
    have cut_7 : (0 - pb) ≤ (0:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (2*m - th - loss) < (2:ℤ) := by
      linarith only [given_12, given_21, given_15, given_13, given_10, given_17, given_40, given_33, given_35, given_7, given_37, given_31, given_43, given_19, given_24, given_28, given_26, given_6, given_34, given_29, given_1, given_16, given_2]
    have cut_8 : (2*m - th - loss) ≤ (1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (3*charge + 8*sc + 20*x - 12*cost) < (0:ℤ) := by
      linarith only [given_34]
    have cut_9 : (3*charge + 8*sc + 20*x - 12*cost) ≤ (-1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (R + P + pb - g) < (2:ℤ) := by
      linarith only [given_19, given_1, given_24, given_7, given_21, given_35, given_15, given_10, given_6, given_29, given_13, given_28, given_43, given_34, given_17, given_23, given_37, given_2, given_31, given_33, given_12, given_40, given_26]
    have cut_10 : (R + P + pb - g) ≤ (1:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (th) < (12:ℤ) := by
      linarith only [given_7, given_3, given_43, given_37, given_2, given_23, given_21, given_16, given_27, cut_2, given_26, given_5, given_24, given_17, given_10, cut_1, given_12, given_34, given_14]
    have cut_11 : (th) ≤ (11:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (cost) < (11:ℤ) := by
      linarith only [given_31, given_29, given_5, given_14, given_23, given_17, given_38, given_40, given_22, given_28, given_1, given_35, given_7, given_26, given_19, given_16, given_15, given_24, given_43, cut_1, given_3]
    have cut_12 : (cost) ≤ (10:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (x) < (6:ℤ) := by
      linarith only [given_41, given_34, given_7, given_15, given_2, given_3, cut_0, given_22, given_38, given_14, given_5, given_11, given_28, cut_3, given_18, given_24, cut_1, given_10, given_20, cut_10, given_0, cut_8, given_35]
    have cut_13 : (x) ≤ (5:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (ep) < (11:ℤ) := by
      linarith only [given_16, given_38, given_12, given_22, given_17, given_7, cut_4, given_27, given_29, given_5, cut_1, given_3, given_40, given_34, given_19, given_2, given_14, given_24, given_10]
    have cut_14 : (ep) ≤ (10:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (0 - (g1 / 8)) < (0:ℤ) := by
      linarith only [given_32, given_24, cut_5, given_43, given_11, given_28, given_10, given_7, given_33, cut_0, given_38, given_3, given_14, cut_6, given_23, given_22, given_26, given_34, given_0, given_5]
    have cut_15 : (0 - (g1 / 8)) ≤ (-1:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (k - 2*ep) < (1:ℤ) := by
      linarith only [given_13, given_35, given_43, given_33, given_7, given_1, given_40, given_37, given_26, given_10, cut_9, given_16, given_23, given_12, given_28, given_15, given_21, given_29, given_19, given_17, given_31, given_2, given_6]
    have cut_16 : (k - 2*ep) ≤ (0:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (g + zd - wp) < (1:ℤ) := by
      linarith only [given_17, given_13, given_31, given_35, cut_2, given_26, given_33, given_34, given_2, given_1, given_24, given_28, given_43, given_7, given_12, given_22, given_16, given_10, given_38, given_6, given_23]
    have cut_17 : (g + zd - wp) ≤ (0:ℤ) := by
      clear * - cut_17_strict
      omega
    have cut_18_strict : ((g1 / 8)) < (2:ℤ) := by
      linarith only [given_31, cut_16, cut_11, given_1, given_13, given_12, given_4, given_8, given_21, given_6, cut_14, given_37, given_23, cut_13, cut_12]
    have cut_18 : ((g1 / 8)) ≤ (1:ℤ) := by
      clear * - cut_18_strict
      omega
    have cut_19_strict : (pb) < (1:ℤ) := by
      linarith only [given_34, given_19, given_33, given_21, given_10, given_43, given_26, given_2, given_13, given_36, cut_17, given_29, cut_0, given_12, given_37, given_6, given_0, given_7, given_40, given_27, given_24, given_23]
    have cut_19 : (pb) ≤ (0:ℤ) := by
      clear * - cut_19_strict
      omega
    have cut_20_strict : (0 - cost) < (-4:ℤ) := by
      linarith only [given_27, given_34, given_13, given_23, given_21, given_36, given_18, given_6, given_33, cut_15, cut_7, cut_10, given_1, cut_17, given_31, given_37, given_8, given_12, given_10, given_4]
    have cut_20 : (0 - cost) ≤ (-5:ℤ) := by
      clear * - cut_20_strict
      omega
    have cut_21_strict : (0 - k) < (-10:ℤ) := by
      linarith only [given_15, given_23, given_35, given_34, given_43, given_26, given_10, given_6, given_12, given_21, cut_15, given_24, given_33, given_31, given_37, given_4, given_28, given_1, given_7, given_13]
    have cut_21 : (0 - k) ≤ (-11:ℤ) := by
      clear * - cut_21_strict
      omega
    linarith only [given_35, given_38, given_5, given_3, cut_19, cut_21, given_16, given_14, given_17, cut_20, cut_18, given_7, given_22, given_15]

private theorem term_exterior_small_cut_1 (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd fw x sc cost charge : ℤ)
    (branch3 : (0 ≤ (th - ep - h - 0)))
    (premise1 : ((th - m - 0 - a) = (2 * R)))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ (g1 + yd)))
    (h19 : (yd ≥ 0))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h7 : (th = (o + (2 * g))))
    (h6 : (h ≥ 0))
    (h5 : (o ≥ 0))
    (h4 : (a ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (ep + h - th) ≤ (0:ℤ) := by
    clear * - branch3
    omega
  have shared_fact_1 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise1
    omega
  have shared_fact_2 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_3 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_4 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_5 : (R + k - sc - g1) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_6 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_7 : (fw + g1 - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_10 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_11 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_12 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_13 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_14 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_15 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_16 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_17 : (0 - h) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_18 : (0 - a) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_19 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_20 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_21 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_22 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_24 : (sc + g1 - R - k) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_27 : (g1 + yd - g - zd) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_28 : (0 - yd) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_29 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_3 := shared_fact_2
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_12 := shared_fact_8
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_34 : (0 - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (th) < (1:ℤ) := by
      linarith only [given_33, given_15, given_12, given_2, given_31, given_35, given_23, given_26, given_20, given_32, given_5, given_25, given_28, given_37, given_16, given_3, given_40, given_8, given_30, given_18, given_10, given_22]
    have cut_0 : (th) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - th) < (0:ℤ) := by
      linarith only [given_31, given_35, given_30, given_2, given_4, given_23, given_8, given_40, given_25, given_34, given_5, given_28, given_11, given_20, given_22, given_0, given_10, given_32]
    have cut_1 : (0 - th) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_3 := shared_fact_2
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_6 : (loss - cost - k) ≤ (0:ℤ) := by
      clear * - h25
      omega
    have given_7 := shared_fact_24
    have given_8 := shared_fact_5
    have given_9 : (x - e2 - wp) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_12 := shared_fact_8
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_21 : (2*e2 + zz - o) ≤ (0:ℤ) := by
      clear * - h14
      omega
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_34 : (0 - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (ep) < (1:ℤ) := by
      linarith only [given_12, given_22, given_20, given_32, given_37, given_35, given_5, given_26, given_15, given_10, given_33, given_28, given_25, given_16, given_8, given_31, given_23, given_18, given_40, given_0, given_3]
    have cut_0 : (ep) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - cost) < (1:ℤ) := by
      linarith only [given_26, given_4, given_35, given_18, given_31, given_30, given_16, given_28, given_37, given_34, given_10, given_8, given_20, given_32, given_15, given_40, given_25, given_11, given_23, given_6, given_2, given_22]
    have cut_1 : (0 - cost) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_35, given_33, given_31, given_10, given_26, given_5, given_20, given_18, given_25, given_16, given_0, given_8, given_37, given_23, given_4, given_32, given_15, given_40, given_22, given_11, given_28]
    have cut_2 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - x) < (1:ℤ) := by
      linarith only [given_32, given_23, given_10, given_18, given_34, given_5, given_35, given_28, given_2, given_31, given_26, given_4, given_20, given_30, given_15, given_8, given_11, given_37, given_22, given_40, given_25, given_16]
    have cut_3 : (0 - x) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (k - 2*ep) < (1:ℤ) := by
      linarith only [given_37, given_8, given_22, given_35, given_16, given_11, given_18, given_20, given_15, given_33, given_40, given_28, given_25, given_2, given_5, given_26, given_31, given_0, given_32, given_30, given_4, given_10]
    have cut_4 : (k - 2*ep) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    linarith only [given_12, cut_2, given_9, given_21, cut_1, cut_4, given_7, given_5, given_36, cut_0, cut_3, given_3]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_13 := shared_fact_27
    have given_14 := shared_fact_28
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_29 := shared_fact_29
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_31, given_25, given_33, given_37, given_4, given_30, given_35, given_28, given_23, given_2, given_16, given_29, given_18, given_13, given_8, given_26, given_32, given_10, given_40, given_11, given_15, given_20, given_5, given_22, given_14]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - pb) < (0:ℤ) := by
      linarith only [given_11, given_26, given_40, given_28, given_35, given_15, given_23, given_29, given_32, given_30, given_25, given_4, given_33, given_31, given_22, given_16, given_20, given_13, given_2, given_10, given_8, given_14, given_5, given_0]
    have cut_1 : (0 - pb) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_3 := shared_fact_2
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_7 := shared_fact_24
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_12 := shared_fact_8
    have given_13 := shared_fact_27
    have given_14 := shared_fact_28
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_29 := shared_fact_29
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_32, given_33, given_10, given_31, given_14, given_37, given_2, given_35, given_18, given_13, given_23, given_29, given_4, given_40, given_20, given_5, given_15, given_30, given_28, given_16, given_25, given_11, given_22, given_26, given_8]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_25, given_28, given_11, given_5, given_22, given_8, given_0, given_18, given_32, given_4, given_15, given_14, given_37, given_10, given_35, given_29, given_20, given_16, given_31, given_23, given_33, given_40, given_13]
    have cut_1 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_29, given_35, given_20]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (k - 2*ep) < (1:ℤ) := by
      linarith only [given_35, given_16, given_40, given_8, given_22, given_18, given_11, given_25, given_26, given_29, given_2, given_0, given_20, given_28, given_32, given_14, given_5, given_33, given_30, given_4, given_15, given_10, given_13, given_37, given_31]
    have cut_3 : (k - 2*ep) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    linarith only [given_33, given_16, given_13, cut_2, given_5, given_2, given_0, given_26, given_32, given_30, given_7, given_15, cut_3, given_3, given_22, given_12, given_14, given_31, given_28, cut_0, given_10, cut_1]

private theorem term_exterior_small_cut_3 (o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise1 : ((th - m - 0 - a) = (2 * R)))
    (premise0 : (charge ≥ (g1 - 8)))
    (h27 : ((g1 % 8) = 0))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ wp))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = ((0 + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h7 : (th = (o + (2 * g))))
    (h5 : (o ≥ 0))
    (h4 : (a ≥ 0))
    (h3 : (g ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_1 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_2 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_3 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_4 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_5 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_6 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_7 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_8 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_9 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_10 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_11 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_12 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_13 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_14 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_15 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_16 : (6*charge + 16*sc + 40*x - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_17 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_18 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_19 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_20 : (th - m - a - 2*R) ≤ (0:ℤ) := by
    clear * - premise1
    omega
  have shared_fact_21 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise1
    omega
  have shared_fact_22 : (g1 - charge) ≤ (8:ℤ) := by
    clear * - premise0
    omega
  have shared_fact_23 : (g1 - 8*(g1 / 8)) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have shared_fact_24 : (8*(g1 / 8) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have shared_fact_25 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_26 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_27 : (wp - g - zd) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_28 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_29 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_30 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_31 : (0 - a) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_32 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - failed_goal
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_5 := shared_fact_0
    have given_7 := shared_fact_1
    have given_10 := shared_fact_2
    have given_12 := shared_fact_3
    have given_14 := shared_fact_4
    have given_16 := shared_fact_5
    have given_17 := shared_fact_6
    have given_19 := shared_fact_7
    have given_21 := shared_fact_8
    have given_23 := shared_fact_9
    have given_24 := shared_fact_10
    have given_26 := shared_fact_11
    have given_28 := shared_fact_12
    have given_29 := shared_fact_13
    have given_31 := shared_fact_14
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_42 := shared_fact_18
    have cut_0_strict : (0 - ((0 + 1) / 2)) < (0:ℤ) := by
      linarith only [given_19, given_7, given_10, given_21, given_14, given_31, given_42, given_26, given_33, given_5, given_16, given_23, given_29, given_12, given_28, given_17, given_36, given_32, given_24, given_34]
    have cut_0 : (0 - ((0 + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    linarith only [given_39, cut_0]
  · have given_5 := shared_fact_0
    have given_7 := shared_fact_1
    have given_10 := shared_fact_2
    have given_12 := shared_fact_3
    have given_14 := shared_fact_4
    have given_16 := shared_fact_5
    have given_17 := shared_fact_6
    have given_19 := shared_fact_7
    have given_21 := shared_fact_8
    have given_22 := shared_fact_19
    have given_23 := shared_fact_9
    have given_24 := shared_fact_10
    have given_26 := shared_fact_11
    have given_28 := shared_fact_12
    have given_29 := shared_fact_13
    have given_31 := shared_fact_14
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_42 := shared_fact_18
    have cut_0_strict : (e2) < (0:ℤ) := by
      linarith only [given_26, given_14, given_34, given_32, given_23, given_17, given_33, given_42, given_39, given_16, given_12, given_31, given_28, given_22, given_10, given_5, given_7, given_37, given_19, given_24]
    have cut_0 : (e2) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_21, given_29, given_36]
    have cut_1 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_0 := shared_fact_20
    have given_1 := shared_fact_21
    have given_2 := shared_fact_22
    have given_3 := shared_fact_23
    have given_4 := shared_fact_24
    have given_5 := shared_fact_0
    have given_6 := shared_fact_25
    have given_7 := shared_fact_1
    have given_10 := shared_fact_2
    have given_12 := shared_fact_3
    have given_13 := shared_fact_26
    have given_14 := shared_fact_4
    have given_15 := shared_fact_27
    have given_16 := shared_fact_5
    have given_17 := shared_fact_6
    have given_18 := shared_fact_28
    have given_19 := shared_fact_7
    have given_20 := shared_fact_29
    have given_21 := shared_fact_8
    have given_22 := shared_fact_19
    have given_23 := shared_fact_9
    have given_24 := shared_fact_10
    have given_26 := shared_fact_11
    have given_27 := shared_fact_30
    have given_28 := shared_fact_12
    have given_29 := shared_fact_13
    have given_30 := shared_fact_31
    have given_31 := shared_fact_14
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_40 := shared_fact_32
    have given_42 := shared_fact_18
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_39, given_19]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_39]
    have cut_1 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - k) < (1:ℤ) := by
      linarith only [given_13, given_6, given_42, given_24, given_29, given_26, given_36, given_17, given_19, given_31, given_28, given_39, given_23, given_16, given_32, given_21, given_12, given_30, given_7, given_10, given_33, given_1]
    have cut_2 : (0 - k) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (g + zd - wp) < (1:ℤ) := by
      linarith only [given_2, given_22, given_13, given_7, given_1, given_37, given_19, given_30, given_10, given_42, given_28, given_17, given_12, given_23, given_26, given_39, given_16, given_34, given_32, given_24, given_33, given_6]
    have cut_3 : (g + zd - wp) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (R + P + pb - g) < (1:ℤ) := by
      linarith only [given_7, given_32, given_6, given_28, given_26, given_15, given_12, given_39, given_1, given_13, given_24, given_19, given_30, given_42, given_33, given_37, given_17, given_10, given_22, given_23, given_2, given_34]
    have cut_4 : (R + P + pb - g) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (a) < (1:ℤ) := by
      linarith only [given_7, given_37, given_26, given_23, given_2, given_34, given_19, given_32, given_13, given_15, given_10, given_33, given_17, given_24, given_1, given_12, given_6, given_28, cut_1, given_22, given_16, given_42]
    have cut_5 : (a) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : ((g1 / 8)) < (2:ℤ) := by
      linarith only [cut_1, given_24, given_1, given_22, given_6, given_37, given_19, given_33, given_2, given_26, given_23, given_7, given_42, given_4, given_15, given_34, given_28, given_17, given_12, given_10, given_13, given_30, given_16]
    have cut_6 : ((g1 / 8)) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - (g1 / 8)) < (0:ℤ) := by
      linarith only [given_34, given_3, given_7, given_16, given_32, given_17, given_33, cut_0, given_31, given_10, given_37, given_12, given_22, given_14, cut_2, given_29, given_15, given_5]
    have cut_7 : (0 - (g1 / 8)) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (2*m - th - loss) < (1:ℤ) := by
      linarith only [given_26, given_6, given_32, given_37, given_15, given_34, given_2, given_22, given_10, given_1, given_17, given_12, given_13, cut_1, given_19, given_16, given_42, given_33, given_24, given_30, given_28, given_7]
    have cut_8 : (2*m - th - loss) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (th) < (6:ℤ) := by
      linarith only [cut_3, given_27, given_20, given_18, given_14, given_35, given_3, cut_8, given_36, cut_5, given_40, given_0, cut_6, given_21, cut_4, given_5]
    have cut_9 : (th) ≤ (5:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - th) < (-5:ℤ) := by
      linarith only [given_23, given_13, cut_7, given_19, given_1, given_16, given_30, cut_1, given_6, given_28, given_15, given_34, given_22, given_37, given_4, given_17]
    have cut_10 : (0 - th) ≤ (-6:ℤ) := by
      clear * - cut_10_strict
      omega
    linarith only [cut_10, cut_9]
  · have given_0 := shared_fact_20
    have given_1 := shared_fact_21
    have given_2 := shared_fact_22
    have given_3 := shared_fact_23
    have given_4 := shared_fact_24
    have given_5 := shared_fact_0
    have given_6 := shared_fact_25
    have given_7 := shared_fact_1
    have given_10 := shared_fact_2
    have given_12 := shared_fact_3
    have given_13 := shared_fact_26
    have given_14 := shared_fact_4
    have given_15 := shared_fact_27
    have given_16 := shared_fact_5
    have given_17 := shared_fact_6
    have given_18 := shared_fact_28
    have given_19 := shared_fact_7
    have given_20 := shared_fact_29
    have given_21 := shared_fact_8
    have given_22 := shared_fact_19
    have given_23 := shared_fact_9
    have given_24 := shared_fact_10
    have given_26 := shared_fact_11
    have given_27 := shared_fact_30
    have given_28 := shared_fact_12
    have given_29 := shared_fact_13
    have given_30 := shared_fact_31
    have given_31 := shared_fact_14
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_40 := shared_fact_32
    have given_42 := shared_fact_18
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_39, given_19]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_39]
    have cut_1 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_29, given_21, given_36]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - ep) < (1:ℤ) := by
      linarith only [given_29, given_26, given_13, given_10, given_33, given_36, given_19, given_31, given_42, given_23, given_21, given_24, given_12, given_28, given_16, given_7, given_39, given_17, given_6, given_32, given_1, given_30]
    have cut_3 : (0 - ep) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (g + zd - wp) < (1:ℤ) := by
      linarith only [given_12, given_37, given_13, given_42, given_32, given_1, given_33, given_17, given_34, given_19, given_24, given_30, given_10, given_7, given_16, given_22, given_39, given_23, given_2, given_6, given_26, given_28]
    have cut_4 : (g + zd - wp) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (R + P + pb - g) < (1:ℤ) := by
      linarith only [given_37, given_24, given_23, given_12, given_19, given_26, given_30, given_13, given_15, given_10, given_39, given_32, given_17, given_33, given_34, given_2, given_6, given_42, given_7, given_22, given_28, given_1]
    have cut_5 : (R + P + pb - g) ≤ (0:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (a) < (1:ℤ) := by
      linarith only [given_7, given_17, given_2, given_28, given_10, given_12, given_23, given_26, given_6, given_15, given_37, given_24, given_16, cut_0, given_22, given_33, given_34, given_1, given_32, given_13, given_42]
    have cut_6 : (a) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : ((g1 / 8)) < (2:ℤ) := by
      linarith only [given_34, given_26, given_4, given_12, given_22, given_13, given_7, cut_1, given_15, given_17, given_28, given_24, given_30, given_2, given_23, given_6, given_19, given_37, given_33, given_42, given_1, given_16, given_10]
    have cut_7 : ((g1 / 8)) ≤ (1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - (g1 / 8)) < (0:ℤ) := by
      linarith only [given_31, given_34, given_17, given_33, given_32, cut_3, given_5, given_24, given_3, cut_2, given_10, cut_0, given_15, given_14, given_12, given_7, given_22, given_16, given_37]
    have cut_8 : (0 - (g1 / 8)) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (2*m - th - loss) < (1:ℤ) := by
      linarith only [cut_1, given_17, given_15, given_26, given_2, given_32, given_28, given_19, given_16, given_6, given_34, given_24, given_12, given_22, given_13, given_33, given_37, given_1, given_42, given_10, given_30, given_7]
    have cut_9 : (2*m - th - loss) ≤ (0:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (th) < (6:ℤ) := by
      linarith only [cut_7, cut_4, cut_6, given_3, given_5, given_40, cut_5, given_27, given_35, given_18, given_21, given_14, given_0, given_36, cut_9, given_20]
    have cut_10 : (th) ≤ (5:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (0 - th) < (-5:ℤ) := by
      linarith only [given_34, given_1, given_23, given_16, given_13, given_30, given_19, cut_1, given_22, given_17, given_6, given_4, given_37, cut_8, given_28, given_15]
    have cut_11 : (0 - th) ≤ (-6:ℤ) := by
      clear * - cut_11_strict
      omega
    linarith only [cut_10, cut_11]

private theorem term_exterior_small_cut_7 (o g h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (branch1 : (¬(ep > (th - m))))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h20 : (wp ≥ (g + zd)))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h8 : (m ≥ 0))
    (h6 : (h ≥ 0))
    (h5 : (o ≥ 0))
    (h3 : (g ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (ep + m - th) ≤ (0:ℤ) := by
    clear * - branch1
    omega
  have shared_fact_1 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_2 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_3 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_5 : (k + R - sc - g1) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_6 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_7 : (fw + g1 - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_10 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_11 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_12 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_13 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_14 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_15 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_16 : (0 - m) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have shared_fact_17 : (0 - h) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_18 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_19 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_20 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_21 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_22 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_23 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_24 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_25 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_5 : (sc + g1 - k - R) ≤ (0:ℤ) := by
      clear * - h24
      omega
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_9 := shared_fact_7
    have given_10 := shared_fact_8
    have given_12 := shared_fact_9
    have given_13 := shared_fact_10
    have given_15 := shared_fact_11
    have given_17 := shared_fact_12
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_24 := shared_fact_17
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_29 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_30 : (0 - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_33 := shared_fact_22
    have given_36 := shared_fact_23
    have cut_0_strict : (m) < (1:ℤ) := by
      linarith only [given_20, given_28, given_17, given_8, given_36, given_26, given_24, given_3, given_13, given_22, given_12, given_6, given_10, given_19, given_25, given_29, given_1, given_0, given_15, given_27, given_31, given_33]
    have cut_0 : (m) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (o) < (1:ℤ) := by
      linarith only [given_24, given_15, given_22, given_19, given_28, given_6, given_33, given_1, given_3, given_10, given_27, given_17, given_20, given_13, given_29, given_23, given_26, given_8, given_12, given_0, given_31, given_36]
    have cut_1 : (o) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (fw) < (1:ℤ) := by
      linarith only [given_15, given_33, given_25, given_29, given_17, given_23, given_19, given_20, given_36, given_22, given_28, given_10, given_3, given_26, given_27, given_31, given_13, given_1, given_24, given_8, given_6, given_12]
    have cut_2 : (fw) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R) < (3:ℤ) := by
      linarith only [given_1, given_13, given_25, given_22, given_15, given_24, given_20, given_33, given_31, given_23, given_19, given_3, given_27, given_28, given_10, given_8, given_6, given_29, given_36, given_12, given_26, given_17]
    have cut_3 : (R) ≤ (2:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - sc) < (0:ℤ) := by
      linarith only [given_22, given_23, given_19, given_20, given_17, given_6, given_27, given_8, given_31, given_9, given_28, given_2, given_36, given_0, given_3]
    have cut_4 : (0 - sc) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [given_6, given_31, given_28, given_19, given_1, given_27, given_26, given_15, given_12, given_23, given_13, given_29, given_17, given_20, given_0, given_25, given_3, given_10, given_36, given_8, given_22]
    have cut_5 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (k - 2*ep) < (1:ℤ) := by
      linarith only [given_6, given_29, given_0, given_19, given_27, given_12, given_28, given_15, given_8, given_22, given_13, given_17, given_26, given_1, given_33, given_36, given_10, given_24, given_23, given_25, given_3, given_31]
    have cut_6 : (k - 2*ep) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_2, given_2, given_33, cut_1, given_30, cut_0, given_24, cut_6, cut_3, given_19, cut_5, cut_4, given_5]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_10 := shared_fact_8
    have given_12 := shared_fact_9
    have given_13 := shared_fact_10
    have given_15 := shared_fact_11
    have given_17 := shared_fact_12
    have given_18 := shared_fact_24
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_24 := shared_fact_17
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_29 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_32 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_33 := shared_fact_22
    have given_36 := shared_fact_23
    have cut_0_strict : (pb) < (2:ℤ) := by
      linarith only [given_1, given_13, given_28, given_8, given_3, given_12, given_36, given_15, given_27, given_6, given_22, given_24, given_25, given_29, given_19, given_33, given_31, given_20, given_10, given_17, given_26, given_23]
    have cut_0 : (pb) ≤ (1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - fw) < (1:ℤ) := by
      linarith only [given_22, given_12, given_36, given_10, given_23, given_33, given_13, given_19, given_31, given_0, given_29, given_15, given_28, given_26, given_24, given_6, given_20, given_2, given_27, given_8, given_17, given_3]
    have cut_1 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_31, given_17, given_25]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [given_3, given_29, given_13, given_22, cut_2, given_27, cut_0, given_8, given_12, cut_1, given_28, given_10, given_32, given_18, given_26, given_1, given_23, given_6, given_20, given_36]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_9 := shared_fact_7
    have given_11 := shared_fact_25
    have given_17 := shared_fact_12
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_30 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 := shared_fact_23
    linarith only [given_36, given_27, given_30, given_2, given_3, given_9, given_8, given_20, given_28, given_26, given_23, given_19, given_17, given_0, given_6, given_31, given_25, given_11, given_22]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_9 := shared_fact_7
    have given_11 := shared_fact_25
    have given_17 := shared_fact_12
    have given_18 := shared_fact_24
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_30 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_32 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_36 := shared_fact_23
    have cut_0_strict : (0 - loss) < (1:ℤ) := by
      linarith only [given_28, given_9, given_2, given_23, given_30, given_36, given_31, given_26, given_27, given_25, given_3, given_17, given_22, given_8, given_6, given_20, given_11]
    have cut_0 : (0 - loss) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - fw) < (1:ℤ) := by
      linarith only [given_22, given_26, given_31, given_27, given_23, given_6, given_3, given_8, given_36, given_9, given_19, given_20, given_17, given_0, given_2, given_11, given_28, given_30]
    have cut_1 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_17, given_25, given_31]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [cut_1, given_1, cut_0, cut_2, given_18, given_32]

private theorem term_exterior_small_cut_15 (o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise15 : ((th - m - 0 - a) = (2 * R)))
    (branch0 : (¬((g1 % 16) ≠ 0)))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ wp))
    (h20 : (wp ≥ (g + zd)))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h7 : (th = (o + (2 * g))))
    (h6 : (h ≥ 0))
    (h5 : (o ≥ 0))
    (h4 : (a ≥ 0))
    (h3 : (g ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise15
    omega
  have shared_fact_1 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_2 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_3 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_4 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_5 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_6 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_7 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_9 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_10 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_11 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_12 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_13 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_14 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_15 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_16 : (0 - h) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_17 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_18 : (0 - a) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_19 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_20 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_21 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_22 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_23 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_24 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_25 : (th - m - a - 2*R) ≤ (0:ℤ) := by
    clear * - premise15
    omega
  have shared_fact_26 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by
    clear * - branch0
    omega
  have shared_fact_27 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have shared_fact_28 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_29 : (wp - g - zd) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_30 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have shared_fact_31 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_32 : (g1 - charge) ≤ (16:ℤ) := by
    clear * - h1
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_1 := shared_fact_0
    have given_4 := shared_fact_1
    have given_5 := shared_fact_2
    have given_6 := shared_fact_3
    have given_9 := shared_fact_4
    have given_11 := shared_fact_5
    have given_12 := shared_fact_6
    have given_13 := shared_fact_7
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_19 := shared_fact_10
    have given_21 := shared_fact_11
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_34 := shared_fact_20
    have given_35 := shared_fact_21
    have given_36 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_41 := shared_fact_22
    have given_44 := shared_fact_23
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_44, given_30, given_23, given_12, given_5, given_24, given_35, given_21, given_9, given_38, given_36, given_1, given_41, given_16, given_31, given_26, given_32, given_11, given_6, given_29, given_34, given_19, given_17]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - pb) < (0:ℤ) := by
      linarith only [given_35, given_36, given_17, given_13, given_9, given_4, given_28, given_23, given_21, given_38, given_44, given_32, given_16, given_34, given_26, given_24, given_11, given_6, given_30]
    have cut_1 : (0 - pb) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_1 := shared_fact_0
    have given_4 := shared_fact_1
    have given_6 := shared_fact_3
    have given_9 := shared_fact_4
    have given_11 := shared_fact_5
    have given_13 := shared_fact_7
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_19 := shared_fact_10
    have given_21 := shared_fact_11
    have given_22 := shared_fact_24
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_34 := shared_fact_20
    have given_35 := shared_fact_21
    have given_36 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_39 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_41 := shared_fact_22
    have given_44 := shared_fact_23
    have cut_0_strict : (e2) < (0:ℤ) := by
      linarith only [given_19, given_23, given_4, given_24, given_28, given_44, given_1, given_26, given_35, given_36, given_11, given_6, given_41, given_39, given_22, given_16, given_9, given_34, given_31, given_13, given_29, given_17, given_32]
    have cut_0 : (e2) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_38, given_21, given_30]
    have cut_1 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_0 := shared_fact_25
    have given_1 := shared_fact_0
    have given_2 := shared_fact_26
    have given_3 := shared_fact_27
    have given_4 := shared_fact_1
    have given_5 := shared_fact_2
    have given_6 := shared_fact_3
    have given_9 := shared_fact_4
    have given_10 := shared_fact_28
    have given_11 := shared_fact_5
    have given_12 := shared_fact_6
    have given_13 := shared_fact_7
    have given_14 := shared_fact_29
    have given_15 := shared_fact_30
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_19 := shared_fact_10
    have given_21 := shared_fact_11
    have given_22 := shared_fact_24
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_27 := shared_fact_31
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_33 := shared_fact_32
    have given_34 := shared_fact_20
    have given_35 := shared_fact_21
    have given_36 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 : (0 - zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_41 := shared_fact_22
    have given_42 : (th - ep - h - 2*(((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - ep
      omega
    have given_44 := shared_fact_23
    have cut_0_strict : (th) < (22:ℤ) := by
      linarith only [given_5, given_11, given_17, given_35, given_12, given_19, given_31, given_26, given_6, given_23, given_33, given_1, given_24, given_29, given_9, given_41, given_36, given_44, given_21, given_38, given_27, given_14, given_16]
    have cut_0 : (th) ≤ (21:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (a) < (5:ℤ) := by
      linarith only [given_17, given_19, given_1, given_24, given_9, given_34, given_28, given_29, given_6, given_35, given_5, given_41, given_16, given_36, given_44, given_38, given_26, given_33, given_12, given_14, given_23, given_11, given_21]
    have cut_1 : (a) ≤ (4:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (x) < (11:ℤ) := by
      linarith only [given_14, given_16, given_19, given_1, given_38, given_23, given_29, given_5, given_31, given_17, given_24, given_41, given_36, given_9, given_44, given_35, given_21, given_28, given_12, given_11, given_26, given_33, given_6]
    have cut_2 : (x) ≤ (10:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (pb) < (2:ℤ) := by
      linarith only [given_9, given_37, given_19, given_12, given_33, given_17, given_27, given_5, given_24, given_15, given_44, given_41, given_11, given_38, given_34, given_26, given_6, given_16, given_21, given_35, given_23, given_29]
    have cut_3 : (pb) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - R) < (12:ℤ) := by
      linarith only [given_17, given_12, given_23, given_16, given_5, given_14, given_6, given_35, given_41, given_9, given_24, given_28, given_11, given_21, given_19, given_29, given_1, given_31, given_44, given_38, given_36, given_26, given_33]
    have cut_4 : (0 - R) ≤ (11:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - cost) < (0:ℤ) := by
      linarith only [given_32, given_21, given_11, given_38, given_34, given_24, given_44, given_37, given_9, given_26, given_15, given_12, given_5, given_28, given_30, given_35, given_23]
    have cut_5 : (0 - cost) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - pb) < (1:ℤ) := by
      linarith only [given_16, given_11, given_1, given_39, given_36, given_23, given_24, given_34, given_12, given_9, given_22, given_5, given_44, given_35, given_6, given_14, given_28, given_26, given_17, given_31, given_33]
    have cut_6 : (0 - pb) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - ep) < (0:ℤ) := by
      linarith only [given_38, given_21, given_5, given_44, given_23, given_32, given_34, given_9, given_15, given_24, given_28, given_35, given_6, given_30, given_12, given_26, given_37, given_11]
    have cut_7 : (0 - ep) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (8*sc + 20*x + 3*charge - 12*cost) < (0:ℤ) := by
      linarith only [given_35]
    have cut_8 : (8*sc + 20*x + 3*charge - 12*cost) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) < (12:ℤ) := by
      linarith only [given_2, given_35, given_33]
    have cut_9 : (g1 + 2*sc + 5*x - 4*(g1 / 16) - 3*cost) ≤ (11:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : ((g1 / 16)) < (2:ℤ) := by
      linarith only [cut_4, given_31, given_5, given_38, cut_0, given_11, cut_2, given_3, given_21, given_23, given_1, given_12]
    have cut_10 : ((g1 / 16)) ≤ (1:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (pb) < (1:ℤ) := by
      linarith only [given_37, given_21, given_41, given_23, given_12, given_19, given_15, given_3, given_6, given_44, given_26, given_34, given_29, given_9, given_27, cut_8, cut_1, given_38, cut_9, given_5, given_24, given_11, given_0]
    have cut_11 : (pb) ≤ (0:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (h) < (2:ℤ) := by
      linarith only [given_12, given_9, given_11, given_19, given_27, given_5, given_33, cut_6, given_23, given_24, given_21, given_6, given_41, given_37, given_26, given_15, given_35, given_38, given_16, given_17, given_34, given_44]
    have cut_12 : (h) ≤ (1:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : ((((th - ep - h - 0) + 1) / 2)) < (1:ℤ) := by
      linarith only [cut_1, given_41, given_29, given_12, cut_8, given_38, given_5, given_24, given_11, given_21, given_27, given_15, cut_9, given_3, given_23, given_37, given_44, given_26, given_34, given_0, given_9, given_6]
    have cut_13 : ((((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - (g1 / 16)) < (0:ℤ) := by
      linarith only [given_2, cut_7, given_13, given_16, given_39, given_24, given_6, given_14, given_17, given_4, cut_5, cut_3, given_36, given_22]
    have cut_14 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (x) < (6:ℤ) := by
      linarith only [given_4, given_36, given_35, given_14, given_24, given_22, given_13, given_2, given_42, given_6, given_34, cut_11, cut_13, given_16, given_39, given_9, cut_10, cut_12, given_28, given_10, given_17]
    have cut_15 : (x) ≤ (5:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (0 - x) < (-5:ℤ) := by
      linarith only [cut_14, given_11, given_16, given_1, given_31, given_21, given_17, given_23, given_38, given_3, cut_11, given_12, given_5, given_27]
    have cut_16 : (0 - x) ≤ (-6:ℤ) := by
      clear * - cut_16_strict
      omega
    linarith only [cut_16, cut_15]
  · have given_0 := shared_fact_25
    have given_1 := shared_fact_0
    have given_2 := shared_fact_26
    have given_3 := shared_fact_27
    have given_4 := shared_fact_1
    have given_5 := shared_fact_2
    have given_6 := shared_fact_3
    have given_9 := shared_fact_4
    have given_10 := shared_fact_28
    have given_11 := shared_fact_5
    have given_12 := shared_fact_6
    have given_13 := shared_fact_7
    have given_14 := shared_fact_29
    have given_15 := shared_fact_30
    have given_16 := shared_fact_8
    have given_17 := shared_fact_9
    have given_18 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_19 := shared_fact_10
    have given_21 := shared_fact_11
    have given_22 := shared_fact_24
    have given_23 := shared_fact_12
    have given_24 := shared_fact_13
    have given_26 := shared_fact_14
    have given_27 := shared_fact_31
    have given_28 := shared_fact_15
    have given_29 := shared_fact_16
    have given_30 := shared_fact_17
    have given_31 := shared_fact_18
    have given_32 := shared_fact_19
    have given_33 := shared_fact_32
    have given_34 := shared_fact_20
    have given_35 := shared_fact_21
    have given_36 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_38 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_39 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_41 := shared_fact_22
    have given_44 := shared_fact_23
    have cut_0_strict : ((g1 / 16)) < (3:ℤ) := by
      linarith only [given_33, given_38, given_16, given_3, given_12, given_14, given_6, given_9, given_44, given_1, given_41, given_36, given_11, given_19, given_31, given_26, given_5, given_24, given_29, given_17, given_21, given_28, given_35, given_23]
    have cut_0 : ((g1 / 16)) ≤ (2:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (pb) < (2:ℤ) := by
      linarith only [given_33, given_41, given_23, given_35, given_44, given_6, given_27, given_21, given_24, given_19, given_9, given_34, given_38, given_26, given_16, given_12, given_37, given_15, given_17, given_11, given_5, given_29]
    have cut_1 : (pb) ≤ (1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - R) < (12:ℤ) := by
      linarith only [given_5, given_23, given_12, given_36, given_16, given_31, given_38, given_24, given_41, given_44, given_19, given_28, given_1, given_35, given_9, given_26, given_14, given_11, given_21, given_29, given_33, given_6, given_17]
    have cut_2 : (0 - R) ≤ (11:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_38, given_21, given_30]
    have cut_3 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - pb) < (1:ℤ) := by
      linarith only [given_35, given_26, given_44, given_16, given_23, given_39, given_28, given_6, given_22, given_36, given_11, given_14, given_17, given_31, given_5, given_34, given_33, given_1, given_24, given_12, given_9]
    have cut_4 : (0 - pb) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (m) < (43:ℤ) := by
      linarith only [given_9, given_4, cut_0, given_24, given_13, given_16, given_17, given_35, given_33, given_29, given_6, given_19, given_2, given_22, given_44, given_11, given_39, given_27, given_41, given_26, cut_2]
    have cut_5 : (m) ≤ (42:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (a) < (4:ℤ) := by
      linarith only [given_11, given_6, given_17, given_34, given_9, given_22, given_36, given_44, cut_1, given_33, given_5, given_23, given_14, given_1, given_12, given_16, given_35, given_26, given_39, given_24, given_28]
    have cut_6 : (a) ≤ (3:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (x) < (11:ℤ) := by
      linarith only [cut_2, given_9, given_23, given_26, given_14, given_35, given_10, given_24, given_31, given_44, given_1, given_12, given_22, given_33, given_5, given_36, given_28, given_6, given_39]
    have cut_7 : (x) ≤ (10:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - (g1 / 16)) < (0:ℤ) := by
      linarith only [given_6, given_17, given_24, given_39, given_32, given_11, given_34, given_22, given_2, cut_3, given_13, given_26, given_44, given_35, given_16, given_28, given_9, given_23, given_4, cut_1]
    have cut_8 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (R + P + pb - g) < (2:ℤ) := by
      linarith only [given_14, given_35, given_17, given_23, given_44, given_34, given_12, given_26, given_9, cut_1, given_28, given_1, given_33, given_6, given_31, given_22, given_5, given_11, given_39, given_24, given_36]
    have cut_9 : (R + P + pb - g) ≤ (1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : ((g1 / 16)) < (2:ℤ) := by
      linarith only [given_21, cut_5, given_12, given_5, given_3, given_38, cut_7, given_1, given_11, given_31, given_23]
    have cut_10 : ((g1 / 16)) ≤ (1:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (0 - x) < (-4:ℤ) := by
      linarith only [given_3, given_12, cut_8, given_11, given_17, given_5, given_1, given_21, given_23, given_16, cut_1, given_27, given_38, given_31]
    have cut_11 : (0 - x) ≤ (-5:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (0 - ep) < (-10:ℤ) := by
      linarith only [given_38, given_44, cut_8, given_21, given_26, given_1, given_23, cut_9, cut_4, given_12, given_5, given_3, given_28, given_18, given_31]
    have cut_12 : (0 - ep) ≤ (-11:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (x) < (6:ℤ) := by
      linarith only [given_34, given_13, cut_10, cut_6, given_22, given_2, cut_12, given_44, given_9, given_6, given_36, given_28, given_4, given_24, given_35, given_26, given_10, given_39, given_0, given_14]
    have cut_13 : (x) ≤ (5:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [given_16, given_35, given_14, given_13, given_4, given_11, given_9, cut_12, given_34, given_39, given_17, given_19, given_36, cut_10, cut_11, given_2, given_22, given_24, given_6]
    have cut_14 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_14_strict
      omega
    linarith only [given_27, given_38, given_29, given_37, cut_12, cut_13, given_21, given_15, given_41, given_11, cut_14]

private theorem term_exterior_small_cut_16 (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd fw x sc cost charge : ℤ)
    (branch17 : (0 ≤ (th - ep - h - 0)))
    (premise15 : ((th - m - 0 - a) = (2 * R)))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ (g1 + yd)))
    (h19 : (yd ≥ 0))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h7 : (th = (o + (2 * g))))
    (h6 : (h ≥ 0))
    (h5 : (o ≥ 0))
    (h4 : (a ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (ep + h - th) ≤ (0:ℤ) := by
    clear * - branch17
    omega
  have shared_fact_1 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise15
    omega
  have shared_fact_2 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_3 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_4 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_5 : (R + k - sc - g1) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_6 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_7 : (fw + g1 - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_10 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_11 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_12 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_13 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_14 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_15 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_16 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_17 : (0 - h) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_18 : (0 - a) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_19 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_20 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_21 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_22 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_24 : (sc + g1 - R - k) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_27 : (g1 + yd - g - zd) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_28 : (0 - yd) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_29 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_3 := shared_fact_2
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_12 := shared_fact_8
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_34 : (0 - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (th) < (1:ℤ) := by
      linarith only [given_2, given_32, given_31, given_35, given_22, given_8, given_5, given_10, given_16, given_20, given_15, given_37, given_3, given_26, given_18, given_25, given_23, given_33, given_28, given_40, given_12, given_30]
    have cut_0 : (th) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - th) < (0:ℤ) := by
      linarith only [given_35, given_20, given_32, given_34, given_23, given_10, given_2, given_28, given_31, given_5, given_25, given_4, given_11, given_8, given_22, given_30, given_40, given_0]
    have cut_1 : (0 - th) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_3 := shared_fact_2
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_6 : (loss - cost - k) ≤ (0:ℤ) := by
      clear * - h25
      omega
    have given_7 := shared_fact_24
    have given_8 := shared_fact_5
    have given_9 : (x - e2 - wp) ≤ (0:ℤ) := by
      clear * - h23
      omega
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_12 := shared_fact_8
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_21 : (2*e2 + zz - o) ≤ (0:ℤ) := by
      clear * - h14
      omega
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_34 : (0 - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (ep) < (1:ℤ) := by
      linarith only [given_20, given_25, given_12, given_37, given_35, given_40, given_3, given_33, given_31, given_16, given_18, given_8, given_23, given_10, given_32, given_15, given_22, given_26, given_0, given_28, given_5]
    have cut_0 : (ep) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - cost) < (1:ℤ) := by
      linarith only [given_11, given_35, given_32, given_25, given_18, given_37, given_8, given_16, given_34, given_31, given_28, given_20, given_40, given_23, given_15, given_10, given_30, given_26, given_4, given_6, given_22, given_2]
    have cut_1 : (0 - cost) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_20, given_31, given_25, given_32, given_40, given_18, given_5, given_22, given_35, given_10, given_33, given_26, given_8, given_37, given_23, given_15, given_28, given_11, given_4, given_0, given_16]
    have cut_2 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - x) < (1:ℤ) := by
      linarith only [given_15, given_4, given_18, given_32, given_31, given_37, given_28, given_11, given_34, given_2, given_10, given_25, given_23, given_40, given_22, given_35, given_8, given_30, given_5, given_26, given_20, given_16]
    have cut_3 : (0 - x) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (k - 2*ep) < (1:ℤ) := by
      linarith only [given_33, given_20, given_22, given_37, given_10, given_0, given_26, given_16, given_32, given_35, given_5, given_2, given_40, given_15, given_25, given_28, given_30, given_18, given_11, given_4, given_31, given_8]
    have cut_4 : (k - 2*ep) ≤ (0:ℤ) := by
      clear * - cut_4_strict
      omega
    linarith only [given_9, given_12, cut_0, cut_3, given_36, given_21, cut_4, cut_1, given_7, cut_2, given_5, given_3]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_13 := shared_fact_27
    have given_14 := shared_fact_28
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_29 := shared_fact_29
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_16, given_37, given_25, given_33, given_10, given_35, given_29, given_23, given_40, given_4, given_20, given_5, given_32, given_18, given_28, given_15, given_26, given_2, given_11, given_31, given_30, given_8, given_13, given_22, given_14]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - pb) < (0:ℤ) := by
      linarith only [given_4, given_15, given_5, given_0, given_30, given_29, given_22, given_11, given_33, given_16, given_25, given_35, given_31, given_40, given_20, given_10, given_13, given_32, given_2, given_26, given_8, given_23, given_28, given_14]
    have cut_1 : (0 - pb) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_0, cut_1]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_1
    have given_3 := shared_fact_2
    have given_4 := shared_fact_3
    have given_5 := shared_fact_4
    have given_7 := shared_fact_24
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_11 := shared_fact_7
    have given_12 := shared_fact_8
    have given_13 := shared_fact_27
    have given_14 := shared_fact_28
    have given_15 := shared_fact_9
    have given_16 := shared_fact_10
    have given_18 := shared_fact_11
    have given_20 := shared_fact_12
    have given_22 := shared_fact_13
    have given_23 := shared_fact_14
    have given_25 := shared_fact_15
    have given_26 := shared_fact_16
    have given_28 := shared_fact_17
    have given_29 := shared_fact_29
    have given_30 := shared_fact_18
    have given_31 := shared_fact_19
    have given_32 := shared_fact_20
    have given_33 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_37 := shared_fact_21
    have given_40 := shared_fact_22
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_8, given_16, given_10, given_20, given_40, given_14, given_37, given_23, given_18, given_2, given_26, given_32, given_15, given_35, given_31, given_11, given_28, given_13, given_5, given_29, given_25, given_30, given_4, given_22, given_33]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - sc) < (1:ℤ) := by
      linarith only [given_8, given_35, given_23, given_37, given_33, given_28, given_11, given_5, given_13, given_18, given_0, given_32, given_31, given_4, given_16, given_25, given_29, given_10, given_15, given_20, given_14, given_22, given_40]
    have cut_1 : (0 - sc) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_29, given_35, given_20]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (k - 2*ep) < (1:ℤ) := by
      linarith only [given_4, given_18, given_32, given_35, given_13, given_28, given_26, given_11, given_16, given_29, given_2, given_8, given_10, given_30, given_33, given_31, given_22, given_40, given_15, given_25, given_14, given_0, given_5, given_37, given_20]
    have cut_3 : (k - 2*ep) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    linarith only [given_5, given_32, given_14, given_12, given_33, given_26, given_2, cut_2, given_3, given_13, cut_3, given_10, given_22, given_7, cut_0, given_16, given_0, cut_1, given_28, given_15, given_30, given_31]

private theorem term_exterior_small_cut_18 (o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (premise15 : ((th - m - 0 - a) = (2 * R)))
    (branch0 : (¬((g1 % 16) ≠ 0)))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : ((g + zd) ≥ wp))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = ((0 + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h7 : (th = (o + (2 * g))))
    (h5 : (o ≥ 0))
    (h4 : (a ≥ 0))
    (h3 : (g ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_1 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_2 : (R + k - g1 - sc) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_3 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_4 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_5 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_6 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_7 : (pb - ((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_8 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_9 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_10 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_11 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_12 : (o + 2*g - th) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_13 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_14 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_15 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_16 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_17 : (2*((0 + 1) / 2)) ≤ (1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_18 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_19 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_20 : (th - m - a - 2*R) ≤ (0:ℤ) := by
    clear * - premise15
    omega
  have shared_fact_21 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise15
    omega
  have shared_fact_22 : (g1 - 16*(g1 / 16)) ≤ (0:ℤ) := by
    clear * - branch0
    omega
  have shared_fact_23 : (16*(g1 / 16) - g1) ≤ (0:ℤ) := by
    clear * - g1
    omega
  have shared_fact_24 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_25 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_26 : (wp - g - zd) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_27 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_28 : (((0 + 1) / 2) - pb) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_29 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_30 : (0 - a) ≤ (0:ℤ) := by
    clear * - h4
    omega
  have shared_fact_31 : (g1 - charge) ≤ (16:ℤ) := by
    clear * - h1
    omega
  have shared_fact_32 : (0 - 2*((0 + 1) / 2)) ≤ (0:ℤ) := by
    clear * - failed_goal
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_4 := shared_fact_0
    have given_6 := shared_fact_1
    have given_9 := shared_fact_2
    have given_11 := shared_fact_3
    have given_13 := shared_fact_4
    have given_15 := shared_fact_5
    have given_16 := shared_fact_6
    have given_18 := shared_fact_7
    have given_20 := shared_fact_8
    have given_22 := shared_fact_9
    have given_23 := shared_fact_10
    have given_25 := shared_fact_11
    have given_27 := shared_fact_12
    have given_28 := shared_fact_13
    have given_30 := shared_fact_14
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_42 := shared_fact_18
    have cut_0_strict : (0 - ((0 + 1) / 2)) < (0:ℤ) := by
      linarith only [given_33, given_4, given_36, given_18, given_15, given_32, given_16, given_30, given_25, given_13, given_42, given_27, given_28, given_6, given_34, given_9, given_22, given_20, given_23, given_11]
    have cut_0 : (0 - ((0 + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    linarith only [cut_0, given_39]
  · have given_4 := shared_fact_0
    have given_6 := shared_fact_1
    have given_9 := shared_fact_2
    have given_11 := shared_fact_3
    have given_13 := shared_fact_4
    have given_15 := shared_fact_5
    have given_16 := shared_fact_6
    have given_18 := shared_fact_7
    have given_20 := shared_fact_8
    have given_21 := shared_fact_19
    have given_22 := shared_fact_9
    have given_23 := shared_fact_10
    have given_25 := shared_fact_11
    have given_27 := shared_fact_12
    have given_28 := shared_fact_13
    have given_30 := shared_fact_14
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_42 := shared_fact_18
    have cut_0_strict : (e2) < (0:ℤ) := by
      linarith only [given_23, given_32, given_27, given_22, given_6, given_39, given_34, given_37, given_33, given_15, given_9, given_30, given_21, given_13, given_18, given_11, given_42, given_4, given_16, given_25]
    have cut_0 : (e2) ≤ (-1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_28, given_36, given_20]
    have cut_1 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_0, cut_1]
  · have given_0 := shared_fact_20
    have given_1 := shared_fact_21
    have given_2 := shared_fact_22
    have given_3 := shared_fact_23
    have given_4 := shared_fact_0
    have given_5 := shared_fact_24
    have given_6 := shared_fact_1
    have given_9 := shared_fact_2
    have given_11 := shared_fact_3
    have given_12 := shared_fact_25
    have given_13 := shared_fact_4
    have given_14 := shared_fact_26
    have given_15 := shared_fact_5
    have given_16 := shared_fact_6
    have given_17 := shared_fact_27
    have given_18 := shared_fact_7
    have given_19 := shared_fact_28
    have given_20 := shared_fact_8
    have given_21 := shared_fact_19
    have given_22 := shared_fact_9
    have given_23 := shared_fact_10
    have given_25 := shared_fact_11
    have given_26 := shared_fact_29
    have given_27 := shared_fact_12
    have given_28 := shared_fact_13
    have given_29 := shared_fact_30
    have given_30 := shared_fact_14
    have given_31 := shared_fact_31
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_35 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_40 := shared_fact_32
    have given_42 := shared_fact_18
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_39, given_18]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_39]
    have cut_1 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - k) < (1:ℤ) := by
      linarith only [given_36, given_32, given_5, given_22, given_28, given_6, given_11, given_39, given_1, given_27, given_18, given_33, given_25, given_12, given_15, given_23, given_16, given_42, given_20, given_9, given_30, given_29]
    have cut_2 : (0 - k) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (a) < (2:ℤ) := by
      linarith only [given_22, given_21, given_1, given_5, given_14, given_32, given_33, given_23, given_16, given_9, given_31, given_11, given_34, given_37, given_18, given_12, given_6, given_15, cut_1, given_27, given_42, given_25]
    have cut_3 : (a) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : ((g1 / 16)) < (2:ℤ) := by
      linarith only [given_9, given_18, given_6, given_31, given_33, given_14, cut_1, given_15, given_27, given_42, given_21, given_3, given_22, given_5, given_23, given_12, given_1, given_34, given_29, given_16, given_37, given_11, given_25]
    have cut_4 : ((g1 / 16)) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - (g1 / 16)) < (0:ℤ) := by
      linarith only [given_28, given_21, given_6, given_4, given_34, given_11, given_2, given_30, given_33, cut_2, given_9, given_37, given_14, cut_0, given_13, given_15, given_32, given_16]
    have cut_5 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (2*m - th - loss) < (2:ℤ) := by
      linarith only [given_32, given_12, given_33, given_16, given_15, given_27, given_14, given_31, given_42, given_9, given_29, given_11, given_25, cut_0, given_34, given_5, given_23, given_1, given_6, given_37, given_21]
    have cut_6 : (2*m - th - loss) ≤ (1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (R + P + pb - g) < (1:ℤ) := by
      linarith only [given_9, given_27, cut_0, given_1, given_6, given_42, given_29, given_31, given_5, given_23, given_16, given_22, given_11, given_14, given_21, given_12, given_32, given_25, given_33, given_37, given_34]
    have cut_7 : (R + P + pb - g) ≤ (0:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (g + zd - wp) < (1:ℤ) := by
      linarith only [given_33, given_32, given_5, given_29, given_1, given_6, given_23, given_9, given_27, given_11, given_31, given_22, given_21, given_16, given_12, given_25, cut_0, given_37, given_15, given_34, given_42]
    have cut_8 : (g + zd - wp) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (R) < (-5:ℤ) := by
      linarith only [cut_8, cut_5, given_36, given_29, given_5, given_35, given_22, given_40, given_12, given_3, cut_7, given_17, given_20, given_26, given_19, given_1]
    have cut_9 : (R) ≤ (-6:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - R) < (6:ℤ) := by
      linarith only [given_37, given_16, cut_4, given_15, given_21, cut_3, given_34, given_27, given_13, cut_0, cut_6, given_0, given_4, given_2, given_14]
    have cut_10 : (0 - R) ≤ (5:ℤ) := by
      clear * - cut_10_strict
      omega
    linarith only [cut_10, cut_9]
  · have given_0 := shared_fact_20
    have given_1 := shared_fact_21
    have given_2 := shared_fact_22
    have given_3 := shared_fact_23
    have given_4 := shared_fact_0
    have given_5 := shared_fact_24
    have given_6 := shared_fact_1
    have given_8 : (g1 + sc - R - k) ≤ (0:ℤ) := by
      clear * - h24
      omega
    have given_9 := shared_fact_2
    have given_11 := shared_fact_3
    have given_12 := shared_fact_25
    have given_13 := shared_fact_4
    have given_14 := shared_fact_26
    have given_15 := shared_fact_5
    have given_16 := shared_fact_6
    have given_17 := shared_fact_27
    have given_18 := shared_fact_7
    have given_19 := shared_fact_28
    have given_20 := shared_fact_8
    have given_21 := shared_fact_19
    have given_22 := shared_fact_9
    have given_23 := shared_fact_10
    have given_25 := shared_fact_11
    have given_26 := shared_fact_29
    have given_27 := shared_fact_12
    have given_28 := shared_fact_13
    have given_29 := shared_fact_30
    have given_30 := shared_fact_14
    have given_31 := shared_fact_31
    have given_32 := shared_fact_15
    have given_33 := shared_fact_16
    have given_34 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_37 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_39 := shared_fact_17
    have given_40 := shared_fact_32
    have given_42 := shared_fact_18
    have cut_0_strict : (pb) < (1:ℤ) := by
      linarith only [given_39, given_18]
    have cut_0 : (pb) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (((0 + 1) / 2)) < (1:ℤ) := by
      linarith only [given_39]
    have cut_1 : (((0 + 1) / 2)) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_36, given_28, given_20]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (0 - ep) < (1:ℤ) := by
      linarith only [given_23, given_9, given_36, given_39, given_1, given_27, given_28, given_33, given_12, given_29, given_25, given_30, given_5, given_42, given_6, given_22, given_15, given_32, given_20, given_11, given_18, given_16]
    have cut_3 : (0 - ep) ≤ (0:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (a) < (2:ℤ) := by
      linarith only [given_33, given_23, cut_0, given_37, given_22, given_42, given_1, given_9, given_21, given_16, given_31, given_25, given_15, given_6, given_11, given_34, given_32, given_12, given_5, given_27, given_14]
    have cut_4 : (a) ≤ (1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : ((g1 / 16)) < (2:ℤ) := by
      linarith only [given_11, given_16, given_21, given_15, cut_1, given_27, given_22, given_14, given_9, given_6, given_25, given_3, given_42, given_18, given_5, given_1, given_37, given_33, given_23, given_31, given_29, given_12, given_34]
    have cut_5 : ((g1 / 16)) ≤ (1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (sc) < (1:ℤ) := by
      linarith only [given_33, given_34, given_14, given_11, given_8, given_31, given_16, cut_0, given_37, given_29, given_21, given_32, given_4, given_13, given_26, given_1, given_15, given_6, given_22]
    have cut_6 : (sc) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - (g1 / 16)) < (0:ℤ) := by
      linarith only [given_37, cut_3, given_23, given_14, given_34, given_21, given_13, given_15, given_4, given_32, given_30, given_2, cut_2, given_6, given_9, given_16, cut_0, given_11, given_33]
    have cut_7 : (0 - (g1 / 16)) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (R + P + pb - g) < (1:ℤ) := by
      linarith only [given_32, given_37, given_27, given_31, given_34, given_25, given_14, given_11, given_22, given_9, given_1, cut_0, given_42, given_6, given_5, given_33, given_29, given_16, given_21, given_12, given_23]
    have cut_8 : (R + P + pb - g) ≤ (0:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (2*m - th - loss) < (2:ℤ) := by
      linarith only [given_34, given_1, given_16, cut_0, given_42, given_32, given_15, given_14, given_11, given_23, given_25, given_33, given_21, given_6, given_27, given_31, given_37, given_29, given_9, given_5, given_12]
    have cut_9 : (2*m - th - loss) ≤ (1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (ep) < (11:ℤ) := by
      linarith only [given_13, cut_1, given_2, given_15, given_21, cut_6, given_18, given_23, given_4, given_16, cut_9, given_37, given_27, given_9, given_0, given_34, given_14, cut_4, cut_5]
    have cut_10 : (ep) ≤ (10:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (0 - ep) < (-10:ℤ) := by
      linarith only [given_3, given_22, given_27, cut_8, given_1, given_17, given_12, given_29, given_40, given_25, cut_7, given_36, given_5, given_42, given_19, given_20]
    have cut_11 : (0 - ep) ≤ (-11:ℤ) := by
      clear * - cut_11_strict
      omega
    linarith only [cut_11, cut_10]

private theorem term_exterior_small_cut_22 (o g h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge : ℤ)
    (branch15 : (¬(ep > (th - m))))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h25 : (cost = (loss - k)))
    (h24 : (sc = ((k + R) - g1)))
    (h23 : (x = (e2 + wp)))
    (h22 : (fw = (wp + (R - g1))))
    (h20 : (wp ≥ (g + zd)))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h17 : (P = (e2 + (2 * wp))))
    (h15 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h14 : (o = ((2 * e2) + zz)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h11 : (loss ≤ (((2 * m) - th) + 0)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h9 : (ep = ((m + 1) / 2)))
    (h8 : (m ≥ 0))
    (h6 : (h ≥ 0))
    (h5 : (o ≥ 0))
    (h3 : (g ≥ 0))
    (h0 : (charge ≥ 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (ep + m - th) ≤ (0:ℤ) := by
    clear * - branch15
    omega
  have shared_fact_1 : (loss + o + 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_2 : (0 - loss - o - 2*fw) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_3 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_5 : (k + R - sc - g1) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_6 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_7 : (fw + g1 - R - wp) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_8 : (R + wp - fw - g1) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_9 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_10 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_11 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_12 : (o - 2*e2 - zz) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_13 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_14 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_15 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h9
    omega
  have shared_fact_16 : (0 - m) ≤ (0:ℤ) := by
    clear * - h8
    omega
  have shared_fact_17 : (0 - h) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_18 : (0 - o) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_19 : (0 - g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_20 : (0 - charge) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_21 : (16*sc + 40*x + 6*charge - 24*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_22 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have shared_fact_23 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_24 : (2*e2 + zz - o) ≤ (0:ℤ) := by
    clear * - h14
    omega
  have shared_fact_25 : (g + zd - wp) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have integer_choices : ((g1 = 0) ∧ (zz = 0)) ∨ ((g1 = 0) ∧ (zz = 1)) ∨ ((zd = 0) ∧ (zz = 0)) ∨ ((zd = 0) ∧ (zz = 1)) := by
    have original_choices_0 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h13
      first | exact h13 | omega
    have original_choices_1 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h12
      first | exact h12 | omega
    rcases original_choices_0 with choice_0 | choice_0 <;> rcases original_choices_1 with choice_1 | choice_1
    · exact Or.inl ⟨choice_0, choice_1⟩
    · exact Or.inr (Or.inl ⟨choice_0, choice_1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨choice_0, choice_1⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨choice_0, choice_1⟩)))
  rcases integer_choices with chosen | chosen | chosen | chosen
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_5 : (sc + g1 - k - R) ≤ (0:ℤ) := by
      clear * - h24
      omega
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_9 := shared_fact_7
    have given_10 := shared_fact_8
    have given_12 := shared_fact_9
    have given_13 := shared_fact_10
    have given_15 := shared_fact_11
    have given_17 := shared_fact_12
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_24 := shared_fact_17
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_29 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_30 : (0 - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_33 := shared_fact_22
    have given_36 := shared_fact_23
    have cut_0_strict : (m) < (1:ℤ) := by
      linarith only [given_15, given_12, given_3, given_22, given_1, given_17, given_19, given_26, given_27, given_10, given_25, given_31, given_33, given_29, given_28, given_20, given_6, given_13, given_24, given_0, given_8, given_36]
    have cut_0 : (m) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (o) < (1:ℤ) := by
      linarith only [given_12, given_23, given_24, given_15, given_19, given_1, given_3, given_17, given_20, given_33, given_26, given_28, given_27, given_31, given_29, given_6, given_8, given_10, given_36, given_0, given_13, given_22]
    have cut_1 : (o) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (fw) < (1:ℤ) := by
      linarith only [given_1, given_15, given_19, given_28, given_27, given_31, given_22, given_26, given_13, given_24, given_36, given_25, given_33, given_8, given_23, given_29, given_10, given_12, given_6, given_20, given_3, given_17]
    have cut_2 : (fw) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (R) < (3:ℤ) := by
      linarith only [given_8, given_27, given_15, given_36, given_19, given_6, given_22, given_28, given_25, given_26, given_20, given_12, given_33, given_29, given_17, given_24, given_13, given_10, given_23, given_31, given_3, given_1]
    have cut_3 : (R) ≤ (2:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (0 - sc) < (0:ℤ) := by
      linarith only [given_8, given_6, given_3, given_19, given_17, given_36, given_22, given_27, given_28, given_9, given_0, given_23, given_31, given_20, given_2]
    have cut_4 : (0 - sc) ≤ (-1:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [given_6, given_22, given_17, given_15, given_25, given_0, given_29, given_10, given_27, given_36, given_8, given_28, given_1, given_13, given_20, given_31, given_19, given_26, given_3, given_12, given_23]
    have cut_5 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (k - 2*ep) < (1:ℤ) := by
      linarith only [given_6, given_3, given_19, given_17, given_24, given_13, given_33, given_27, given_31, given_22, given_12, given_0, given_15, given_28, given_26, given_10, given_23, given_36, given_1, given_29, given_8, given_25]
    have cut_6 : (k - 2*ep) ≤ (0:ℤ) := by
      clear * - cut_6_strict
      omega
    linarith only [cut_6, given_5, given_19, cut_3, given_24, cut_5, cut_1, cut_2, cut_4, given_2, given_33, cut_0, given_30]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_10 := shared_fact_8
    have given_12 := shared_fact_9
    have given_13 := shared_fact_10
    have given_15 := shared_fact_11
    have given_17 := shared_fact_12
    have given_18 := shared_fact_24
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_24 := shared_fact_17
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_29 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_32 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_33 := shared_fact_22
    have given_36 := shared_fact_23
    have cut_0_strict : (pb) < (2:ℤ) := by
      linarith only [given_25, given_27, given_24, given_22, given_19, given_15, given_33, given_20, given_12, given_13, given_28, given_6, given_1, given_23, given_31, given_17, given_29, given_36, given_10, given_3, given_8, given_26]
    have cut_0 : (pb) ≤ (1:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - fw) < (1:ℤ) := by
      linarith only [given_19, given_17, given_23, given_12, given_8, given_33, given_3, given_0, given_27, given_6, given_28, given_22, given_15, given_29, given_31, given_36, given_20, given_24, given_2, given_10, given_13, given_26]
    have cut_1 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_25, given_31, given_17]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [given_32, given_3, given_6, given_8, given_18, given_36, given_12, given_27, given_22, given_26, cut_2, given_29, given_10, given_28, given_23, given_20, given_1, given_13, cut_1, cut_0]
  · have given_0 := shared_fact_0
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_9 := shared_fact_7
    have given_11 := shared_fact_25
    have given_17 := shared_fact_12
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_30 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_36 := shared_fact_23
    linarith only [given_36, given_8, given_25, given_3, given_11, given_9, given_6, given_20, given_28, given_30, given_26, given_2, given_22, given_31, given_27, given_23, given_19, given_17, given_0]
  · have given_0 := shared_fact_0
    have given_1 := shared_fact_1
    have given_2 := shared_fact_2
    have given_3 := shared_fact_3
    have given_6 := shared_fact_5
    have given_8 := shared_fact_6
    have given_9 := shared_fact_7
    have given_11 := shared_fact_25
    have given_17 := shared_fact_12
    have given_18 := shared_fact_24
    have given_19 := shared_fact_13
    have given_20 := shared_fact_14
    have given_22 := shared_fact_15
    have given_23 := shared_fact_16
    have given_25 := shared_fact_18
    have given_26 := shared_fact_19
    have given_27 := shared_fact_20
    have given_28 := shared_fact_21
    have given_30 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_31 : (zz) ≤ (1:ℤ) := by
      clear * - chosen
      omega
    have given_32 : (0 - zz) ≤ (-1:ℤ) := by
      clear * - chosen
      omega
    have given_36 := shared_fact_23
    have cut_0_strict : (0 - loss) < (1:ℤ) := by
      linarith only [given_36, given_22, given_31, given_30, given_23, given_8, given_26, given_17, given_27, given_25, given_3, given_9, given_2, given_11, given_6, given_20, given_28]
    have cut_0 : (0 - loss) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - fw) < (1:ℤ) := by
      linarith only [given_36, given_31, given_20, given_30, given_22, given_26, given_23, given_3, given_17, given_19, given_6, given_8, given_0, given_2, given_11, given_9, given_27, given_28]
    have cut_1 : (0 - fw) ≤ (0:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (0 - e2) < (1:ℤ) := by
      linarith only [given_31, given_25, given_17]
    have cut_2 : (0 - e2) ≤ (0:ℤ) := by
      clear * - cut_2_strict
      omega
    linarith only [cut_2, given_1, given_18, cut_1, cut_0, given_32]

theorem term_exterior_small (o g a h m k P loss R th ep pb g1 zz e2 wp zd yd fw x sc cost charge : ℤ)
    (h0 : (charge ≥ 0))
    (h1 : (charge ≥ (g1 - 16)))
    (h2 : (((g1 % 16) ≠ 0) → (charge ≥ (g1 - 8))))
    (h3 : (g ≥ 0))
    (h4 : (a ≥ 0))
    (h5 : (o ≥ 0))
    (h6 : (h ≥ 0))
    (h7 : (th = (o + (2 * g))))
    (h8 : (m ≥ 0))
    (h9 : (ep = ((m + 1) / 2)))
    (h10 : (k ≥ ((2 * ep) - 0)))
    (h11 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h12 : ((zz = 0) ∨ (zz = 1)))
    (h13 : ((g1 = 0) ∨ (zd = 0)))
    (h14 : (o = ((2 * e2) + zz)))
    (h15 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h16 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h17 : (P = (e2 + (2 * wp))))
    (h18 : (P ≥ (g - 0 - R - pb)))
    (h19 : (yd ≥ 0))
    (h20 : (wp ≥ (min (g + zd) (g1 + yd))))
    (h21 : ((g + zd) ≥ (min wp (g1 + yd))))
    (h22 : (fw = (wp + (R - g1))))
    (h23 : (x = (e2 + wp)))
    (h24 : (sc = ((k + R) - g1)))
    (h25 : (cost = (loss - k)))
    (h26 : (loss = (-(o + (2 * fw)))))
    (h27 : ((g1 % 8) = 0))
    : ((24 * cost) ≤ ((40 * x) + (6 * charge) + (16 * sc) + 0)) := by
  by_cases branch0 : ((g1 % 16) ≠ 0)
  · have premise0 := h2 branch0
    clear h2
    by_cases branch1 : (ep > (th - m))
    · have premise1 := h16 branch1
      clear h16
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h11
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h15
          by_cases branch4 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch4] at h20
            by_cases branch5 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch5] at h21
              clear * - premise1 premise0 h27 h26 h25 h24 h23 h22 h21 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h0
              exact term_exterior_small_cut_0 o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise1 premise0 h27 h26 h25 h24 h23 h22 h21 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h0
            · rw [min_eq_right (le_of_not_ge branch5)] at h21
              clear * - branch3 premise1 h26 h25 h24 h23 h22 h21 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h0
              exact term_exterior_small_cut_1 o g a h m k P loss R th ep pb g1 zz e2 wp zd yd fw x sc cost charge branch3 premise1 h26 h25 h24 h23 h22 h21 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h0
          · rw [min_eq_right (le_of_not_ge branch4)] at h20
            clear * - branch4 branch3 branch1 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h15
          by_cases branch6 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch6] at h20
            by_cases branch7 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch7] at h21
              clear * - premise1 premise0 h27 h26 h25 h24 h23 h22 h21 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h4 h3 h0
              exact term_exterior_small_cut_3 o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise1 premise0 h27 h26 h25 h24 h23 h22 h21 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h4 h3 h0
            · rw [min_eq_right (le_of_not_ge branch7)] at h21
              clear * - h26 h25 h24 h23 h22 h21 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
              omega
          · rw [min_eq_right (le_of_not_ge branch6)] at h20
            clear * - branch6 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h11
        clear * - branch2 branch1 h9 h7 h5 h3
        omega
    · clear h16
      by_cases branch8 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch8] at h11
        by_cases branch9 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch9] at h15
          by_cases branch10 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch10] at h20
            clear * - branch1 h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h6 h5 h3 h0
            exact term_exterior_small_cut_7 o g h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge branch1 h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h6 h5 h3 h0
          · rw [min_eq_right (le_of_not_ge branch10)] at h20
            clear * - branch1 h26 h25 h24 h23 h22 h20 h19 h18 h17 h15 h14 h12 h11 h10 h9 h7 h6 h5 h3 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch9)] at h15
          by_cases branch11 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch11] at h20
            clear * - branch1 h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch11)] at h20
            clear * - branch11 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch8)] at h11
        by_cases branch12 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch12] at h15
          by_cases branch13 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch13] at h20
            clear * - h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch13)] at h20
            clear * - h26 h25 h24 h23 h22 h20 h19 h18 h17 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch12)] at h15
          by_cases branch14 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch14] at h20
            clear * - branch8 h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch14)] at h20
            clear * - branch14 branch8 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h5 h0
            omega
  · clear h2
    by_cases branch15 : (ep > (th - m))
    · have premise15 := h16 branch15
      clear h16
      by_cases branch16 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch16] at h11
        by_cases branch17 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch17] at h15
          by_cases branch18 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch18] at h20
            by_cases branch19 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch19] at h21
              clear * - premise15 branch0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h1 h0
              exact term_exterior_small_cut_15 o g a h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise15 branch0 h26 h25 h24 h23 h22 h21 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h3 h1 h0
            · rw [min_eq_right (le_of_not_ge branch19)] at h21
              clear * - branch17 premise15 h26 h25 h24 h23 h22 h21 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h0
              exact term_exterior_small_cut_16 o g a h m k P loss R th ep pb g1 zz e2 wp zd yd fw x sc cost charge branch17 premise15 h26 h25 h24 h23 h22 h21 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h4 h0
          · rw [min_eq_right (le_of_not_ge branch18)] at h20
            clear * - branch18 branch15 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h6 h5 h3 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch17)] at h15
          by_cases branch20 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch20] at h20
            by_cases branch21 : (wp ≤ (g1 + yd))
            · rw [min_eq_left branch21] at h21
              clear * - premise15 branch0 h26 h25 h24 h23 h22 h21 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h4 h3 h1 h0
              exact term_exterior_small_cut_18 o g a m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge premise15 branch0 h26 h25 h24 h23 h22 h21 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h4 h3 h1 h0
            · rw [min_eq_right (le_of_not_ge branch21)] at h21
              clear * - h26 h25 h24 h23 h22 h21 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
              omega
          · rw [min_eq_right (le_of_not_ge branch20)] at h20
            clear * - branch20 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch16)] at h11
        clear * - branch16 branch15 h9 h7 h5 h3
        omega
    · clear h16
      by_cases branch22 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch22] at h11
        by_cases branch23 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch23] at h15
          by_cases branch24 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch24] at h20
            clear * - branch15 h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h6 h5 h3 h0
            exact term_exterior_small_cut_22 o g h m k P loss R th ep pb g1 zz e2 wp zd fw x sc cost charge branch15 h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h6 h5 h3 h0
          · rw [min_eq_right (le_of_not_ge branch24)] at h20
            clear * - branch15 h26 h25 h24 h23 h22 h20 h19 h18 h17 h15 h14 h12 h11 h10 h9 h7 h6 h5 h3 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch23)] at h15
          by_cases branch25 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch25] at h20
            clear * - branch15 h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch25)] at h20
            clear * - branch25 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h7 h5 h3 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch22)] at h11
        by_cases branch26 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch26] at h15
          by_cases branch27 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch27] at h20
            clear * - h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch27)] at h20
            clear * - h26 h25 h24 h23 h22 h20 h19 h18 h17 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h0
            omega
        · rw [max_eq_left (le_of_not_ge branch26)] at h15
          by_cases branch28 : ((g + zd) ≤ (g1 + yd))
          · rw [min_eq_left branch28] at h20
            clear * - h26 h25 h24 h23 h22 h20 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h5 h3 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch28)] at h20
            clear * - branch28 branch22 h26 h25 h24 h23 h22 h19 h18 h17 h15 h14 h13 h12 h11 h10 h9 h8 h7 h5 h0
            omega

theorem term_exterior_fourth_den (o a m k loss R th ep g1 zz e2 wp zd kap fw x v sc en bn : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h7 : (zd ≥ 0))
    (h8 : (o = ((2 * e2) + zz)))
    (h9 : ((g1 > 0) → (zz = 0)))
    (h10 : (wp ≥ 0))
    (h11 : (k = (2 * kap)))
    (h12 : (fw = (wp + (R - g1))))
    (h13 : (x = (e2 + wp)))
    (h14 : (v = (kap - (2 * x))))
    (h15 : (sc = ((k + R) - g1)))
    (h16 : (en = (max 0 (g1 - (3 * x)))))
    (h17 : (bn = (max 0 (-v))))
    (h18 : (loss = (-(o + (2 * fw)))))
    (h19 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + zd + a + (2 * (g1 - (3 * x))) + (2 * sc) + (-v)))) := by
  by_cases branch0 : (g1 > 0)
  · have premise0 := h9 branch0
    clear h9
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h5
      by_cases branch2 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch2] at h16
        by_cases branch3 : (0 ≤ (-v))
        · rw [max_eq_right branch3] at h17
          clear * - branch3 premise0 h19 h18 h17 h16 h15 h14 h13 h12 h11 h8 h7 h5 h4 h3 h2 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h17
          clear * - premise0 h19 h18 h17 h16 h15 h14 h13 h12 h11 h8 h7 h5 h4 h3 h2 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h16
        clear * - h19 h16
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h5
      by_cases branch4 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch4] at h16
        by_cases branch5 : (0 ≤ (-v))
        · rw [max_eq_right branch5] at h17
          clear * - branch5 premise0 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h8 h7 h5 h1 h0
          omega
        · rw [max_eq_left (le_of_not_ge branch5)] at h17
          clear * - branch5 premise0 h19 h18 h17 h16 h15 h14 h13 h12 h11 h10 h8 h7 h5 h1 h0
          omega
      · rw [max_eq_left (le_of_not_ge branch4)] at h16
        clear * - h19 h16
        omega
  · clear h9
    by_cases branch6 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch6] at h5
      by_cases branch7 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch7] at h16
        clear * - branch0 h19 h16 h13 h10 h8 h6 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch7)] at h16
        clear * - h19 h16
        omega
    · rw [max_eq_left (le_of_not_ge branch6)] at h5
      by_cases branch8 : (0 ≤ (g1 - (3 * x)))
      · rw [max_eq_right branch8] at h16
        clear * - branch0 h19 h16 h13 h10 h8 h6 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch8)] at h16
        clear * - h19 h16
        omega

private theorem term_exterior_fourth_num_cut_0 (o m k loss R th ep g1 zz e2 wp yd fw x v sc en bn : ℤ)
    (branch2 : (0 ≤ (-v)))
    (h16 : ((g1 % 32) = 0))
    (h15 : (loss = (-(o + (2 * fw)))))
    (h14 : (bn = (-v)))
    (h13 : (en = (g1 - (3 * x))))
    (h12 : (sc = ((k + R) - g1)))
    (h11 : (x = (e2 + wp)))
    (h10 : (fw = (wp + (R - g1))))
    (h9 : (yd ≥ 0))
    (h8 : (wp ≥ 0))
    (h7 : (o = ((2 * e2) + zz)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h5 : (loss ≤ (((2 * m) - th) + 0)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h3 : (ep = ((m + 1) / 2)))
    (h2 : (m ≤ (2 * th)))
    (h1 : (m ≥ 0))
    (h0 : (o ≥ 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_contra failed_goal
  have shared_fact_0 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have residues : ((x % 4) = 0) ∨ ((x % 4) = 1) ∨ ((x % 4) = 2) ∨ ((x % 4) = 3) := by
    clear * - x
    omega
  have integer_choices : ((zz = 0)) ∨ ((zz = 1)) := by
    have original_choices_0 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h6
      first | exact h6 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (0:ℤ) := by
        clear * - h5 h15 h7 h10 residue h11 chosen
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h0 h7 chosen residue h11
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-1:ℤ) := by
        clear * - h14 h16 h13 failed_goal h12 chosen h11 residue
        omega
      have given_10 := shared_fact_0
      linarith only [given_0, given_1, given_2, given_3, given_4, given_5, given_6, given_7, given_8, given_10]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (2:ℤ) := by
        clear * - h5 h7 h11 h10 residue h15 chosen
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - h11 residue h0 chosen h7
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - chosen h13 h12 h14 residue h16 h11 failed_goal
        omega
      have given_10 := shared_fact_0
      linarith only [given_4, given_8, given_10, given_3, given_7, given_2, given_1, given_0, given_5, given_6]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (4:ℤ) := by
        clear * - h15 chosen h7 h11 h10 residue h5
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h7 h0 residue h11 chosen
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - h11 h13 h14 h16 chosen residue h12 failed_goal
        omega
      have given_10 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_10, given_6, given_5, given_3, given_7, given_1, given_8, given_0, given_4]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_2, given_7]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_0, cut_1]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (6:ℤ) := by
        clear * - chosen h5 h10 h11 h7 h15 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - chosen h0 h11 h7 residue
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-9:ℤ) := by
        clear * - h12 h16 h14 residue h13 chosen failed_goal h11
        omega
      have given_10 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_6, given_3, given_0, given_7, given_10, given_1, given_5, given_8, given_4]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_7, given_2]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_1, cut_0]
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (1:ℤ) := by
        clear * - h7 h15 h10 h5 residue chosen h11
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - chosen h11 h7 residue h0
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-2:ℤ) := by
        clear * - h14 failed_goal h11 h16 h13 h12 chosen residue
        omega
      have given_10 := shared_fact_0
      linarith only [given_1, given_0, given_10, given_6, given_3, given_2, given_7, given_8, given_4, given_5]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (3:ℤ) := by
        clear * - residue h15 h11 h5 h10 chosen h7
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - h7 h0 residue chosen h11
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - failed_goal h16 chosen residue h11 h13 h12 h14
        omega
      have given_10 := shared_fact_0
      linarith only [given_4, given_5, given_3, given_0, given_2, given_8, given_10, given_6, given_7, given_1]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (5:ℤ) := by
        clear * - h5 h10 h15 residue chosen h7 h11
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h11 residue h7 h0 chosen
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - chosen h16 failed_goal h11 h12 h14 h13 residue
        omega
      have given_10 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_10, given_1, given_5, given_8, given_3, given_4, given_7, given_6, given_0]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_7, given_2]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_0, cut_1]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (7:ℤ) := by
        clear * - h15 h10 chosen h11 h7 h5 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h11 h0 h7 chosen residue
        omega
      have given_8 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-10:ℤ) := by
        clear * - failed_goal chosen h12 h13 h16 residue h11 h14
        omega
      have given_10 := shared_fact_0
      linarith only [given_4, given_6, given_3, given_1, given_7, given_8, given_2, given_5, given_0, given_10]

private theorem term_exterior_fourth_num_cut_1 (o m k loss R th ep g1 zz e2 wp yd fw x v sc en bn : ℤ)
    (branch2 : (¬(0 ≤ (-v))))
    (h16 : ((g1 % 32) = 0))
    (h15 : (loss = (-(o + (2 * fw)))))
    (h14 : (bn = 0))
    (h13 : (en = (g1 - (3 * x))))
    (h12 : (sc = ((k + R) - g1)))
    (h11 : (x = (e2 + wp)))
    (h10 : (fw = (wp + (R - g1))))
    (h9 : (yd ≥ 0))
    (h8 : (wp ≥ 0))
    (h7 : (o = ((2 * e2) + zz)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h5 : (loss ≤ (((2 * m) - th) + 0)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h3 : (ep = ((m + 1) / 2)))
    (h2 : (m ≤ (2 * th)))
    (h1 : (m ≥ 0))
    (h0 : (o ≥ 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_contra failed_goal
  have shared_fact_0 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have residues : ((x % 4) = 0) ∨ ((x % 4) = 1) ∨ ((x % 4) = 2) ∨ ((x % 4) = 3) := by
    clear * - x
    omega
  have integer_choices : ((zz = 0)) ∨ ((zz = 1)) := by
    have original_choices_0 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h6
      first | exact h6 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (0:ℤ) := by
        clear * - chosen residue h10 h5 h15 h11 h7
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h0 h7 residue chosen h11
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-1:ℤ) := by
        clear * - failed_goal h13 h16 h11 chosen h12 h14 residue
        omega
      have given_10 := shared_fact_0
      linarith only [given_0, given_8, given_1, given_7, given_3, given_2, given_6, given_5, given_10, given_4]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (2:ℤ) := by
        clear * - h10 h7 h5 residue h11 h15 chosen
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - h0 h11 h7 chosen residue
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - chosen h12 h13 failed_goal residue h16 h14 h11
        omega
      have given_10 := shared_fact_0
      linarith only [given_10, given_7, given_3, given_8, given_5, given_0, given_2, given_6, given_4, given_1]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (4:ℤ) := by
        clear * - h5 h11 chosen h10 h7 residue h15
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h11 h7 residue chosen h0
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - residue chosen failed_goal h11 h13 h14 h12 h16
        omega
      have given_10 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_5, given_6, given_4, given_7, given_1, given_3, given_8, given_0, given_10]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_2, given_7]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_0, cut_1]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (6:ℤ) := by
        clear * - h11 h15 h7 h5 h10 chosen residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h11 chosen h0 h7 residue
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-9:ℤ) := by
        clear * - residue h14 h13 h16 chosen h12 failed_goal h11
        omega
      have given_10 := shared_fact_0
      linarith only [given_8, given_7, given_0, given_10, given_5, given_6, given_4, given_3, given_2, given_1]
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (1:ℤ) := by
        clear * - chosen h5 h15 h10 residue h11 h7
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h0 chosen h11 h7 residue
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-2:ℤ) := by
        clear * - h11 h14 h16 h13 h12 failed_goal chosen residue
        omega
      have given_10 := shared_fact_0
      linarith only [given_5, given_2, given_8, given_1, given_6, given_3, given_4, given_10, given_0, given_7]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (3:ℤ) := by
        clear * - chosen h5 h15 h7 h11 h10 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - h7 h0 h11 chosen residue
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - residue h12 chosen h14 h16 h13 h11 failed_goal
        omega
      have given_10 := shared_fact_0
      linarith only [given_5, given_8, given_0, given_1, given_6, given_4, given_2, given_7, given_10, given_3]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (5:ℤ) := by
        clear * - h10 h7 h5 h11 chosen h15 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h0 chosen h7 h11 residue
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - h11 h12 h13 failed_goal chosen residue h14 h16
        omega
      have given_10 := shared_fact_0
      linarith only [given_3, given_1, given_2, given_10, given_0, given_5, given_4, given_7, given_6, given_8]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch2 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (64*(g1 / 32) + th - 2*R - 2*m - 8*(x / 4)) ≤ (7:ℤ) := by
        clear * - h15 h10 h7 h5 chosen h11 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (m - 2*th) ≤ (0:ℤ) := by
        clear * - h2 residue
        omega
      have given_6 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_7 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h0 h11 h7 chosen residue
        omega
      have given_8 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-10:ℤ) := by
        clear * - residue h12 h16 h11 failed_goal h14 chosen h13
        omega
      have given_10 := shared_fact_0
      linarith only [given_2, given_1, given_10, given_7, given_8, given_0, given_3, given_4, given_6, given_5]

private theorem term_exterior_fourth_num_cut_3 (o m k loss R ep g1 zz e2 wp yd fw x v sc en bn : ℤ)
    (branch4 : (0 ≤ (-v)))
    (h16 : ((g1 % 32) = 0))
    (h15 : (loss = (-(o + (2 * fw)))))
    (h14 : (bn = (-v)))
    (h13 : (en = (g1 - (3 * x))))
    (h12 : (sc = ((k + R) - g1)))
    (h11 : (x = (e2 + wp)))
    (h10 : (fw = (wp + (R - g1))))
    (h9 : (yd ≥ 0))
    (h8 : (wp ≥ 0))
    (h7 : (o = ((2 * e2) + zz)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h5 : (loss ≤ (0 + 0)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h3 : (ep = ((m + 1) / 2)))
    (h1 : (m ≥ 0))
    (h0 : (o ≥ 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_contra failed_goal
  have shared_fact_0 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have residues : ((x % 4) = 0) ∨ ((x % 4) = 1) ∨ ((x % 4) = 2) ∨ ((x % 4) = 3) := by
    clear * - x
    omega
  have integer_choices : ((zz = 0)) ∨ ((zz = 1)) := by
    have original_choices_0 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h6
      first | exact h6 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h7 chosen h11 residue h10 h15 h5
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h0 residue h11 chosen h7
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-1:ℤ) := by
        clear * - h16 h12 h13 h11 failed_goal h14 chosen residue
        omega
      have given_9 := shared_fact_0
      linarith only [given_3, given_2, given_1, given_9, given_4, given_0, given_5, given_7, given_6]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - h15 h10 h5 h7 h11 chosen residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - residue h7 h11 h0 chosen
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - chosen h11 h16 failed_goal h13 residue h14 h12
        omega
      have given_9 := shared_fact_0
      linarith only [given_2, given_3, given_5, given_6, given_1, given_9, given_7, given_4, given_0]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - chosen residue h15 h11 h10 h7 h5
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h7 h0 chosen residue h11
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - h16 h11 h14 residue h12 failed_goal chosen h13
        omega
      have given_9 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_0, given_7, given_4, given_3, given_5, given_9, given_1, given_6]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_2, given_6]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_0, cut_1]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h15 chosen h10 h7 h5 h11 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h11 chosen h0 h7 residue
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-9:ℤ) := by
        clear * - h13 h11 chosen residue h16 h12 failed_goal h14
        omega
      have given_9 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_0, given_5, given_6, given_4, given_9, given_1, given_7, given_3]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_6, given_2]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_0, cut_1]
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h5 residue h15 chosen h11 h10 h7
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - chosen h0 residue h7 h11
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-2:ℤ) := by
        clear * - failed_goal chosen h16 h12 h11 h14 h13 residue
        omega
      have given_9 := shared_fact_0
      linarith only [given_5, given_3, given_1, given_0, given_4, given_2, given_7, given_9, given_6]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - residue h7 h10 h15 h5 chosen h11
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - chosen residue h11 h0 h7
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - h11 h13 residue chosen h16 failed_goal h14 h12
        omega
      have given_9 := shared_fact_0
      linarith only [given_6, given_2, given_4, given_9, given_0, given_5, given_1, given_3, given_7]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h7 h5 chosen h11 h10 residue h15
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h0 chosen h11 h7 residue
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - residue h12 h14 chosen h11 h16 h13 failed_goal
        omega
      have given_9 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_5, given_9, given_3, given_6, given_1, given_7, given_0, given_4]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_2, given_6]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_0, cut_1]
    · have given_0 : (v) ≤ (0:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h11 h10 h7 h15 chosen h5 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h11 chosen h7 h0 residue
        omega
      have given_7 : (k + R + yd + 12*(x / 4) - 3*v - 32*(g1 / 32) - wp) ≤ (-10:ℤ) := by
        clear * - failed_goal h12 h14 h11 residue h13 h16 chosen
        omega
      have given_9 := shared_fact_0
      linarith only [given_3, given_5, given_2, given_9, given_0, given_7, given_6, given_1, given_4]

private theorem term_exterior_fourth_num_cut_4 (o m k loss R ep g1 zz e2 wp yd fw x v sc en bn : ℤ)
    (branch4 : (¬(0 ≤ (-v))))
    (h16 : ((g1 % 32) = 0))
    (h15 : (loss = (-(o + (2 * fw)))))
    (h14 : (bn = 0))
    (h13 : (en = (g1 - (3 * x))))
    (h12 : (sc = ((k + R) - g1)))
    (h11 : (x = (e2 + wp)))
    (h10 : (fw = (wp + (R - g1))))
    (h9 : (yd ≥ 0))
    (h8 : (wp ≥ 0))
    (h7 : (o = ((2 * e2) + zz)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h5 : (loss ≤ (0 + 0)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h3 : (ep = ((m + 1) / 2)))
    (h1 : (m ≥ 0))
    (h0 : (o ≥ 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_contra failed_goal
  have shared_fact_0 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have residues : ((x % 4) = 0) ∨ ((x % 4) = 1) ∨ ((x % 4) = 2) ∨ ((x % 4) = 3) := by
    clear * - x
    omega
  have integer_choices : ((zz = 0)) ∨ ((zz = 1)) := by
    have original_choices_0 : ((zz = 0)) ∨ ((zz = 1)) := by
      clear * - h6
      first | exact h6 | omega
    rcases original_choices_0 with choice_0 | choice_0
    · exact Or.inl choice_0
    · exact Or.inr (choice_0)
  rcases integer_choices with chosen | chosen
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h7 h10 h5 residue h15 h11 chosen
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - h0 chosen h7 residue h11
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-1:ℤ) := by
        clear * - chosen residue h13 h11 h14 failed_goal h12 h16
        omega
      have given_9 := shared_fact_0
      linarith only [given_9, given_6, given_3, given_5, given_2, given_1, given_7, given_0, given_4]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - residue h5 h7 h11 h15 h10 chosen
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - chosen h7 residue h11 h0
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - h13 chosen h11 h14 h12 residue failed_goal h16
        omega
      have given_9 := shared_fact_0
      linarith only [given_2, given_1, given_4, given_5, given_0, given_6, given_9, given_7, given_3]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h11 h5 h10 chosen h7 residue h15
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - residue h11 h7 h0 chosen
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-5:ℤ) := by
        clear * - h12 h16 h13 h11 h14 failed_goal chosen residue
        omega
      have given_9 := shared_fact_0
      have cut_0_strict : ((x / 4)) < (0:ℤ) := by
        linarith only [given_9, given_4, given_7, given_5, given_6, given_0, given_1, given_3]
      have cut_0 : ((x / 4)) ≤ (-1:ℤ) := by
        clear * - cut_0_strict
        omega
      have cut_1_strict : (0 - (x / 4)) < (1:ℤ) := by
        linarith only [given_2, given_6]
      have cut_1 : (0 - (x / 4)) ≤ (0:ℤ) := by
        clear * - cut_1_strict
        omega
      linarith only [cut_1, cut_0]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h10 h7 h11 chosen h5 h15 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h7 h0 h11 chosen residue
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-9:ℤ) := by
        clear * - failed_goal h14 residue chosen h16 h12 h13 h11
        omega
      have given_9 := shared_fact_0
      linarith only [given_4, given_2, given_9, given_6, given_0, given_1, given_7, given_5, given_3]
  · rcases residues with residue | residue | residue | residue
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - residue h11 h5 h10 chosen h15 h7
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (0:ℤ) := by
        clear * - chosen residue h11 h7 h0
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-2:ℤ) := by
        clear * - h12 chosen failed_goal h13 h11 h16 h14 residue
        omega
      have given_9 := shared_fact_0
      linarith only [given_4, given_9, given_7, given_0, given_1, given_5, given_3, given_6, given_2]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - h5 h7 h11 residue h10 h15 chosen
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (1:ℤ) := by
        clear * - h0 h11 residue chosen h7
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - failed_goal h12 h16 h14 h11 residue chosen h13
        omega
      have given_9 := shared_fact_0
      linarith only [given_6, given_5, given_9, given_1, given_3, given_7, given_2, given_4, given_0]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h5 h10 residue h7 chosen h11 h15
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h4 h3 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (2:ℤ) := by
        clear * - h0 residue h7 h11 chosen
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-6:ℤ) := by
        clear * - h11 h14 h16 residue h12 h13 failed_goal chosen
        omega
      have given_9 := shared_fact_0
      linarith only [given_0, given_4, given_7, given_9, given_6, given_1, given_2, given_5, given_3]
    · have given_0 : (0 - v) ≤ (-1:ℤ) := by
        clear * - branch4 residue
        omega
      have given_1 : (0 - yd) ≤ (0:ℤ) := by
        clear * - h9 residue
        omega
      have given_2 : (0 - wp) ≤ (0:ℤ) := by
        clear * - h8 residue
        omega
      have given_3 : (32*(g1 / 32) - R - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h7 h10 h11 chosen h15 h5 residue
        omega
      have given_4 : (2*((m + 1) / 2) - k) ≤ (0:ℤ) := by
        clear * - h3 h4 residue
        omega
      have given_5 : (0 - m) ≤ (0:ℤ) := by
        clear * - h1 residue
        omega
      have given_6 : (wp - 4*(x / 4)) ≤ (3:ℤ) := by
        clear * - h7 chosen h11 h0 residue
        omega
      have given_7 : (v + k + R + yd + 12*(x / 4) - 32*(g1 / 32) - wp) ≤ (-10:ℤ) := by
        clear * - h11 failed_goal h16 h14 h13 residue chosen h12
        omega
      have given_9 := shared_fact_0
      linarith only [given_5, given_2, given_1, given_4, given_9, given_7, given_3, given_0, given_6]

theorem term_exterior_fourth_num (o m k loss R th ep g1 zz e2 wp yd fw x v sc en bn : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (m ≥ 0))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : (wp ≥ 0))
    (h9 : (yd ≥ 0))
    (h10 : (fw = (wp + (R - g1))))
    (h11 : (x = (e2 + wp)))
    (h12 : (sc = ((k + R) - g1)))
    (h13 : (en = (max 0 (g1 - (3 * x)))))
    (h14 : (bn = (max 0 (-v))))
    (h15 : (loss = (-(o + (2 * fw)))))
    (h16 : ((g1 % 32) = 0))
    (h17 : ((en - 1) > 0))
    : ((4 * (((en - 1) + 3) / 4)) ≤ (0 + ((4 * bn) + g1 + (-x) + sc + zz + yd + e2 + v))) := by
  by_cases branch0 : (0 ≤ ((2 * m) - th))
  · rw [max_eq_right branch0] at h5
    by_cases branch1 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch1] at h13
      by_cases branch2 : (0 ≤ (-v))
      · rw [max_eq_right branch2] at h14
        clear * - branch2 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
        exact term_exterior_fourth_num_cut_0 o m k loss R th ep g1 zz e2 wp yd fw x v sc en bn branch2 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
      · rw [max_eq_left (le_of_not_ge branch2)] at h14
        clear * - branch2 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
        exact term_exterior_fourth_num_cut_1 o m k loss R th ep g1 zz e2 wp yd fw x v sc en bn branch2 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
    · rw [max_eq_left (le_of_not_ge branch1)] at h13
      clear * - h17 h13
      omega
  · rw [max_eq_left (le_of_not_ge branch0)] at h5
    by_cases branch3 : (0 ≤ (g1 - (3 * x)))
    · rw [max_eq_right branch3] at h13
      by_cases branch4 : (0 ≤ (-v))
      · rw [max_eq_right branch4] at h14
        clear * - branch4 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
        exact term_exterior_fourth_num_cut_3 o m k loss R ep g1 zz e2 wp yd fw x v sc en bn branch4 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
      · rw [max_eq_left (le_of_not_ge branch4)] at h14
        clear * - branch4 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
        exact term_exterior_fourth_num_cut_4 o m k loss R ep g1 zz e2 wp yd fw x v sc en bn branch4 h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
    · rw [max_eq_left (le_of_not_ge branch3)] at h13
      clear * - h17 h13
      omega

theorem term_exterior_log_near_first (o a h m k loss R th ep g1 zz e2 wp zd kap fw x v sc cost : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (m ≥ 0))
    (h4 : (m ≤ (2 * th)))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h8 : (zd ≥ 0))
    (h9 : (o = ((2 * e2) + zz)))
    (h10 : ((g1 > 0) → (zz = 0)))
    (h11 : (wp ≥ 0))
    (h12 : ((m > 0) → (((a + 0) - (4 * m)) ≥ (min 0 (min ((0 + h) - (2 * m)) (a + 0 + zz + (4 * (R - g1))))))))
    (h13 : (fw = (wp + (R - g1))))
    (h14 : (x = (e2 + wp)))
    (h15 : (v = (kap - (2 * x))))
    (h16 : (sc = ((k + R) - g1)))
    (h17 : (cost = (loss - k)))
    (h18 : (loss = (-(o + (2 * fw)))))
    (h19 : (g1 > 0))
    (h20 : (((g1 + 0) - (3 * x) - (1 * (kap - cost))) > 0))
    : (((g1 + 0) - (3 * x) - (1 * (kap - cost))) ≤ ((zd + a + sc + (2 * (g1 - (3 * x)))) - (2 * v) - zz)) := by
  by_cases branch0 : (g1 > 0)
  · have premise0 := h10 branch0
    clear h10
    by_cases branch1 : (m > 0)
    · have premise1 := h12 branch1
      clear h12
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h7
        by_cases branch3 : (((0 + h) - (2 * m)) ≤ (a + 0 + zz + (4 * (R - g1))))
        · rw [min_eq_left branch3] at premise1
          clear * - branch3 premise0 h20 h18 h17 h16 h15 h14 h13 h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
          omega
        · rw [min_eq_right (le_of_not_ge branch3)] at premise1
          by_cases branch4 : (0 ≤ (a + 0 + zz + (4 * (R - g1))))
          · rw [min_eq_left branch4] at premise1
            clear * - premise1 premise0 h20 h18 h17 h16 h15 h14 h13 h11 h9 h8 h7 h6 h5 h4 h1 h0
            omega
          · rw [min_eq_right (le_of_not_ge branch4)] at premise1
            clear * - premise1 premise0 h20 h18 h17 h16 h15 h14 h13 h9 h8 h7 h6 h5 h4 h0
            omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h7
        clear * - branch1 premise0 h20 h18 h17 h16 h15 h14 h13 h11 h9 h8 h7 h6 h5 h1 h0
        omega
    · clear h12
      by_cases branch5 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch5] at h7
        clear * - branch1 premise0 h20 h18 h17 h16 h15 h14 h13 h11 h9 h8 h7 h6 h5 h4 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch5)] at h7
        clear * - premise0 h20 h18 h17 h16 h15 h14 h13 h11 h9 h8 h7 h6 h5 h3 h1 h0
        omega
  · clear h10
    clear * - branch0 h19
    omega

theorem term_exterior_log_near_second (o m k loss th ep g1 zz e2 wp yd kap x cost : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (m ≥ 0))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : (o = ((2 * e2) + zz)))
    (h7 : ((g1 > 0) → (zz = 0)))
    (h8 : (wp ≥ 0))
    (h9 : (yd ≥ 0))
    (h10 : (k = (2 * kap)))
    (h11 : (x = (e2 + wp)))
    (h12 : (cost = (loss - k)))
    (h13 : (g1 > 0))
    : (((g1 + 0) - (3 * x) - (1 * (kap - cost))) ≤ ((g1 + yd) - wp)) := by
  by_cases branch0 : (g1 > 0)
  · have premise0 := h7 branch0
    clear h7
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h5
      clear * - premise0 h12 h11 h10 h9 h8 h6 h5 h4 h3 h2 h0
      omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h5
      clear * - premise0 h12 h11 h10 h9 h8 h6 h5 h4 h3 h1 h0
      omega
  · clear h7
    clear * - branch0 h13
    omega

theorem term_exterior_log_zero_plus (o g a h m k P loss R th ep pb g1 zz e2 wp kap x sc cost : ℤ)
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
    (h13 : (P = (e2 + (2 * wp))))
    (h14 : (P ≥ 0))
    (h15 : (P ≥ (g - 0 - R - pb)))
    (h16 : (k = (2 * kap)))
    (h17 : (x = (e2 + wp)))
    (h18 : (sc = ((k + R) - g1)))
    (h19 : (cost = (loss - k)))
    (h20 : (g1 = 0))
    : ((((g1 + 0) - (3 * x) - (1 * (kap - cost))) + ((3 * kap) - (2 * x) - sc - zz)) ≤ 0) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h12 branch0
    clear h12
    by_cases branch1 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch1] at h8
      by_cases branch2 : (0 ≤ (th - ep - h - 0))
      · rw [max_eq_right branch2] at h11
        clear * - premise0 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1 h0
        omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h11
        clear * - premise0 branch0 h20 h19 h18 h17 h16 h15 h13 h11 h10 h9 h8 h7 h6 h5 h3 h0
        omega
    · rw [max_eq_left (le_of_not_ge branch1)] at h8
      clear * - branch1 branch0 h6 h5
      omega
  · clear h12
    by_cases branch3 : (0 ≤ ((2 * m) - th))
    · rw [max_eq_right branch3] at h8
      by_cases branch4 : (0 ≤ (th - ep - h - 0))
      · rw [max_eq_right branch4] at h11
        clear * - branch0 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch4)] at h11
        clear * - branch0 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h5 h3 h1
        omega
    · rw [max_eq_left (le_of_not_ge branch3)] at h8
      by_cases branch5 : (0 ≤ (th - ep - h - 0))
      · rw [max_eq_right branch5] at h11
        clear * - h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h4 h3 h2 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch5)] at h11
        clear * - branch3 h20 h19 h18 h17 h16 h15 h14 h13 h11 h10 h9 h8 h7 h6 h4 h3 h1
        omega

theorem term_exterior_log_zero_minus (o m k P loss R th ep g1 zz e2 wp kap fw x sc cost : ℤ)
    (h0 : (o ≥ 0))
    (h1 : (m ≥ 0))
    (h2 : (m ≤ (2 * th)))
    (h3 : (ep = ((m + 1) / 2)))
    (h4 : (k ≥ ((2 * ep) - 0)))
    (h5 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h6 : ((zz = 0) ∨ (zz = 1)))
    (h7 : (o = ((2 * e2) + zz)))
    (h8 : (P = (e2 + (2 * wp))))
    (h9 : (P ≥ 0))
    (h10 : (k = (2 * kap)))
    (h11 : (fw = (wp + (R - g1))))
    (h12 : (x = (e2 + wp)))
    (h13 : (sc = ((k + R) - g1)))
    (h14 : (cost = (loss - k)))
    (h15 : (loss = (-(o + (2 * fw)))))
    (h16 : (g1 = 0))
    : ((((g1 + 0) - (3 * x) - (1 * (kap - cost))) + (-((3 * kap) - (2 * x) - sc - zz))) ≤ 0) := by
  by_cases branch0 : (0 ≤ ((2 * m) - th))
  · rw [max_eq_right branch0] at h5
    clear * - h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
    omega
  · rw [max_eq_left (le_of_not_ge branch0)] at h5
    clear * - h16 h15 h14 h13 h12 h11 h10 h9 h8 h7 h6 h5 h4 h3 h1 h0
    omega

private theorem term_exterior_loss_cut_2 (o g a h m k P loss R th ep pb g1 zz e2 wp Pi zd kap j w fw x v sc cost az orderH charge : ℤ)
    (premise1 : (zz = 0))
    (branch1 : (g1 > 0))
    (premise0 : ((th - m - 0 - a) = (2 * R)))
    (h33 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    (h32 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h31 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h30 : (charge ≥ (g1 - orderH)))
    (h28 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h27 : (cost = (loss - k)))
    (h26 : (sc = ((k + R) - g1)))
    (h25 : (v = (kap - (2 * x))))
    (h24 : (x = (e2 + wp)))
    (h23 : (j ≥ w))
    (h22 : (fw = (wp + (R - g1))))
    (h21 : (fw = (w - o - g)))
    (h20 : (j = (a + (2 * R))))
    (h19 : (k = (2 * kap)))
    (h18 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h17 : (Pi = (4 * m)))
    (h16 : (P ≥ (g - 0 - R - pb)))
    (h15 : (P = (e2 + (2 * wp))))
    (h11 : (pb = (((th - ep - h - 0) + 1) / 2)))
    (h10 : (o = ((2 * e2) + zz)))
    (h9 : ((g1 = 0) ∨ (zd = 0)))
    (h7 : (loss ≤ (((2 * m) - th) + 0)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h5 : (ep = ((m + 1) / 2)))
    (h3 : (th = (o + (2 * g))))
    (h2 : (h ≥ 0))
    (h0 : (a ≥ 0))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 0)) := by
  by_contra failed_goal
  have shared_fact_0 : (0 - g1) ≤ (-1:ℤ) := by
    clear * - branch1
    omega
  have shared_fact_1 : (zz) ≤ (0:ℤ) := by
    clear * - premise1
    omega
  have shared_fact_2 : (m + a + 2*R - th) ≤ (0:ℤ) := by
    clear * - premise0
    omega
  have shared_fact_3 : (g1 - charge - orderH) ≤ (0:ℤ) := by
    clear * - h30
    omega
  have shared_fact_4 : (zd + 4*x + 3*v - zz - 4*az - sc) ≤ (0:ℤ) := by
    clear * - h28
    omega
  have shared_fact_5 : (cost + k - loss) ≤ (0:ℤ) := by
    clear * - h27
    omega
  have shared_fact_6 : (g1 + sc - R - k) ≤ (0:ℤ) := by
    clear * - h26
    omega
  have shared_fact_7 : (kap - 2*x - v) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_8 : (x - e2 - wp) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_9 : (w - j) ≤ (0:ℤ) := by
    clear * - h23
    omega
  have shared_fact_10 : (R + wp - g1 - fw) ≤ (0:ℤ) := by
    clear * - h22
    omega
  have shared_fact_11 : (fw + o + g - w) ≤ (0:ℤ) := by
    clear * - h21
    omega
  have shared_fact_12 : (j - a - 2*R) ≤ (0:ℤ) := by
    clear * - h20
    omega
  have shared_fact_13 : (k - 2*kap) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_14 : (4*g1 - zz - 4*R - Pi) ≤ (0:ℤ) := by
    clear * - h18
    omega
  have shared_fact_15 : (Pi - 4*m) ≤ (0:ℤ) := by
    clear * - h17
    omega
  have shared_fact_16 : (zz + 2*e2 - o) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_17 : (th + loss - 2*m) ≤ (0:ℤ) := by
    clear * - h7
    omega
  have shared_fact_18 : (2*ep - k) ≤ (0:ℤ) := by
    clear * - h6
    omega
  have shared_fact_19 : (((m + 1) / 2) - ep) ≤ (0:ℤ) := by
    clear * - h5
    omega
  have shared_fact_20 : (th - o - 2*g) ≤ (0:ℤ) := by
    clear * - h3
    omega
  have shared_fact_21 : (0 - a) ≤ (0:ℤ) := by
    clear * - h0
    omega
  have shared_fact_22 : (7*charge + 48*x - 28*cost) ≤ (-1:ℤ) := by
    clear * - failed_goal
    omega
  have shared_fact_23 : (m - 2*((m + 1) / 2)) ≤ (0:ℤ) := by
    clear * - m
    omega
  have shared_fact_24 : (0 - zz) ≤ (0:ℤ) := by
    clear * - premise1
    omega
  have shared_fact_29 : (2*x + v - kap) ≤ (0:ℤ) := by
    clear * - h25
    omega
  have shared_fact_30 : (e2 + wp - x) ≤ (0:ℤ) := by
    clear * - h24
    omega
  have shared_fact_34 : (2*kap - k) ≤ (0:ℤ) := by
    clear * - h19
    omega
  have shared_fact_36 : (g - R - P - pb) ≤ (0:ℤ) := by
    clear * - h16
    omega
  have shared_fact_37 : (P - e2 - 2*wp) ≤ (0:ℤ) := by
    clear * - h15
    omega
  have shared_fact_39 : (pb - (((th - ep - h - 0) + 1) / 2)) ≤ (0:ℤ) := by
    clear * - h11
    omega
  have shared_fact_40 : (o - zz - 2*e2) ≤ (0:ℤ) := by
    clear * - h10
    omega
  have shared_fact_42 : (0 - h) ≤ (0:ℤ) := by
    clear * - h2
    omega
  have shared_fact_43 : (ep + h + 2*(((th - ep - h - 0) + 1) / 2) - th) ≤ (1:ℤ) := by
    clear * - ep
    omega
  have integer_choices : (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (g1 = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (zd = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (g1 = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (zd = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (g1 = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (zd = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (g1 = 0)) ∨ (((16 * az) ≤ (5 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (zd = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (g1 = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≤ 0) ∧ (zd = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (g1 = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≤ orderH) ∧ (g1 ≥ orderH) ∧ (zd = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (g1 = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≤ 0) ∧ (zd = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (g1 = 0)) ∨ (((16 * az) ≥ (6 * orderH)) ∧ (g1 ≥ (2 * orderH)) ∧ (g1 ≥ orderH) ∧ (zd = 0)) := by
    have original_choices_0 : (((16 * az) ≤ (5 * orderH))) ∨ (((16 * az) ≥ (6 * orderH))) := by
      clear * - h33
      first | exact h33 | omega
    have original_choices_1 : ((g1 ≤ orderH)) ∨ ((g1 ≥ (2 * orderH))) := by
      clear * - h32
      first | exact h32 | omega
    have original_choices_2 : ((g1 ≤ 0)) ∨ ((g1 ≥ orderH)) := by
      clear * - h31
      first | exact h31 | omega
    have original_choices_3 : ((g1 = 0)) ∨ ((zd = 0)) := by
      clear * - h9
      first | exact h9 | omega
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
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_46]
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_46]
  · have given_2 := shared_fact_0
    have given_47 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_47]
  · have given_0 := shared_fact_1
    have given_4 := shared_fact_2
    have given_5 := shared_fact_3
    have given_7 := shared_fact_4
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_13 := shared_fact_7
    have given_14 := shared_fact_8
    have given_16 := shared_fact_9
    have given_18 := shared_fact_10
    have given_19 := shared_fact_11
    have given_21 := shared_fact_12
    have given_23 := shared_fact_13
    have given_25 := shared_fact_14
    have given_26 := shared_fact_15
    have given_34 := shared_fact_16
    have given_35 := shared_fact_17
    have given_36 := shared_fact_18
    have given_38 := shared_fact_19
    have given_39 := shared_fact_20
    have given_42 := shared_fact_21
    have given_43 := shared_fact_22
    have given_44 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_46 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_48 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_52 := shared_fact_23
    linarith only [given_42, given_16, given_43, given_46, given_39, given_19, given_35, given_23, given_13, given_7, given_5, given_48, given_10, given_0, given_36, given_8, given_14, given_34, given_21, given_52, given_26, given_38, given_25, given_18, given_4, given_44]
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_46]
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_46]
  · have given_2 := shared_fact_0
    have given_47 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_47, given_2]
  · have given_0 := shared_fact_1
    have given_2 := shared_fact_0
    have given_4 := shared_fact_2
    have given_5 := shared_fact_3
    have given_7 := shared_fact_4
    have given_8 := shared_fact_5
    have given_10 := shared_fact_6
    have given_13 := shared_fact_7
    have given_14 := shared_fact_8
    have given_16 := shared_fact_9
    have given_18 := shared_fact_10
    have given_19 := shared_fact_11
    have given_21 := shared_fact_12
    have given_23 := shared_fact_13
    have given_25 := shared_fact_14
    have given_26 := shared_fact_15
    have given_34 := shared_fact_16
    have given_35 := shared_fact_17
    have given_36 := shared_fact_18
    have given_38 := shared_fact_19
    have given_39 := shared_fact_20
    have given_42 := shared_fact_21
    have given_43 := shared_fact_22
    have given_44 : (16*az - 5*orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_45 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_48 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_52 := shared_fact_23
    linarith only [given_2, given_25, given_42, given_44, given_19, given_18, given_0, given_8, given_26, given_4, given_34, given_16, given_21, given_23, given_39, given_13, given_52, given_5, given_35, given_10, given_7, given_38, given_45, given_43, given_14, given_36, given_48]
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_46, given_2]
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_46, given_2]
  · have given_2 := shared_fact_0
    have given_47 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_47]
  · have given_0 := shared_fact_1
    have given_1 := shared_fact_24
    have given_2 := shared_fact_0
    have given_3 : (th - m - a - 2*R) ≤ (0:ℤ) := by
      clear * - premise0
      omega
    have given_4 := shared_fact_2
    have given_5 := shared_fact_3
    have given_6 : (zz + 4*az + sc - zd - 4*x - 3*v) ≤ (0:ℤ) := by
      clear * - h28
      omega
    have given_7 := shared_fact_4
    have given_8 := shared_fact_5
    have given_9 : (loss - cost - k) ≤ (0:ℤ) := by
      clear * - h27
      omega
    have given_10 := shared_fact_6
    have given_11 : (R + k - g1 - sc) ≤ (0:ℤ) := by
      clear * - h26
      omega
    have given_12 := shared_fact_29
    have given_13 := shared_fact_7
    have given_14 := shared_fact_8
    have given_15 := shared_fact_30
    have given_16 := shared_fact_9
    have given_17 : (g1 + fw - R - wp) ≤ (0:ℤ) := by
      clear * - h22
      omega
    have given_18 := shared_fact_10
    have given_19 := shared_fact_11
    have given_20 : (w - fw - o - g) ≤ (0:ℤ) := by
      clear * - h21
      omega
    have given_21 := shared_fact_12
    have given_22 : (a + 2*R - j) ≤ (0:ℤ) := by
      clear * - h20
      omega
    have given_23 := shared_fact_13
    have given_24 := shared_fact_34
    have given_25 := shared_fact_14
    have given_26 := shared_fact_15
    have given_27 : (4*m - Pi) ≤ (0:ℤ) := by
      clear * - h17
      omega
    have given_28 := shared_fact_36
    have given_29 := shared_fact_37
    have given_30 : (e2 + 2*wp - P) ≤ (0:ℤ) := by
      clear * - h15
      omega
    have given_31 := shared_fact_39
    have given_33 := shared_fact_40
    have given_34 := shared_fact_16
    have given_35 := shared_fact_17
    have given_36 := shared_fact_18
    have given_38 := shared_fact_19
    have given_39 := shared_fact_20
    have given_40 : (o + 2*g - th) ≤ (0:ℤ) := by
      clear * - h3
      omega
    have given_41 := shared_fact_42
    have given_42 := shared_fact_21
    have given_43 := shared_fact_22
    have given_44 : (6*orderH - 16*az) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_45 : (g1 - orderH) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_46 : (orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_47 : (zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_48 : (0 - zd) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_49 := shared_fact_43
    have given_52 := shared_fact_23
    have cut_0_strict : (th) < (5:ℤ) := by
      linarith only [given_28, given_12, given_52, given_45, given_39, given_1, given_31, given_29, given_4, given_36, given_15, given_44, given_6, given_11, given_33, given_16, given_41, given_18, given_42, given_35, given_5, given_38, given_47, given_24, given_19, given_21, given_43, given_49, given_8]
    have cut_0 : (th) ≤ (4:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (a) < (2:ℤ) := by
      linarith only [given_26, given_5, given_47, given_52, given_16, given_25, given_44, given_15, given_19, given_45, given_49, given_11, given_24, given_39, given_28, given_38, given_43, given_41, given_8, given_4, given_29, given_35, given_21, given_18, given_0, given_36, given_31, given_6, given_12, given_33]
    have cut_1 : (a) ≤ (1:ℤ) := by
      clear * - cut_1_strict
      omega
    have cut_2_strict : (v) < (2:ℤ) := by
      linarith only [given_31, given_24, given_11, given_41, given_33, given_36, given_5, given_15, given_18, given_47, given_43, given_52, given_6, given_12, given_45, given_49, given_0, given_8, given_38, given_19, given_42, given_21, given_28, given_4, given_16, given_29, given_39, given_35, given_44]
    have cut_2 : (v) ≤ (1:ℤ) := by
      clear * - cut_2_strict
      omega
    have cut_3_strict : (sc) < (2:ℤ) := by
      linarith only [given_16, given_41, given_1, given_15, given_5, given_47, given_38, given_6, given_44, given_8, given_49, given_36, given_45, given_52, given_28, given_18, given_4, given_19, given_42, given_10, given_21, given_29, given_24, given_12, given_39, given_35, given_31, given_33, given_43]
    have cut_3 : (sc) ≤ (1:ℤ) := by
      clear * - cut_3_strict
      omega
    have cut_4_strict : (cost) < (4:ℤ) := by
      linarith only [given_25, given_11, given_33, given_26, given_1, given_15, given_47, given_5, given_6, given_12, given_49, given_43, given_44, given_45, given_19, given_29, given_16, given_28, given_41, given_4, given_42, given_8, given_52, given_39, given_24, given_18, given_35, given_21, given_31, given_38]
    have cut_4 : (cost) ≤ (3:ℤ) := by
      clear * - cut_4_strict
      omega
    have cut_5_strict : (pb) < (2:ℤ) := by
      linarith only [given_6, given_39, given_0, given_24, given_28, given_45, given_49, given_5, given_35, given_44, given_16, given_4, given_36, given_21, given_18, given_8, given_43, given_12, given_29, given_42, given_31, given_19, given_15, given_47, given_33, given_38, given_11, given_52, given_41]
    have cut_5 : (pb) ≤ (1:ℤ) := by
      clear * - cut_5_strict
      omega
    have cut_6_strict : (0 - th) < (0:ℤ) := by
      linarith only [given_26, given_16, given_31, given_42, given_41, given_19, given_39, given_21, given_29, given_0, given_25, given_28, given_52, given_4, given_18, given_34, given_38, given_49, given_2]
    have cut_6 : (0 - th) ≤ (-1:ℤ) := by
      clear * - cut_6_strict
      omega
    have cut_7_strict : (0 - az) < (0:ℤ) := by
      linarith only [given_44, given_2, given_45]
    have cut_7 : (0 - az) ≤ (-1:ℤ) := by
      clear * - cut_7_strict
      omega
    have cut_8_strict : (0 - kap) < (0:ℤ) := by
      linarith only [given_29, given_49, given_15, given_23, given_36, given_35, given_42, given_41, given_26, given_2, given_5, given_0, given_31, given_8, given_38, given_43, given_4, given_33, given_28, given_52, given_46, given_39, given_25]
    have cut_8 : (0 - kap) ≤ (-1:ℤ) := by
      clear * - cut_8_strict
      omega
    have cut_9_strict : (0 - pb) < (0:ℤ) := by
      linarith only [given_42, given_15, given_6, given_43, given_44, given_47, given_25, given_26, given_18, given_35, given_19, given_8, given_1, given_28, given_45, given_24, given_11, given_16, given_21, given_29, given_12, given_2, given_39, given_4, given_33, given_5]
    have cut_9 : (0 - pb) ≤ (-1:ℤ) := by
      clear * - cut_9_strict
      omega
    have cut_10_strict : (0 - (((th - ep - h - 0) + 1) / 2)) < (0:ℤ) := by
      linarith only [given_47, given_5, given_26, given_33, given_12, given_29, given_24, given_39, given_45, given_21, given_6, given_18, given_42, given_43, given_4, given_25, given_35, given_28, given_11, given_16, given_15, given_8, given_2, given_19, given_44, given_31, given_1]
    have cut_10 : (0 - (((th - ep - h - 0) + 1) / 2)) ≤ (-1:ℤ) := by
      clear * - cut_10_strict
      omega
    have cut_11_strict : (R + P + pb - g) < (1:ℤ) := by
      linarith only [given_19, given_15, given_12, given_26, given_8, given_35, given_5, given_1, given_41, given_21, given_39, given_47, given_52, given_25, given_2, given_49, given_38, given_43, given_45, given_11, given_31, given_33, given_16, given_29, given_6, given_42, given_18, given_4, given_44, given_24]
    have cut_11 : (R + P + pb - g) ≤ (0:ℤ) := by
      clear * - cut_11_strict
      omega
    have cut_12_strict : (j - w) < (1:ℤ) := by
      linarith only [given_38, given_12, given_24, given_8, given_25, given_49, given_18, given_43, given_26, given_11, given_6, given_19, given_42, given_45, given_47, given_33, given_52, given_36, given_5, given_21, given_39, given_28, given_29, given_4, given_15, given_41, given_35, given_31, given_0, given_44]
    have cut_12 : (j - w) ≤ (0:ℤ) := by
      clear * - cut_12_strict
      omega
    have cut_13_strict : (zz + 4*R + Pi - 4*g1) < (6:ℤ) := by
      linarith only [given_16, given_52, given_39, given_15, given_19, given_41, given_31, given_26, given_42, given_36, given_35, given_49, given_43, given_8, given_11, given_0, given_18, given_5, given_45, given_29, given_24, given_12, given_28, given_4, given_21, given_47, given_33, given_38, given_6, given_44]
    have cut_13 : (zz + 4*R + Pi - 4*g1) ≤ (5:ℤ) := by
      clear * - cut_13_strict
      omega
    have cut_14_strict : (k - 2*ep) < (2:ℤ) := by
      linarith only [given_16, given_47, given_26, given_15, given_6, given_5, given_18, given_49, given_44, given_41, given_39, given_45, given_33, given_12, given_8, given_35, given_31, given_42, given_29, given_21, given_0, given_11, given_24, given_19, given_4, given_28, given_43, given_52, given_25, given_38]
    have cut_14 : (k - 2*ep) ≤ (1:ℤ) := by
      clear * - cut_14_strict
      omega
    have cut_15_strict : (2*m - th - loss) < (1:ℤ) := by
      linarith only [given_21, given_19, given_45, given_36, given_18, given_31, given_44, given_29, given_52, given_26, given_49, given_42, given_6, given_38, given_47, given_0, given_11, given_41, given_12, given_39, given_8, given_5, given_4, given_28, given_33, given_15, given_25, given_16, given_24, given_43]
    have cut_15 : (2*m - th - loss) ≤ (0:ℤ) := by
      clear * - cut_15_strict
      omega
    have cut_16_strict : (az) < (2:ℤ) := by
      linarith only [cut_14, given_49, given_11, given_17, cut_12, given_22, given_41, given_12, cut_2, given_1, cut_4, given_40, cut_0, cut_15, given_6, given_3, given_33, given_15, given_9, given_24, given_47, given_20, cut_10]
    have cut_16 : (az) ≤ (1:ℤ) := by
      clear * - cut_16_strict
      omega
    have cut_17_strict : (0 - x) < (0:ℤ) := by
      linarith only [given_11, given_33, cut_2, given_0, given_6, given_29, cut_7, cut_13, cut_12, given_24, given_3, cut_8, cut_5, given_47, given_27, given_15, given_20, given_28, given_22, given_42, cut_6, given_17]
    have cut_17 : (0 - x) ≤ (-1:ℤ) := by
      clear * - cut_17_strict
      omega
    have cut_18_strict : (0 - v) < (0:ℤ) := by
      linarith only [given_30, given_14, cut_11, given_34, given_13, given_38, cut_9, given_23, cut_1, given_1, given_52, given_40, given_3, given_36]
    have cut_18 : (0 - v) ≤ (-1:ℤ) := by
      clear * - cut_18_strict
      omega
    linarith only [cut_16, cut_17, cut_3, cut_18, given_7, given_48, given_0]
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_46]
  · have given_2 := shared_fact_0
    have given_46 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_46, given_2]
  · have given_2 := shared_fact_0
    have given_47 : (g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    linarith only [given_2, given_47]
  · have given_0 := shared_fact_1
    have given_1 := shared_fact_24
    have given_2 := shared_fact_0
    have given_4 := shared_fact_2
    have given_5 := shared_fact_3
    have given_8 := shared_fact_5
    have given_12 := shared_fact_29
    have given_13 := shared_fact_7
    have given_14 := shared_fact_8
    have given_15 := shared_fact_30
    have given_16 := shared_fact_9
    have given_18 := shared_fact_10
    have given_19 := shared_fact_11
    have given_21 := shared_fact_12
    have given_23 := shared_fact_13
    have given_24 := shared_fact_34
    have given_25 := shared_fact_14
    have given_26 := shared_fact_15
    have given_28 := shared_fact_36
    have given_29 := shared_fact_37
    have given_31 := shared_fact_39
    have given_33 := shared_fact_40
    have given_34 := shared_fact_16
    have given_35 := shared_fact_17
    have given_36 := shared_fact_18
    have given_38 := shared_fact_19
    have given_39 := shared_fact_20
    have given_41 := shared_fact_42
    have given_42 := shared_fact_21
    have given_43 := shared_fact_22
    have given_45 : (2*orderH - g1) ≤ (0:ℤ) := by
      clear * - chosen
      omega
    have given_49 := shared_fact_43
    have given_52 := shared_fact_23
    have cut_0_strict : (v) < (1:ℤ) := by
      linarith only [given_8, given_15, given_18, given_31, given_28, given_19, given_49, given_21, given_29, given_45, given_36, given_16, given_52, given_43, given_5, given_39, given_33, given_2, given_41, given_4, given_24, given_12, given_42, given_35, given_38, given_0]
    have cut_0 : (v) ≤ (0:ℤ) := by
      clear * - cut_0_strict
      omega
    have cut_1_strict : (0 - v) < (0:ℤ) := by
      linarith only [given_29, given_34, given_35, given_26, given_25, given_21, given_1, given_28, given_36, given_31, given_43, given_14, given_8, given_18, given_41, given_5, given_4, given_23, given_39, given_2, given_45, given_13, given_52, given_49, given_16, given_19, given_38]
    have cut_1 : (0 - v) ≤ (-1:ℤ) := by
      clear * - cut_1_strict
      omega
    linarith only [cut_1, cut_0]

theorem term_exterior_loss (o g a h m k P loss R th ep pb g1 zz e2 wp Pi zd kap j w fw x v sc cost az orderH charge : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (o ≥ 0))
    (h2 : (h ≥ 0))
    (h3 : (th = (o + (2 * g))))
    (h4 : (m ≥ 0))
    (h5 : (ep = ((m + 1) / 2)))
    (h6 : (k ≥ ((2 * ep) - 0)))
    (h7 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (h8 : ((zz = 0) ∨ (zz = 1)))
    (h9 : ((g1 = 0) ∨ (zd = 0)))
    (h10 : (o = ((2 * e2) + zz)))
    (h11 : (pb = (((max 0 (th - ep - h - 0)) + 1) / 2)))
    (h12 : ((ep > (th - m)) → ((th - m - 0 - a) = (2 * R))))
    (h13 : ((g1 > 0) → (zz = 0)))
    (h14 : (wp ≥ 0))
    (h15 : (P = (e2 + (2 * wp))))
    (h16 : (P ≥ (g - 0 - R - pb)))
    (h17 : (Pi = (max a (max (4 * m) (((2 * m) + a) - h)))))
    (h18 : ((zz + (4 * (R - g1))) ≥ (-Pi)))
    (h19 : (k = (2 * kap)))
    (h20 : (j = (a + (2 * R))))
    (h21 : (fw = (w - o - g)))
    (h22 : (fw = (wp + (R - g1))))
    (h23 : (j ≥ (min kap w)))
    (h24 : (x = (e2 + wp)))
    (h25 : (v = (kap - (2 * x))))
    (h26 : (sc = ((k + R) - g1)))
    (h27 : (cost = (loss - k)))
    (h28 : ((4 * az) = ((zd + (4 * x) + (3 * v)) - sc - zz)))
    (h29 : (charge ≥ 0))
    (h30 : (charge ≥ (g1 - orderH)))
    (h31 : ((g1 ≤ 0) ∨ (g1 ≥ orderH)))
    (h32 : ((g1 ≤ orderH) ∨ (g1 ≥ (2 * orderH))))
    (h33 : (((16 * az) ≤ (5 * orderH)) ∨ ((16 * az) ≥ (6 * orderH))))
    : ((28 * cost) ≤ ((48 * x) + (7 * charge) + 0)) := by
  by_cases branch0 : (ep > (th - m))
  · have premise0 := h12 branch0
    clear h12
    by_cases branch1 : (g1 > 0)
    · have premise1 := h13 branch1
      clear h13
      by_cases branch2 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch2] at h7
        by_cases branch3 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch3] at h11
          by_cases branch4 : ((4 * m) ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch4] at h17
            clear * - branch4 branch3 premise1 premise0 branch0 h29 h27 h24 h16 h15 h11 h10 h7 h6 h5 h3 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch4)] at h17
            by_cases branch5 : (a ≤ (4 * m))
            · rw [max_eq_right branch5] at h17
              by_cases branch6 : (kap ≤ w)
              · rw [min_eq_left branch6] at h23
                clear * - premise1 branch1 premise0 h29 h27 h24 h23 h20 h19 h18 h17 h14 h10 h7 h6 h5 h1 h0
                omega
              · rw [min_eq_right (le_of_not_ge branch6)] at h23
                clear * - premise1 branch1 premise0 h33 h32 h31 h30 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h11 h10 h9 h7 h6 h5 h3 h2 h0
                exact term_exterior_loss_cut_2 o g a h m k P loss R th ep pb g1 zz e2 wp Pi zd kap j w fw x v sc cost az orderH charge premise1 branch1 premise0 h33 h32 h31 h30 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h11 h10 h9 h7 h6 h5 h3 h2 h0
            · rw [max_eq_left (le_of_not_ge branch5)] at h17
              clear * - premise1 branch1 premise0 h29 h27 h24 h18 h17 h14 h10 h7 h6 h5 h1 h0
              omega
        · rw [max_eq_left (le_of_not_ge branch3)] at h11
          by_cases branch7 : ((4 * m) ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch7] at h17
            by_cases branch8 : (a ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch8] at h17
              clear * - branch7 branch3 premise1 branch1 premise0 h18 h17 h5 h4
              omega
            · rw [max_eq_left (le_of_not_ge branch8)] at h17
              clear * - premise1 branch1 premise0 h29 h27 h24 h18 h17 h14 h10 h7 h6 h5 h1 h0
              omega
          · rw [max_eq_left (le_of_not_ge branch7)] at h17
            by_cases branch9 : (a ≤ (4 * m))
            · rw [max_eq_right branch9] at h17
              by_cases branch10 : (kap ≤ w)
              · rw [min_eq_left branch10] at h23
                clear * - premise1 branch1 premise0 h29 h27 h24 h23 h20 h19 h18 h17 h16 h15 h11 h10 h7 h6 h5 h3 h0
                omega
              · rw [min_eq_right (le_of_not_ge branch10)] at h23
                clear * - premise1 premise0 h33 h32 h31 h30 h29 h28 h27 h26 h25 h24 h23 h22 h21 h20 h19 h18 h17 h16 h15 h11 h10 h9 h7 h6 h5 h3 h0
                omega
            · rw [max_eq_left (le_of_not_ge branch9)] at h17
              clear * - premise1 branch1 premise0 h29 h27 h24 h18 h17 h14 h10 h7 h6 h5 h1 h0
              omega
      · rw [max_eq_left (le_of_not_ge branch2)] at h7
        clear * - premise1 h29 h27 h24 h14 h10 h7 h6 h5 h4 h1
        omega
    · clear h13
      by_cases branch11 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch11] at h7
        by_cases branch12 : (0 ≤ (th - ep - h - 0))
        · rw [max_eq_right branch12] at h11
          by_cases branch13 : ((4 * m) ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch13] at h17
            clear * - branch13 branch12 premise0 branch0 h29 h27 h24 h16 h15 h11 h10 h8 h7 h6 h5 h3 h2
            omega
          · rw [max_eq_left (le_of_not_ge branch13)] at h17
            by_cases branch14 : (a ≤ (4 * m))
            · rw [max_eq_right branch14] at h17
              by_cases branch15 : (kap ≤ w)
              · rw [min_eq_left branch15] at h23
                clear * - premise0 branch0 h23 h20 h19 h6
                omega
              · rw [min_eq_right (le_of_not_ge branch15)] at h23
                clear * - branch1 premise0 branch0 h29 h27 h24 h23 h22 h21 h20 h18 h17 h16 h15 h14 h11 h10 h7 h6 h5 h3 h2 h1
                omega
            · rw [max_eq_left (le_of_not_ge branch14)] at h17
              clear * - branch14 branch13 branch12 branch0 h2
              omega
        · rw [max_eq_left (le_of_not_ge branch12)] at h11
          by_cases branch16 : ((4 * m) ≤ (((2 * m) + a) - h))
          · rw [max_eq_right branch16] at h17
            by_cases branch17 : (a ≤ (((2 * m) + a) - h))
            · rw [max_eq_right branch17] at h17
              by_cases branch18 : (kap ≤ w)
              · rw [min_eq_left branch18] at h23
                clear * - premise0 branch0 h23 h20 h19 h6
                omega
              · rw [min_eq_right (le_of_not_ge branch18)] at h23
                clear * - premise0 branch0 h23 h22 h21 h20 h18 h17 h16 h15 h11 h10 h5 h3 h2
                omega
            · rw [max_eq_left (le_of_not_ge branch17)] at h17
              by_cases branch19 : (kap ≤ w)
              · rw [min_eq_left branch19] at h23
                clear * - premise0 branch0 h23 h20 h19 h6
                omega
              · rw [min_eq_right (le_of_not_ge branch19)] at h23
                clear * - premise0 branch0 h23 h22 h21 h20 h18 h17 h16 h15 h11 h10 h5 h4 h3
                omega
          · rw [max_eq_left (le_of_not_ge branch16)] at h17
            by_cases branch20 : (a ≤ (4 * m))
            · rw [max_eq_right branch20] at h17
              by_cases branch21 : (kap ≤ w)
              · rw [min_eq_left branch21] at h23
                clear * - premise0 branch0 h23 h20 h19 h6
                omega
              · rw [min_eq_right (le_of_not_ge branch21)] at h23
                clear * - branch1 premise0 branch0 h29 h27 h24 h23 h22 h21 h20 h18 h17 h16 h15 h14 h11 h10 h7 h6 h5 h3 h1
                omega
            · rw [max_eq_left (le_of_not_ge branch20)] at h17
              by_cases branch22 : (kap ≤ w)
              · rw [min_eq_left branch22] at h23
                clear * - premise0 branch0 h23 h20 h19 h6
                omega
              · rw [min_eq_right (le_of_not_ge branch22)] at h23
                clear * - premise0 branch0 h23 h22 h21 h20 h18 h17 h16 h15 h11 h10 h5 h4 h3
                omega
      · rw [max_eq_left (le_of_not_ge branch11)] at h7
        clear * - branch11 branch0 h5 h4
        omega
  · clear h12
    by_cases branch23 : (g1 > 0)
    · have premise23 := h13 branch23
      clear h13
      by_cases branch24 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch24] at h7
        clear * - premise23 branch0 h29 h27 h24 h14 h10 h7 h6 h5 h4 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch24)] at h7
        clear * - premise23 h29 h27 h24 h14 h10 h7 h6 h5 h4 h1
        omega
    · clear h13
      by_cases branch25 : (0 ≤ ((2 * m) - th))
      · rw [max_eq_right branch25] at h7
        clear * - branch0 h29 h27 h24 h14 h10 h8 h7 h6 h5 h4 h1
        omega
      · rw [max_eq_left (le_of_not_ge branch25)] at h7
        clear * - h29 h27 h24 h14 h10 h8 h7 h6 h5 h4 h1
        omega


end B6407TerminalOrderArithmetic
