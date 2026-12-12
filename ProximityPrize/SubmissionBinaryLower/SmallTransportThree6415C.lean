import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_three_leaf44 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g1 = 0)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : m ≤ 2 * th)
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : pb = 0)
    (h12 : fw = wp + (R - g1))
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ wp)
    (h16 : th = o + 2 * g) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 := by clear * - h5; omega
  have u10 : 0 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u14 : 0 ≤ -m + 2*th := by clear * - h8; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u16 : 0 ≤ o := by clear * - h10; omega
  have u17 : 0 ≤ -pb := by clear * - h11; omega
  have u20 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ wp := by clear * - h15; omega
  have u25 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)))]


theorem small_three_leaf45 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : a = 1)
    (h1 : 2 * ep - m = 1)
    (h2 : zz = 1)
    (h3 : th - m - a = 2 * R)
    (h4 : o = 2 * e2 + zz)
    (h5 : th = o + 2 * g) : False := by
  have u1 : 1 ≤ a := by clear * - h0; omega
  have u3 : 1 ≤ -m + 2*ep := by clear * - h1; omega
  have u4 : -1 ≤ -zz := by clear * - h2; omega
  have u7 : 0 ≤ -a - m + th - 2*R := by clear * - h3; omega
  have u9 : 0 ≤ o - zz - 2*e2 := by clear * - h4; omega
  have u10 : 0 ≤ o + 2*g - th := by clear * - h5; omega
  have u6 : 0 ≤ a + m - th + 2*R := by clear * - h3; omega
  have u8 : 0 ≤ -o + zz + 2*e2 := by clear * - h4; omega
  have u11 : 0 ≤ -o - 2*g + th := by clear * - h5; omega
  have u2 : -1 ≤ m - 2*ep := by clear * - h1; omega
  have u0 : -1 ≤ -a := by clear * - h0; omega
  have u5 : 1 ≤ zz := by clear * - h2; omega
  have v12r : -1 ≤ 2*(-o - g + m + zz + e2 + R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u6 u8) (add_le_add u11 u2)) (add_le_add u0 u5))]
  have v12 : 0 ≤ -o - g + m + zz + e2 + R - ep := by clear * - v12r; omega
  linarith only [(add_le_add (add_le_add (add_le_add u1 u3) (add_le_add u4 u7)) (add_le_add (add_le_add u9 u10) (mul_le_mul_of_nonneg_left v12 (by decide : (0 : ℤ) ≤ 2))))]


theorem small_three_leaf46 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : a = 1)
    (h1 : 2 * ep - m = 1)
    (h2 : zz = 1)
    (h3 : th - m - a = 2 * R)
    (h4 : o = 2 * e2 + zz)
    (h5 : th = o + 2 * g) : False := by
  have u1 : 1 ≤ a := by clear * - h0; omega
  have u3 : 1 ≤ -m + 2*ep := by clear * - h1; omega
  have u4 : -1 ≤ -zz := by clear * - h2; omega
  have u7 : 0 ≤ -a - m + th - 2*R := by clear * - h3; omega
  have u9 : 0 ≤ o - zz - 2*e2 := by clear * - h4; omega
  have u10 : 0 ≤ o + 2*g - th := by clear * - h5; omega
  have u6 : 0 ≤ a + m - th + 2*R := by clear * - h3; omega
  have u8 : 0 ≤ -o + zz + 2*e2 := by clear * - h4; omega
  have u11 : 0 ≤ -o - 2*g + th := by clear * - h5; omega
  have u2 : -1 ≤ m - 2*ep := by clear * - h1; omega
  have u0 : -1 ≤ -a := by clear * - h0; omega
  have u5 : 1 ≤ zz := by clear * - h2; omega
  have v12r : -1 ≤ 2*(-o - g + m + zz + e2 + R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u6 u8) (add_le_add u11 u2)) (add_le_add u0 u5))]
  have v12 : 0 ≤ -o - g + m + zz + e2 + R - ep := by clear * - v12r; omega
  linarith only [(add_le_add (add_le_add (add_le_add u1 u3) (add_le_add u4 u7)) (add_le_add (add_le_add u9 u10) (mul_le_mul_of_nonneg_left v12 (by decide : (0 : ℤ) ≤ 2))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
