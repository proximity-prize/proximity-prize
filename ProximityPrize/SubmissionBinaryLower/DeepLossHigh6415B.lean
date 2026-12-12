import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_high_leaf22 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : m ≤ 2 * th)
    (h11 : 0 ≤ o)
    (h12 : th - m - a = 2 * R)
    (h13 : 2 * m ≤ th)
    (h14 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ a + m - th + 2*R := by clear * - h12; omega
  have u20 : 0 ≤ -2*m + th := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 63))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 63)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 63)))))]


theorem loss_high_leaf23 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -pb := by clear * - h12; omega
  have u19 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 84))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 42))))))]


theorem loss_high_leaf24 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : th - m - a = 2 * R)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 0 ≤ o := by clear * - h13; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ a + m - th + 2*R := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_high_leaf25 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = 0)
    (h10 : zz = 0)
    (h11 : m ≤ 2 * th)
    (h12 : 0 ≤ o)
    (h13 : th - m - a = 2 * R)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ -g1 := by clear * - h9; omega
  have u16 : 0 ≤ -zz := by clear * - h10; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ a + m - th + 2*R := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u26 : 0 ≤ zd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 11)) u24)))) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)))]


theorem loss_high_leaf26 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ a + m - th + 2*R := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21)))))) u25)]


theorem loss_high_leaf27 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 84))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 63)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42)))]


theorem loss_high_leaf28 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u23 : 0 ≤ -o - 2*g + th := by clear * - h15; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v25r : -1 ≤ 2*(-g + th - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u9 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u15))]
  have v25 : 0 ≤ -g + th - pb := by clear * - v25r; omega
  have u19 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u13 : 0 ≤ zz := by clear * - h8; omega
  have v24r : -1 ≤ 2*(-g + th + ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))]
  have v24 : 0 ≤ -g + th + ep - pb := by clear * - v24r; omega
  have v26r : 1 ≤ 4*(h + o + wp - e2 + 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 4))))]
  have v26 : 1 ≤ h + o + wp - e2 + 2*ep := by clear * - v26r; omega
  have v27r : 3 ≤ 4*(h + o + g + wp - th + 2*ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 4))))]
  have v27 : 1 ≤ h + o + g + wp - th + 2*ep + pb := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 2)))))]


theorem loss_high_leaf29 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ m)
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_high_leaf30 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : a = 0)
    (h1 : 2 * ep - m = 0)
    (h2 : zz = 1)
    (h3 : th - m - a = 2 * R)
    (h4 : o = 2 * e2 + zz)
    (h5 : th = o + 2 * g) : False := by
  have u1 : 0 ≤ a := by clear * - h0; omega
  have u3 : 0 ≤ -m + 2*ep := by clear * - h1; omega
  have u4 : -1 ≤ -zz := by clear * - h2; omega
  have u7 : 0 ≤ -a - m + th - 2*R := by clear * - h3; omega
  have u9 : 0 ≤ o - zz - 2*e2 := by clear * - h4; omega
  have u10 : 0 ≤ o + 2*g - th := by clear * - h5; omega
  have u6 : 0 ≤ a + m - th + 2*R := by clear * - h3; omega
  have u8 : 0 ≤ -o + zz + 2*e2 := by clear * - h4; omega
  have u11 : 0 ≤ -o - 2*g + th := by clear * - h5; omega
  have u2 : 0 ≤ m - 2*ep := by clear * - h1; omega
  have u0 : 0 ≤ -a := by clear * - h0; omega
  have u5 : 1 ≤ zz := by clear * - h2; omega
  have v12r : 1 ≤ 2*(-o - g + m + zz + e2 + R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u6 u8) (add_le_add u11 u2)) (add_le_add u0 u5))]
  have v12 : 1 ≤ -o - g + m + zz + e2 + R - ep := by clear * - v12r; omega
  linarith only [(add_le_add (add_le_add (add_le_add u1 u3) (add_le_add u4 u7)) (add_le_add (add_le_add u9 u10) (mul_le_mul_of_nonneg_left v12 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_high_leaf31 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : a = 0)
    (h1 : 2 * ep - m = 0)
    (h2 : zz = 1)
    (h3 : th - m - a = 2 * R)
    (h4 : o = 2 * e2 + zz)
    (h5 : th = o + 2 * g) : False := by
  have u1 : 0 ≤ a := by clear * - h0; omega
  have u3 : 0 ≤ -m + 2*ep := by clear * - h1; omega
  have u4 : -1 ≤ -zz := by clear * - h2; omega
  have u7 : 0 ≤ -a - m + th - 2*R := by clear * - h3; omega
  have u9 : 0 ≤ o - zz - 2*e2 := by clear * - h4; omega
  have u10 : 0 ≤ o + 2*g - th := by clear * - h5; omega
  have u6 : 0 ≤ a + m - th + 2*R := by clear * - h3; omega
  have u8 : 0 ≤ -o + zz + 2*e2 := by clear * - h4; omega
  have u11 : 0 ≤ -o - 2*g + th := by clear * - h5; omega
  have u2 : 0 ≤ m - 2*ep := by clear * - h1; omega
  have u0 : 0 ≤ -a := by clear * - h0; omega
  have u5 : 1 ≤ zz := by clear * - h2; omega
  have v12r : 1 ≤ 2*(-o - g + m + zz + e2 + R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u6 u8) (add_le_add u11 u2)) (add_le_add u0 u5))]
  have v12 : 1 ≤ -o - g + m + zz + e2 + R - ep := by clear * - v12r; omega
  linarith only [(add_le_add (add_le_add (add_le_add u1 u3) (add_le_add u4 u7)) (add_le_add (add_le_add u9 u10) (mul_le_mul_of_nonneg_left v12 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_high_leaf32 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : a = 0)
    (h1 : 2 * ep - m = 1)
    (h2 : zz = 0)
    (h3 : th - m - a = 2 * R)
    (h4 : o = 2 * e2 + zz)
    (h5 : th = o + 2 * g) : False := by
  have u1 : 0 ≤ a := by clear * - h0; omega
  have u3 : 1 ≤ -m + 2*ep := by clear * - h1; omega
  have u4 : 0 ≤ -zz := by clear * - h2; omega
  have u7 : 0 ≤ -a - m + th - 2*R := by clear * - h3; omega
  have u9 : 0 ≤ o - zz - 2*e2 := by clear * - h4; omega
  have u10 : 0 ≤ o + 2*g - th := by clear * - h5; omega
  have u6 : 0 ≤ a + m - th + 2*R := by clear * - h3; omega
  have u8 : 0 ≤ -o + zz + 2*e2 := by clear * - h4; omega
  have u11 : 0 ≤ -o - 2*g + th := by clear * - h5; omega
  have u2 : -1 ≤ m - 2*ep := by clear * - h1; omega
  have u0 : 0 ≤ -a := by clear * - h0; omega
  have u5 : 0 ≤ zz := by clear * - h2; omega
  have v12r : -1 ≤ 2*(-o - g + m + zz + e2 + R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u6 u8) (add_le_add u11 u2)) (add_le_add u0 u5))]
  have v12 : 0 ≤ -o - g + m + zz + e2 + R - ep := by clear * - v12r; omega
  linarith only [(add_le_add (add_le_add (add_le_add u1 u3) (add_le_add u4 u7)) (add_le_add (add_le_add u9 u10) (mul_le_mul_of_nonneg_left v12 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_high_leaf33 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : a = 0)
    (h6 : 0 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep ≤ k)
    (h10 : 2 * ep - m = 1)
    (h11 : g1 = H)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have h0i : 3*k+42*x+6*chg+0+1 ≤ 14*(g1-R) := by omega
  by_cases b1 : sc ≤ (1 : ℤ)
  · by_cases b2 : Vv ≤ (0 : ℤ)
    · by_cases b3 : Vv ≤ (-1 : ℤ)
      · linarith only [b3, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h1, h0i]
      · have b3a : (0 : ℤ) ≤ Vv := by omega
        by_cases b4 : chg ≤ (0 : ℤ)
        · by_cases b5 : sc ≤ (0 : ℤ)
          · linarith only [b3a, h20, b5, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h5, h4, h3, h2, h1]
          · have b5a : (1 : ℤ) ≤ sc := by omega
            by_cases b6 : zd ≤ (0 : ℤ)
            · by_cases b7 : az ≤ (7 : ℤ)
              · by_cases b8 : g1 ≤ (22 : ℤ)
                · linarith only [b5a, h20, h19, h14, b8, h12, h10, b6, b2, h9, h8, h7, h6, h5, h4, h3, h1, h0i]
                · have b8a : (23 : ℤ) ≤ g1 := by omega
                  linarith only [h18, h16, h15, b3a, b1, h14, h21, h13, h12, h20, h8, h7, b7, h5, h19, h4, h3, b8a, h1]
              · have b7a : (8 : ℤ) ≤ az := by omega
                linarith only [b7a, h18, h17, h16, h15, h14, h13, h12, h11, h8, h7, h20, b3a, h5, h4, h3, h19, h1, b1, h21]
            · have b6a : (1 : ℤ) ≤ zd := by omega
              linarith only [h19, h18, h17, h16, h15, h14, h13, h12, h11, b5a, h8, h7, h6, h5, h4, h3, h20, b2, b6a, h1, h0i]
        · have b4a : (1 : ℤ) ≤ chg := by omega
          linarith only [h20, h19, b2, h18, h21, h17, h16, h15, h14, h13, h12, h11, b4a, h10, h9, h8, h7, h5, h4, h3, h1, h0i]
    · have b2a : (1 : ℤ) ≤ Vv := by omega
      linarith only [h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h8, h7, h6, h5, b2a, h4, h3, h2, h1, h0i]
  · have b1a : (2 : ℤ) ≤ sc := by omega
    linarith only [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h8, h7, h6, h5, h4, h3, h2, b1a, h1, h0i, h21]

theorem loss_high_leaf34 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : a = 0)
    (h6 : 0 ≤ chg)
    (h7 : wp = g1 + yd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep ≤ k)
    (h10 : 2 * ep - m = 1)
    (h11 : g1 = H)
    (h12 : zz = 1)
    (h13 : m ≤ 2 * th)
    (h14 : 0 ≤ o)
    (h15 : th - m - a = 2 * R)
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : o = 2 * e2 + zz)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ -a := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ -g1 - yd + wp := by clear * - h7; omega
  have u13 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*ep := by clear * - h9; omega
  have u17 : 1 ≤ -m + 2*ep := by clear * - h10; omega
  have u19 : 0 ≤ g1 - H := by clear * - h11; omega
  have u20 : -1 ≤ -zz := by clear * - h12; omega
  have u22 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u23 : 0 ≤ o := by clear * - h14; omega
  have u24 : 0 ≤ a + m - th + 2*R := by clear * - h15; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  have u32 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 159)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 244))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 164)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 4)) u28) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 244)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 4))))]


theorem loss_high_leaf35 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : a = 0)
    (h6 : 0 ≤ chg)
    (h7 : g + zd = g1 + yd)
    (h8 : g + zd ≤ wp)
    (h9 : k = 2 * kr)
    (h10 : 2 * ep ≤ k)
    (h11 : 2 * ep - m = 1)
    (h12 : g1 = H)
    (h13 : zz = 1)
    (h14 : m ≤ 2 * th)
    (h15 : 0 ≤ o)
    (h16 : th - m - a = 2 * R)
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : o = 2 * e2 + zz)
    (h20 : 0 ≤ yd)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ -a := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ g - g1 - yd + zd := by clear * - h7; omega
  have u13 : 0 ≤ -g - zd + wp := by clear * - h8; omega
  have u14 : 0 ≤ -k + 2*kr := by clear * - h9; omega
  have u16 : 0 ≤ k - 2*ep := by clear * - h10; omega
  have u18 : 1 ≤ -m + 2*ep := by clear * - h11; omega
  have u20 : 0 ≤ g1 - H := by clear * - h12; omega
  have u21 : -1 ≤ -zz := by clear * - h13; omega
  have u23 : 0 ≤ -m + 2*th := by clear * - h14; omega
  have u24 : 0 ≤ o := by clear * - h15; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u28 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u29 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  have u33 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 159)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 244))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 244)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 122)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u29 (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 244)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 4)))))]


theorem loss_high_leaf36 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : a = 0)
    (h6 : g1 - H ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : th - m - a = 2 * R)
    (h12 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h13 : 0 ≤ a + zz + 4 * sc)
    (h14 : 16 * az ≤ 5 * H)
    (h15 : th ≤ 2 * m)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u9 : 0 ≤ a := by clear * - h5; omega
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u13 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u15 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ -a - m + th - 2*R := by clear * - h11; omega
  have u21 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h12; omega
  have u22 : 0 ≤ a + zz + 4*sc := by clear * - h13; omega
  have u23 : 0 ≤ 5*H - 16*az := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 164))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 313)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 636)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 1140)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 132)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 164))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 570)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 460))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 526)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 164)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 380)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 95)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 82)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 82))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 544))))]


theorem loss_high_leaf37 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : a = 0)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : 0 ≤ g1)
    (h11 : 2 * H ≤ g1)
    (h12 : zz = 1)
    (h13 : m ≤ 2 * th)
    (h14 : 0 ≤ o)
    (h15 : th - m - a = 2 * R)
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : o = 2 * e2 + zz)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u7 : 0 ≤ -a := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h5; omega
  have u11 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u17 : 0 ≤ g1 := by clear * - h10; omega
  have u18 : 0 ≤ g1 - 2*H := by clear * - h11; omega
  have u19 : -1 ≤ -zz := by clear * - h12; omega
  have u23 : 0 ≤ a + m - th + 2*R := by clear * - h15; omega
  have u26 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u27 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u25 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have v32r : 12 ≤ 61*(-a + g1 + zd - 2*m - zz + 2*th + 2*k - kr - x - sc + ep + 3*H - 17*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 1914))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 640)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 544)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 1936)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 1680))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 1857)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 1680))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 1312)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 704))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 1312)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 1408)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 1312))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 1183)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 1920))))))]
  have v32 : 1 ≤ -a + g1 + zd - 2*m - zz + 2*th + 2*k - kr - x - sc + ep + 3*H - 17*az := by clear * - v32r; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have v33r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u28 u22) u19)]
  have v33 : 0 ≤ e2 := by clear * - v33r; omega
  have v34r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u16 u21)]
  have v34 : 1 ≤ -m + th + ep := by clear * - v34r; omega
  have v35r : 49 ≤ 61*(-a + 14*g1 + zd - m - zz + th - 2*k - 15*R - 39*x + 2*Vv - sc - ep - 5*chg - 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 1936)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 1312)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 1408)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 272))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 95)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 272))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 640)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 1248))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 1856)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 640)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 544)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 640))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 769)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 32))))))]
  have v35 : 1 ≤ -a + 14*g1 + zd - m - zz + th - 2*k - 15*R - 39*x + 2*Vv - sc - ep - 5*chg - 3*az := by clear * - v35r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3796)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 202)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 586)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 470)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3796))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 246))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2467)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 694)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 130)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 3796))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 14)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 3796)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 572))) (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 94))))]


theorem loss_high_leaf38 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : g1 - H ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : 0 ≤ g1)
    (h11 : 2 * H ≤ g1)
    (h12 : zz = 1)
    (h13 : 0 ≤ m)
    (h14 : 0 ≤ o)
    (h15 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h16 : 16 * az ≤ 5 * H)
    (h17 : o = 2 * e2 + zz)
    (h18 : 0 ≤ yd)
    (h19 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u13 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u16 : 0 ≤ g1 := by clear * - h10; omega
  have u17 : 0 ≤ g1 - 2*H := by clear * - h11; omega
  have u18 : -1 ≤ -zz := by clear * - h12; omega
  have u23 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h15; omega
  have u24 : 0 ≤ 5*H - 16*az := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ yd := by clear * - h18; omega
  have u28 : 0 ≤ zd := by clear * - h19; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u19 : 1 ≤ zz := by clear * - h12; omega
  have v30r : 1 ≤ 2*(o - e2) := by linarith only [(add_le_add (add_le_add u26 u21) u19)]
  have v30 : 1 ≤ o - e2 := by clear * - v30r; omega
  have u15 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u20 : 0 ≤ m := by clear * - h13; omega
  have v31r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u15 u20)]
  have v31 : 1 ≤ ep := by clear * - v31r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v32r : 17 ≤ 14*(13*g1 - 2*k - 13*R - 39*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 11)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))))]
  have v32 : 2 ≤ 13*g1 - 2*k - 13*R - 39*x - ep - 5*chg := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 104))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 312)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 104))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 68))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 59)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 85))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 104))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 104)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 144))) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 8))))]


theorem loss_high_leaf39 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : a = 0)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ o)
    (h10 : fw = wp + (R - g1))
    (h11 : 0 ≤ a + zz + 4 * sc)
    (h12 : loss ≤ 0)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -a := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ o := by clear * - h9; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u18 : 0 ≤ a + zz + 4*sc := by clear * - h11; omega
  have u19 : 0 ≤ -loss := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 53)))))]


theorem loss_high_leaf40 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : a = 0)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ o)
    (h10 : fw = wp + (R - g1))
    (h11 : 0 ≤ a + zz + 4 * sc)
    (h12 : loss ≤ 0)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -a := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u9 : 0 ≤ P - 2*wp - e2 := by clear * - h5; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u15 : 0 ≤ o := by clear * - h9; omega
  have v23r : -3 ≤ 4*(P - wp + e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v23 : 0 ≤ P - wp + e2 := by clear * - v23r; omega
  have u18 : 0 ≤ a + zz + 4*sc := by clear * - h11; omega
  have u7 : 0 ≤ a := by clear * - h4; omega
  have v25r : -3 ≤ 4*(a + 3*sc) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) u7) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)))]
  have v25 : 0 ≤ a + 3*sc := by clear * - v25r; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u19 : 0 ≤ -loss := by clear * - h12; omega
  have v27r : -1 ≤ 2*(-o + e2 - loss - fw) := by linarith only [(add_le_add (add_le_add u13 u20) (add_le_add u19 u11))]
  have v27 : 0 ≤ -o + e2 - loss - fw := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 33))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 33)))))]


theorem loss_high_leaf41 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : a = 0)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ o)
    (h10 : fw = wp + (R - g1))
    (h11 : 0 ≤ a + zz + 4 * sc)
    (h12 : loss ≤ 0)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -a := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u9 : 0 ≤ P - 2*wp - e2 := by clear * - h5; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u15 : 0 ≤ o := by clear * - h9; omega
  have v23r : -3 ≤ 4*(P - wp + e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v23 : 0 ≤ P - wp + e2 := by clear * - v23r; omega
  have u18 : 0 ≤ a + zz + 4*sc := by clear * - h11; omega
  have u7 : 0 ≤ a := by clear * - h4; omega
  have v25r : -3 ≤ 4*(a + 3*sc) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) u7) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)))]
  have v25 : 0 ≤ a + 3*sc := by clear * - v25r; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u19 : 0 ≤ -loss := by clear * - h12; omega
  have v27r : -1 ≤ 2*(-o + e2 - loss - fw) := by linarith only [(add_le_add (add_le_add u13 u20) (add_le_add u19 u11))]
  have v27 : 0 ≤ -o + e2 - loss - fw := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 33))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 33)))))]


theorem loss_high_leaf42 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - m = 0)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : ep ≤ th - m)
    (h13 : fw = wp + (R - g1))
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 6 * H ≤ 16 * az)
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u20 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u23 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h14; omega
  have u25 : 0 ≤ -3*H + 8*az := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 216))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 112)))))]


theorem loss_high_leaf43 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 0)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = H)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ o)
    (h12 : ep ≤ th - m)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g1 - H := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 56)) u4)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 13)) u20) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 13)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 58))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
