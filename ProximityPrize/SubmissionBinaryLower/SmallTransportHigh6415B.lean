import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_high_leaf22 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : a = 0)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -a := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -g1 := by clear * - h8; omega
  have u16 : 0 ≤ zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u30 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))))]


theorem small_high_leaf23 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : a = 0)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -a := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -g1 := by clear * - h8; omega
  have u15 : 0 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u30 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u16 : 0 ≤ zz := by clear * - h9; omega
  have v33r : 1 ≤ 24*(o - 2*e2 - k + loss - x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 16)))))]
  have v33 : 1 ≤ o - 2*e2 - k + loss - x + sc := by clear * - v33r; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have v34r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u23 u22)]
  have v34 : 0 ≤ -h + th - ep - pb := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) u6)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) u12) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u25 (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 3)) u31)))) (add_le_add (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 2))))]


theorem small_high_leaf24 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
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


theorem small_high_leaf25 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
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


theorem small_high_leaf26 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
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


theorem small_high_leaf27 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : 0 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : g1 = 8)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : th - m - a = 2 * R)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2 * m - th)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u10 : -8 ≤ -g1 := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h7; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u17 : 0 ≤ a + m - th + 2*R := by clear * - h10; omega
  have u20 : 0 ≤ g1 - wp - R + fw := by clear * - h11; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u26 : 0 ≤ zd := by clear * - h15; omega
  have u18 : 0 ≤ -a - m + th - 2*R := by clear * - h10; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h12; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u13 : 1 ≤ zz := by clear * - h7; omega
  have u11 : 8 ≤ g1 := by clear * - h6; omega
  have v29r : 1307 ≤ 200*(-a - g1 + m + zz + e2 - 23*k + 24*loss + R + fw - 39*x + 23*sc - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 199)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 180)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 180)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 176))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 160))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 195)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 160))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 132)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 136))))]
  have v29 : 7 ≤ -a - g1 + m + zz + e2 - 23*k + 24*loss + R + fw - 39*x + 23*sc - 4*chg := by clear * - v29r; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have v28r : 1 ≤ 2*(-a + zz + e2 + th - R + fw) := by linarith only [(add_le_add (add_le_add (add_le_add u18 u22) (add_le_add u15 u21)) (add_le_add (add_le_add u16 u5) u13))]
  have v28 : 1 ≤ -a + zz + e2 + th - R + fw := by clear * - v28r; omega
  have v30r : -1145 ≤ 199*(-2*a - o - g1 + e2 + th - loss - 2*R - fw) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v29 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 175))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 87)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 39))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 111))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 111)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 175)))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 136))))]
  have v30 : -5 ≤ -2*a - o - g1 + e2 + th - loss - 2*R - fw := by clear * - v30r; omega
  have u25 : 0 ≤ -o - 2*g + th := by clear * - h14; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have v27r : 693 ≤ 200*(-a - m + zz + 2*th - R) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 132))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 180)))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64))))]
  have v27 : 4 ≤ -a - m + zz + 2*th - R := by clear * - v27r; omega
  have u6 : 0 ≤ a := by clear * - h3; omega
  have v32r : 1337 ≤ 400*(-a - o - g - m - e2 + 2*th - loss - 2*R - 2*fw) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 200)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 224)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 288)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 176)))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 152)))))]
  have v32 : 4 ≤ -a - o - g - m - e2 + 2*th - loss - 2*R - 2*fw := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 52))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 76))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 64))))))]


theorem small_high_leaf28 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : g1 = 8)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h5; omega
  have u11 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u13 : 8 ≤ g1 := by clear * - h7; omega
  have u14 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ o := by clear * - h12; omega
  have u21 : 0 ≤ -pb := by clear * - h13; omega
  have u23 : 0 ≤ a + m - th + 2*R := by clear * - h14; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u31 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 64))))]


theorem small_high_leaf29 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 8)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 8 ≤ g1 := by clear * - h7; omega
  have u14 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 92))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 92)))))]


theorem small_high_leaf30 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = 8)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h5; omega
  have u11 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u13 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u15 : 8 ≤ g1 := by clear * - h8; omega
  have u16 : -1 ≤ -zz := by clear * - h9; omega
  have u18 : 0 ≤ h := by clear * - h10; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u22 : 0 ≤ o := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u29 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u32 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u34 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 64))))]


theorem small_high_leaf31 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : g1 = 8)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : m ≤ 2 * th)
    (h11 : 0 ≤ o)
    (h12 : th - m - a = 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd)
    (h17 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 8 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ a + m - th + 2*R := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u25 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u27 : 0 ≤ yd := by clear * - h16; omega
  have u28 : 0 ≤ zd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 24))))]


theorem small_high_leaf32 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u28 : 0 ≤ zd := by clear * - h17; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have v30r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u11 u17)]
  have v30 : 1 ≤ -m + th + ep := by clear * - v30r; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u20 : 0 ≤ pb := by clear * - h12; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v31r : -225 ≤ 184*(o - g1 + 2*wp - 24*k + 24*loss + R - 40*x + 24*sc + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 120))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 179))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 88)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40))) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 59)))))]
  have v31 : -1 ≤ o - g1 + 2*wp - 24*k + 24*loss + R - 40*x + 24*sc + pb - 4*chg := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 38))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 122)))))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2))))]


theorem small_high_leaf33 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 16 ≤ g1)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : th - m - a = 2 * R)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2 * m - th)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u17 : 0 ≤ -a - m + th - 2*R := by clear * - h10; omega
  have u19 : 0 ≤ g1 - wp - R + fw := by clear * - h11; omega
  have u20 : 0 ≤ 2*m - th - loss := by clear * - h12; omega
  have u22 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u25 : 0 ≤ zd := by clear * - h15; omega
  have u16 : 0 ≤ a + m - th + 2*R := by clear * - h10; omega
  have u24 : 0 ≤ -o - 2*g + th := by clear * - h14; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u6 : 0 ≤ a := by clear * - h3; omega
  have u10 : 16 ≤ g1 := by clear * - h6; omega
  have v26r : 1361 ≤ 136*(a - 2*g + g1 + 2*wp + m - zz - k - x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 112))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 88)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 112))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 93)))))]
  have v26 : 11 ≤ a - 2*g + g1 + 2*wp + m - zz - k - x + sc := by clear * - v26r; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u8 : 0 ≤ g + zd - wp := by clear * - h5; omega
  have u12 : 1 ≤ zz := by clear * - h7; omega
  have v29r : 25 ≤ 4*(2*a - o - g + zd + m + zz + e2 + 2*R) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3)) u24)) (add_le_add (add_le_add u15 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2))))]
  have v29 : 7 ≤ 2*a - o - g + zd + m + zz + e2 + 2*R := by clear * - v29r; omega
  have v30r : 1 ≤ 2*(a - o - g + zz + e2 + th + R) := by linarith only [(add_le_add (add_le_add (add_le_add u16 u21) (add_le_add u24 u15)) (add_le_add u12 u6))]
  have v30 : 1 ≤ a - o - g + zz + e2 + th + R := by clear * - v30r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 138))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 29))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 119)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 86))))))]


theorem small_high_leaf34 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : 16 ≤ g1)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : pb = 0)
    (h12 : th - m - a = 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ a := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u10 : 16 ≤ g1 := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ -pb := by clear * - h11; omega
  have u20 : 0 ≤ -a - m + th - 2*R := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u12 : 1 ≤ zz := by clear * - h7; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have v29r : 1 ≤ 2*(-a + o - e2 + th - R + fw) := by linarith only [(add_le_add (add_le_add (add_le_add u20 u25) (add_le_add u14 u23)) (add_le_add (add_le_add u15 u12) u5))]
  have v29 : 1 ≤ -a + o - e2 + th - R + fw := by clear * - v29r; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v30r : 151 ≤ 40*(-a + o - g1 + wp + m - 24*k + 24*loss + fw - 40*x + 24*sc - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 199)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 180)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 195))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 132))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 131))))]
  have v30 : 4 ≤ -a + o - g1 + wp + m - 24*k + 24*loss + fw - 40*x + 24*sc - 4*chg := by clear * - v30r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 480)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 288))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 260)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 398)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 239))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 398)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 398))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 328)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 49)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 110))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 199)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 138)))))) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 12)))]


theorem small_high_leaf35 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 92))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 66))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 92)))))]


theorem small_high_leaf36 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 1)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u11 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u13 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 16 ≤ g1 := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u33 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 64))))]


theorem small_high_leaf37 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 0)
    (h4 : g1 - 8 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : m ≤ 2 * th)
    (h11 : 0 ≤ o)
    (h12 : th - m - a = 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd)
    (h17 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -a := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 16 ≤ g1 := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ a + m - th + 2*R := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u26 : 0 ≤ yd := by clear * - h16; omega
  have u27 : 0 ≤ zd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 45))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 24))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
