import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exterior_leaf44 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u5 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u15 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u16 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_exterior_leaf45 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u5 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : -1 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u15 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u16 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_exterior_leaf46 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u5 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u15 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u16 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_exterior_leaf47 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u5 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u15 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u16 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_exterior_leaf48 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : 2 * ep ≤ k)
    (h4 : 2 * ep - m = 1)
    (h5 : zz = 0)
    (h6 : loss = -(o + 2 * fw))
    (h7 : 0 ≤ m)
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz)
    (h12 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ k - 2*ep := by clear * - h3; omega
  have u6 : 1 ≤ -m + 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ -zz := by clear * - h5; omega
  have u10 : 0 ≤ o + loss + 2*fw := by clear * - h6; omega
  have u11 : 0 ≤ m := by clear * - h7; omega
  have u12 : 0 ≤ o := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u15 : 0 ≤ -loss := by clear * - h10; omega
  have u16 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u18 : 0 ≤ wp := by clear * - h12; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)))) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exterior_leaf49 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : a + h = 2 * o + yy)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ m)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 0)
    (h15 : o = 2 * e2 + zz)
    (h16 : yy = 0) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u7 : 0 ≤ chg := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ -yy := by clear * - h16; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u21 : 0 ≤ -loss := by clear * - h14; omega
  have u14 : 1 ≤ zz := by clear * - h9; omega
  have v27r : 1 ≤ 2*(-e2 - loss - fw) := by linarith only [(add_le_add (add_le_add u16 u23) (add_le_add u21 u14))]
  have v27 : 1 ≤ -e2 - loss - fw := by clear * - v27r; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u18 : 0 ≤ m := by clear * - h12; omega
  have v28r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u10 u18)]
  have v28 : 1 ≤ ep := by clear * - v28r; omega
  have u12 : 0 ≤ a + h - 2*o - yy := by clear * - h8; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u25 : 0 ≤ yy := by clear * - h16; omega
  have u4 : 0 ≤ a := by clear * - h3; omega
  have u15 : 0 ≤ h := by clear * - h10; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have v29r : 3 ≤ 4*(a + h - o + wp - e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add u4 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6))) (add_le_add u15 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)))))]
  have v29 : 1 ≤ a + h - o + wp - e2 := by clear * - v29r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exterior_leaf50 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : a + h = 2 * o + yy)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ m)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 0)
    (h15 : o = 2 * e2 + zz)
    (h16 : yy = 1) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u7 : 0 ≤ chg := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : -1 ≤ -yy := by clear * - h16; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u21 : 0 ≤ -loss := by clear * - h14; omega
  have u14 : 1 ≤ zz := by clear * - h9; omega
  have v27r : 1 ≤ 2*(-e2 - loss - fw) := by linarith only [(add_le_add (add_le_add u16 u23) (add_le_add u21 u14))]
  have v27 : 1 ≤ -e2 - loss - fw := by clear * - v27r; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u18 : 0 ≤ m := by clear * - h12; omega
  have v28r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u10 u18)]
  have v28 : 1 ≤ ep := by clear * - v28r; omega
  have u12 : 0 ≤ a + h - 2*o - yy := by clear * - h8; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u25 : 1 ≤ yy := by clear * - h16; omega
  have u4 : 0 ≤ a := by clear * - h3; omega
  have u15 : 0 ≤ h := by clear * - h10; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have v29r : 13 ≤ 8*(a + h - o + wp - e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add u4 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6))) (add_le_add u15 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)))))]
  have v29 : 2 ≤ a + h - o + wp - e2 := by clear * - v29r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exterior_leaf51 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : 0 ≤ o)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 0)
    (h15 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : 0 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u16 : 0 ≤ m := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u20 : 0 ≤ -loss := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_exterior_leaf52 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : g1 = 0)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u20 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u22 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ wp := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 69))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 69)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 15))))]


theorem loss_exterior_leaf53 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : g1 = 0)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ m - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ wp := by clear * - h16; omega
  have u24 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have v29r : -1 ≤ 2*(o - zz - e2) := by linarith only [(add_le_add (add_le_add u24 u11) u17)]
  have v29 : 0 ≤ o - zz - e2 := by clear * - v29r; omega
  have u4 : 0 ≤ P - 2*wp - e2 := by clear * - h2; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u22 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u20 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u19 : 0 ≤ pb := by clear * - h12; omega
  have u10 : 0 ≤ g1 := by clear * - h6; omega
  have v30r : -7 ≤ 8*(-g + P + 2*m - zz - e2 - loss + R - fw - ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)) u13) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add u24 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)))))]
  have v30 : 0 ≤ -g + P + 2*m - zz - e2 - loss + R - fw - ep + pb := by clear * - v30r; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u12 : 1 ≤ zz := by clear * - h7; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have v32r : 3 ≤ 7*(2*o - g1 + 2*P + m - zz - 2*e2 + 2*R + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) u9)) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 6)))))]
  have v32 : 1 ≤ 2*o - g1 + 2*P + m - zz - 2*e2 + 2*R + 2*pb := by clear * - v32r; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v33r : 1 ≤ 8*(3*o + g1 + P + 3*wp - 3*zz - 2*e2 - 6*x + ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add u10 (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 6))))]
  have v33 : 1 ≤ 3*o + g1 + P + 3*wp - 3*zz - 2*e2 - 6*x + ep + 2*pb := by clear * - v33r; omega
  have v31r : 4 ≤ 7*(-g1 + P - m + zz + e2 + th + R + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v30 u4) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 3)) u14)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 5))) (add_le_add u20 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) u19) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add u25 v29)))]
  have v31 : 1 ≤ -g1 + P - m + zz + e2 + th + R + ep + pb := by clear * - v31r; omega
  have v34r : 1 ≤ 2*(o + g + P - m + R + 2*ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add v32 (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add u11 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))]
  have v34 : 1 ≤ o + g + P - m + R + 2*ep + pb := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 7)))))]


theorem loss_exterior_leaf54 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep ≤ k)
    (h10 : 2 * ep - m = 0)
    (h11 : g1 = H)
    (h12 : zz = 0)
    (h13 : loss = -(o + 2 * fw))
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u10 : 0 ≤ g + zd - wp := by clear * - h7; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ g1 - H := by clear * - h11; omega
  have u19 : 0 ≤ -zz := by clear * - h12; omega
  have u22 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u28 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u29 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u30 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u34 : 0 ≤ -o - 2*g + th := by clear * - h20; omega
  have u35 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 192)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 47))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 82)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 105)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 88)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 58)))))]


theorem loss_exterior_leaf55 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : sc = k + R - g1)
    (h2 : Vv = kr - 2 * x)
    (h3 : 0 ≤ a)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : k = 2 * kr)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : 0 ≤ g)
    (h10 : 2 * H ≤ g1)
    (h11 : zz = 0)
    (h12 : loss = -(o + 2 * fw))
    (h13 : 0 ≤ o)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : th ≤ 2 * m)
    (h19 : loss ≤ 2 * m - th)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u1 : 0 ≤ -g1 + k + R - sc := by clear * - h1; omega
  have u4 : 0 ≤ -kr + 2*x + Vv := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u7 : 0 ≤ g + zd - wp := by clear * - h5; omega
  have u9 : 0 ≤ -k + 2*kr := by clear * - h6; omega
  have u11 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g := by clear * - h9; omega
  have u15 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u16 : 0 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u22 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u26 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u27 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u28 : 0 ≤ 2*m - th := by clear * - h18; omega
  have u29 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u31 : 0 ≤ -o - 2*g + th := by clear * - h20; omega
  have u32 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 672))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2016)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 162)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 192)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 1008)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 432))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 432)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 170))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 516)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 672)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 85))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 100)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 672)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 247)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 50)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 135)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 572)))))]


theorem loss_exterior_leaf56 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 2 * pb - (th - ep - h) = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : th ≤ 2 * m)
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u21 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 38)) u24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 41))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 22))))]


theorem loss_exterior_leaf57 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ th - ep - h)
    (h12 : 2 * pb - (th - ep - h) = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u20 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ -o - 2*g + th := by clear * - h16; omega
  have u3 : 0 ≤ a := by clear * - h2; omega
  have u8 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have v31r : -1 ≤ 2*(-g - zz - e2 + th - R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u20 u23) (add_le_add u25 u3)) (add_le_add u12 u8))]
  have v31 : 0 ≤ -g - zz - e2 + th - R - ep := by clear * - v31r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u16 : 0 ≤ -h + th - ep := by clear * - h11; omega
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have v26r : 1 ≤ 42*(g1 + 2*m - 2*R - x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 105))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 125)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 105))))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 107)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))))]
  have v26 : 1 ≤ g1 + 2*m - 2*R - x - 2*ep := by clear * - v26r; omega
  have u18 : 0 ≤ h - th + ep + 2*pb := by clear * - h12; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have v29r : 1 ≤ 2*(o + g + m - e2 - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u21 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4))))]
  have v29 : 1 ≤ o + g + m - e2 - 2*ep := by clear * - v29r; omega
  have v32r : 99 ≤ 80*(h + o + 15*g1 + m - zz - 2*e2 - 2*k - 15*R - 42*x - 4*ep + pb - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 319)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 125)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 285)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 35))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 317)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 70))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 314)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 292))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 125)))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 291)))))]
  have v32 : 2 ≤ h + o + 15*g1 + m - zz - 2*e2 - 2*k - 15*R - 42*x - 4*ep + pb - 5*chg := by clear * - v32r; omega
  have v27r : 1 ≤ 2*(o + g + 2*m - e2 - th - ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))]
  have v27 : 1 ≤ o + g + 2*m - e2 - th - ep := by clear * - v27r; omega
  have v34r : 2 ≤ 3*(-o - g + m + zz + e2 + th - 2*ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add v27 (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2))) (add_le_add v29 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))))]
  have v34 : 1 ≤ -o - g + m + zz + e2 + th - 2*ep - pb := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 11)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 36))))))]


theorem loss_exterior_leaf58 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : 16 ≤ H)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : 0 ≤ a)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : 2 * H ≤ g1)
    (h11 : zz = 0)
    (h12 : loss = -(o + 2 * fw))
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h16 : 16 * az ≤ 5 * H)
    (h17 : th ≤ 2 * m)
    (h18 : loss ≤ 2 * m - th)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u1 : 16 ≤ H := by clear * - h1; omega
  have u2 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u6 : 0 ≤ a := by clear * - h4; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u8 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u12 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u15 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u16 : 0 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u25 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h15; omega
  have u26 : 0 ≤ 5*H - 16*az := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th := by clear * - h17; omega
  have u28 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u30 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 85))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 756)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 72))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 378))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 162))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 236)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 252)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 252)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 40)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 172))))]


theorem loss_exterior_leaf59 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u19 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u25 : 0 ≤ zd := by clear * - h16; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u9 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u16 : 0 ≤ m := by clear * - h10; omega
  have v26r : 1 ≤ 14*(g1 + m - R - 3*x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))]
  have v26 : 1 ≤ g1 + m - R - 3*x - 2*ep := by clear * - v26r; omega
  have u20 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u24 : 0 ≤ -o - 2*g + th := by clear * - h15; omega
  have u22 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have v27r : 1 ≤ 2*(h - g + m - e2 - ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) u16))]
  have v27 : 1 ≤ h - g + m - e2 - ep + pb := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u18))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 4)))))]


theorem loss_exterior_leaf60 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u6 : 0 ≤ g + zd - wp := by clear * - h4; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v31r : 325 ≤ 122*(h - g + 15*g1 + zd + m - e2 - th - 2*k - loss - 14*R - 42*x + 2*pb - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 121)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 102))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 27)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 75)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 95))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 102)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 119))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 116)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 102))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 82)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 42))))]
  have v31 : 3 ≤ h - g + 15*g1 + zd + m - e2 - th - 2*k - loss - 14*R - 42*x + 2*pb - 5*chg := by clear * - v31r; omega
  have v30r : 41 ≤ 122*(h - o - g + g1 + zd + wp + e2 - loss - fw - x + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 95)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 102)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 80))))]
  have v30 : 1 ≤ h - o - g + g1 + zd + wp + e2 - loss - fw - x + ep + pb := by clear * - v30r; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u9 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have v32r : -3 ≤ 4*(-h - o + g + g1 + zd + wp + 2*m + 2*e2 - 2*loss - 2*fw - x - 2*ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 2)))))]
  have v32 : 0 ≤ -h - o + g + g1 + zd + wp + 2*m + 2*e2 - 2*loss - 2*fw - x - 2*ep - pb := by clear * - v32r; omega
  have v33r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u20 u19)]
  have v33 : 0 ≤ -h + th - ep - pb := by clear * - v33r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 26)) v31)))) (add_le_add v32 (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 39))))]


theorem loss_exterior_leaf61 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : 0 ≤ a)
    (h5 : 0 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : g1 = H)
    (h11 : zz = 0)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : 0 ≤ th - ep - h)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u7 : 0 ≤ a := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u13 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u15 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ g1 - H := by clear * - h10; omega
  have u18 : 0 ≤ -zz := by clear * - h11; omega
  have u20 : 0 ≤ h := by clear * - h12; omega
  have u22 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u25 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u29 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u30 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 5)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 5))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 18)))))]


theorem loss_exterior_leaf62 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : 2 * H ≤ g1)
    (h11 : zz = 0)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : 0 ≤ th - ep - h)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u12 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u15 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u16 : 0 ≤ -zz := by clear * - h11; omega
  have u18 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u29 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u32 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 225)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 172)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 516)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 110))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 258))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 134))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 220)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 294)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 110)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 244)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 172))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 172)))))]


theorem loss_exterior_leaf63 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : zz = 0)
    (h9 : 0 ≤ m)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : o = 2 * e2 + zz)
    (h14 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ yd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_exterior_leaf64 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : zz = 1)
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : pb = 0)
    (h12 : th ≤ 2 * m)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u16 : 0 ≤ -pb := by clear * - h11; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u9 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u22 : 0 ≤ -o - 2*g + th := by clear * - h14; omega
  have u20 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have u18 : 0 ≤ 2*m - th := by clear * - h12; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have v25r : 1 ≤ 2*(-g + m - e2) := by linarith only [(add_le_add (add_le_add u22 u20) (add_le_add u18 u13))]
  have v25 : 1 ≤ -g + m - e2 := by clear * - v25r; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have v29r : 15 ≤ 14*(13*g1 + m - 2*k - 13*R - 39*x - 3*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 11)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)))]
  have v29 : 2 ≤ 13*g1 + m - 2*k - 13*R - 39*x - 3*ep - 5*chg := by clear * - v29r; omega
  have v28r : 1 ≤ 4*(m - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u19 (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2)) u15)) (add_le_add u12 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))))]
  have v28 : 1 ≤ m - ep := by clear * - v28r; omega
  have v31r : 7 ≤ 13*(g1 + m - R - 3*x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add v29 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 5)))]
  have v31 : 1 ≤ g1 + m - R - 3*x - 2*ep := by clear * - v31r; omega
  have v32r : 1 ≤ 2*(zz + e2) := by linarith only [(add_le_add (add_le_add u19 u13) u15)]
  have v32 : 1 ≤ zz + e2 := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)) u3) (add_le_add u7 u10)) (add_le_add (add_le_add u11 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u14 u16))) (add_le_add (add_le_add u23 v31) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_exterior_leaf65 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : zz = 0)
    (h9 : 0 ≤ m)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : o = 2 * e2 + zz)
    (h14 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ yd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
