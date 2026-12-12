import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_exterior_leaf88 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : 0 ≤ g)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 24)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 16))))]


theorem small_exterior_leaf89 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : 0 ≤ g)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 24)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 16))))]


theorem small_exterior_leaf90 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u22 : 1 ≤ h - th + ep + 2*pb := by clear * - h14; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u8 : 0 ≤ -g + g1 + yd - zd := by clear * - h5; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have v32r : 89 ≤ 120*(h - o - g + g1 + yd + wp + zz + 2*e2 - th - k - loss - 2*fw + sc + 2*ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 96))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 92)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 32))))]
  have v32 : 1 ≤ h - o - g + g1 + yd + wp + zz + 2*e2 - th - k - loss - 2*fw + sc + 2*ep + 2*pb := by clear * - v32r; omega
  have v33r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u22 u20)]
  have v33 : 1 ≤ pb := by clear * - v33r; omega
  have v34r : 151 ≤ 120*(-g + yd + wp + m + zz - 24*k + 23*loss + R - fw - 39*x + 24*sc + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 119)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 115)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 80))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 88))))]
  have v34 : 2 ≤ -g + yd + wp + m + zz - 24*k + 23*loss + R - fw - 39*x + 24*sc + pb - 4*chg := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 79))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 182))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 58))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 124)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 89)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 91)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 165))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 224)))) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 3))))]


theorem small_exterior_leaf91 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  have u22 : 1 ≤ h - th + ep + 2*pb := by clear * - h14; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have v33r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u22 u20)]
  have v33 : 1 ≤ pb := by clear * - v33r; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have v34r : 1 ≤ 2*(zz + e2) := by linarith only [(add_le_add (add_le_add u26 u14) u19)]
  have v34 : 1 ≤ zz + e2 := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 16)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 76)))) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 4))))]


theorem small_exterior_leaf92 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u22 : 1 ≤ h - th + ep + 2*pb := by clear * - h14; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u8 : 0 ≤ -g + g1 + yd - zd := by clear * - h5; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have v32r : 89 ≤ 120*(h - o - g + g1 + yd + wp + zz + 2*e2 - th - k - loss - 2*fw + sc + 2*ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 96))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 92)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 32))))]
  have v32 : 1 ≤ h - o - g + g1 + yd + wp + zz + 2*e2 - th - k - loss - 2*fw + sc + 2*ep + 2*pb := by clear * - v32r; omega
  have v33r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u22 u20)]
  have v33 : 1 ≤ pb := by clear * - v33r; omega
  have v34r : 151 ≤ 120*(-g + yd + wp + m + zz - 24*k + 23*loss + R - fw - 39*x + 24*sc + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 119)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 115)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 80))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 88))))]
  have v34 : 2 ≤ -g + yd + wp + m + zz - 24*k + 23*loss + R - fw - 39*x + 24*sc + pb - 4*chg := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 79))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 182))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 58))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 124)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 89)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 91)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 165))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 224)))) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 3))))]


theorem small_exterior_leaf93 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u22 : 1 ≤ h - th + ep + 2*pb := by clear * - h14; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u8 : 0 ≤ -g + g1 + yd - zd := by clear * - h5; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have v32r : 89 ≤ 120*(h - o - g + g1 + yd + wp + zz + 2*e2 - th - k - loss - 2*fw + sc + 2*ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 96))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 92)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 32))))]
  have v32 : 1 ≤ h - o - g + g1 + yd + wp + zz + 2*e2 - th - k - loss - 2*fw + sc + 2*ep + 2*pb := by clear * - v32r; omega
  have v33r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u22 u20)]
  have v33 : 1 ≤ pb := by clear * - v33r; omega
  have v34r : 151 ≤ 120*(-g + yd + wp + m + zz - 24*k + 23*loss + R - fw - 39*x + 24*sc + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 119)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 115)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 80))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 88))))]
  have v34 : 2 ≤ -g + yd + wp + m + zz - 24*k + 23*loss + R - fw - 39*x + 24*sc + pb - 4*chg := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 79))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 182))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 58))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 124)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 89)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 91)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 165))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 224)))) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 3))))]


theorem small_exterior_leaf94 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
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
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u28 : 0 ≤ zd := by clear * - h17; omega
  have u11 : -1 ≤ m - 2*ep := by clear * - h7; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have v30r : -1 ≤ 2*(th - ep) := by linarith only [(add_le_add u11 u17)]
  have v30 : 0 ≤ th - ep := by clear * - v30r; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u20 : 0 ≤ pb := by clear * - h12; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v31r : -777 ≤ 184*(o - g1 + 2*wp - 24*k + 24*loss + R - 40*x + 24*sc + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 120))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 88)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40))) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 59)))))]
  have v31 : -4 ≤ o - g1 + 2*wp - 24*k + 24*loss + R - 40*x + 24*sc + pb - 4*chg := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 38))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 122)))))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2))))]


theorem small_exterior_leaf95 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g1 = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : m ≤ 2 * th)
    (h9 : g - R - pb ≤ P)
    (h10 : pb = 0)
    (h11 : th - m - a = 2 * R)
    (h12 : fw = wp + (R - g1))
    (h13 : th ≤ 2 * m)
    (h14 : loss ≤ 2 * m - th)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ -m + 2*th := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u15 : 0 ≤ -pb := by clear * - h10; omega
  have u18 : 0 ≤ -a - m + th - 2*R := by clear * - h11; omega
  have u20 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u22 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 60))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 60))))))]


theorem small_exterior_leaf96 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 8)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u29 : 0 ≤ zd := by clear * - h17; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h16; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u15 : 0 ≤ zz := by clear * - h8; omega
  have u20 : 0 ≤ -pb := by clear * - h12; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u12 : -8 ≤ -g1 := by clear * - h7; omega
  have v30r : -639 ≤ 128*(-o - 3*g + 2*wp + m + e2 - loss - x + ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 104))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 88)))))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 104)))]
  have v30 : -4 ≤ -o - 3*g + 2*wp + m + e2 - loss - x + ep := by clear * - v30r; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have v33r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u11 u18)]
  have v33 : 1 ≤ -m + th + ep := by clear * - v33r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 44)))))]


theorem small_exterior_leaf97 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 16 ≤ g1)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : pb = 0)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2 * m - th)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u10 : 16 ≤ g1 := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u17 : 0 ≤ -pb := by clear * - h11; omega
  have u20 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u26 : 0 ≤ zd := by clear * - h16; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u18 : 0 ≤ pb := by clear * - h11; omega
  have v28r : -105 ≤ 64*(o - g + 2*wp - zz - 24*k + 24*loss + fw - 40*x + 24*sc + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 59)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 24)))))]
  have v28 : -1 ≤ o - g + 2*wp - zz - 24*k + 24*loss + fw - 40*x + 24*sc + pb - 4*chg := by clear * - v28r; omega
  have v27r : 681 ≤ 64*(o - g + 2*g1 + wp - zz - k + loss - R + 2*fw - x + sc + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 40)))))]
  have v27 : 11 ≤ o - g + 2*g1 + wp - zz - k + loss - R + 2*fw - x + sc + pb := by clear * - v27r; omega
  have u25 : 0 ≤ -o - 2*g + th := by clear * - h15; omega
  have u12 : 0 ≤ zz := by clear * - h7; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h12; omega
  have v29r : 11 ≤ 2*(-o - 3*g + wp + 2*th + R + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 239)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 124)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 83)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 93)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 124))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 166)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 88)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 208))) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 72)))))]
  have v29 : 6 ≤ -o - 3*g + wp + 2*th + R + pb := by clear * - v29r; omega
  have v30r : -7 ≤ 2*(-2*g - g1 + 4*wp + m + 2*e2 - 24*k + 23*loss + R - 40*x + 24*sc + pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 242)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 116))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 120)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 161)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 202))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 151)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 120))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 236))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 156)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 234)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 36))) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 172)))))]
  have v30 : -3 ≤ -2*g - g1 + 4*wp + m + 2*e2 - 24*k + 23*loss + R - 40*x + 24*sc + pb - 3*chg := by clear * - v30r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 38)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2))))))]


theorem small_exterior_leaf98 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : -1 ≤ m - 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u21 : 0 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v30r : -1487 ≤ 248*(h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : -5 ≤ h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg := by clear * - v30r; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have v34r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u12 u18)]
  have v34 : 1 ≤ -m + th + ep := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 304)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 96))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 168)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 304)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 8))) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 208))))]


theorem small_exterior_leaf99 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u28 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 132)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 72))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 132)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 66))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 144)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 66))))]


theorem small_exterior_leaf100 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 8)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : -8 ≤ -g1 := by clear * - h7; omega
  have u14 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u30 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 32)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 96))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 184))))]


theorem small_exterior_leaf101 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 16 ≤ g1)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 32)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 96))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 184))))]


theorem small_exterior_leaf102 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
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
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v31r : -1345 ≤ 248*(h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 247)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 243)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 163)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 192))))]
  have v31 : -5 ≤ h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg := by clear * - v31r; omega
  have v30r : 105 ≤ 248*(h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 104))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : 1 ≤ h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb := by clear * - v30r; omega
  have u6 : 0 ≤ P - 2*wp - e2 := by clear * - h3; omega
  have v32r : -71 ≤ 175*(-o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v31 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 311)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 63)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 270)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 143)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 287)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 207))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 55))))]
  have v32 : 0 ≤ -o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb := by clear * - v32r; omega
  have v33r : -2029 ≤ 175*(2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 349)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 287)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 310)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 327))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 346))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 207)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 143))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 266)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 295))))]
  have v33 : -11 ≤ 2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg := by clear * - v33r; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u8 : 0 ≤ g + zd - wp := by clear * - h5; omega
  have v34r : 191 ≤ 166*(2*h - o - 4*g + g1 + zd + P + 3*wp + 3*m - zz - th - k - 2*loss + R - 2*fw - 2*x + sc + ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v33 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 148))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 103)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 142))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 83)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40))))]
  have v34 : 2 ≤ 2*h - o - 4*g + g1 + zd + P + 3*wp + 3*m - zz - th - k - 2*loss + R - 2*fw - 2*x + sc + ep + 2*pb := by clear * - v34r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v38r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v38 : 1 ≤ pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 90))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 118)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 170))))]


theorem small_exterior_leaf103 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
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
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v31r : -1161 ≤ 248*(h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 247)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 243)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 163)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 192))))]
  have v31 : -4 ≤ h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg := by clear * - v31r; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v37r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u20 u19)]
  have v37 : 0 ≤ -h + th - ep - pb := by clear * - v37r; omega
  have v30r : 169 ≤ 248*(h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 104))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : 1 ≤ h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb := by clear * - v30r; omega
  have u6 : 0 ≤ P - 2*wp - e2 := by clear * - h3; omega
  have v33r : -1886 ≤ 175*(2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 349)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 287)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 310)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 327))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 346))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 207)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 143))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 266)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 295))))]
  have v33 : -10 ≤ 2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg := by clear * - v33r; omega
  have v32r : -214 ≤ 175*(-o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v31 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 311)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 63)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 270)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 143)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 287)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 207))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 55))))]
  have v32 : -1 ≤ -o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb := by clear * - v32r; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u8 : 0 ≤ g + zd - wp := by clear * - h5; omega
  have v35r : -3077 ≤ 166*(3*h - o - 8*g - 5*g1 + zd + 2*P + 5*wp + m - 2*zz - 3*e2 + th - 22*k + 22*loss + 6*R - 4*fw - 42*x + 22*sc + 3*ep + 3*pb - 2*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 165)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 102))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 150)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 163)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 142)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 83)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 126))))]
  have v35 : -18 ≤ 3*h - o - 8*g - 5*g1 + zd + 2*P + 5*wp + m - 2*zz - 3*e2 + th - 22*k + 22*loss + 6*R - 4*fw - 42*x + 22*sc + 3*ep + 3*pb - 2*chg := by clear * - v35r; omega
  have v38r : -4685 ≤ 177*(3*h - 8*g - 6*g1 + zd + 2*P + 6*wp + m - 3*zz - 3*e2 + th - 21*k + 22*loss + 7*R - 3*fw - 42*x + 21*sc + 3*ep + 3*pb - chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 57))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 115)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 155))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 117))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 175)) u8)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 99))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 59)))))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 89))))]
  have v38 : -26 ≤ 3*h - 8*g - 6*g1 + zd + 2*P + 6*wp + m - 3*zz - 3*e2 + th - 21*k + 22*loss + 7*R - 3*fw - 42*x + 21*sc + 3*ep + 3*pb - chg := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 250)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 359)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 119))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 111)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 239))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 234)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 169)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 57)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 202)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 354)))))) (add_le_add (add_le_add v31 (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 489))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 5))))]


theorem small_exterior_leaf104 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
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
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v31r : -1345 ≤ 248*(h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 247)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 243)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 163)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 192))))]
  have v31 : -5 ≤ h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg := by clear * - v31r; omega
  have v30r : 105 ≤ 248*(h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 104))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : 1 ≤ h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb := by clear * - v30r; omega
  have u6 : 0 ≤ P - 2*wp - e2 := by clear * - h3; omega
  have v32r : -71 ≤ 175*(-o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v31 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 311)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 63)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 270)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 143)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 287)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 207))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 55))))]
  have v32 : 0 ≤ -o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb := by clear * - v32r; omega
  have v33r : -2029 ≤ 175*(2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 349)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 287)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 310)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 327))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 346))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 207)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 143))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 266)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 295))))]
  have v33 : -11 ≤ 2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg := by clear * - v33r; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u8 : 0 ≤ g + zd - wp := by clear * - h5; omega
  have v34r : 191 ≤ 166*(2*h - o - 4*g + g1 + zd + P + 3*wp + 3*m - zz - th - k - 2*loss + R - 2*fw - 2*x + sc + ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v33 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 148))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 103)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 142))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 83)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40))))]
  have v34 : 2 ≤ 2*h - o - 4*g + g1 + zd + P + 3*wp + 3*m - zz - th - k - 2*loss + R - 2*fw - 2*x + sc + ep + 2*pb := by clear * - v34r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v38r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v38 : 1 ≤ pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 90))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 118)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 170))))]


theorem small_exterior_leaf105 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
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
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v31r : -1345 ≤ 248*(h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 247)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 243)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 163)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 192))))]
  have v31 : -5 ≤ h - g - 2*g1 + 2*wp - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*ep + 2*pb - 4*chg := by clear * - v31r; omega
  have v30r : 105 ≤ 248*(h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 104))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : 1 ≤ h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb := by clear * - v30r; omega
  have u6 : 0 ≤ P - 2*wp - e2 := by clear * - h3; omega
  have v32r : -71 ≤ 175*(-o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v31 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 311)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 63)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 270)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 103))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 143)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 287)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 207))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 55))))]
  have v32 : 0 ≤ -o - 2*g + P + wp - zz + th - loss + R - 2*fw - x - pb := by clear * - v32r; omega
  have v33r : -2029 ≤ 175*(2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 349)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 287)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 247))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 310)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 327))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 346))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 183)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 207)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 143))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 266)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 207)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 295))))]
  have v33 : -11 ≤ 2*h - o - 6*g - 4*g1 + P + 5*wp - zz - 2*e2 - 22*k + 22*loss + 5*R - 4*fw - 41*x + 22*sc + 4*ep + 3*pb - 3*chg := by clear * - v33r; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u8 : 0 ≤ g + zd - wp := by clear * - h5; omega
  have v34r : 191 ≤ 166*(2*h - o - 4*g + g1 + zd + P + 3*wp + 3*m - zz - th - k - 2*loss + R - 2*fw - 2*x + sc + ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v33 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 148))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 103)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 143)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 142))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 83)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40))))]
  have v34 : 2 ≤ 2*h - o - 4*g + g1 + zd + P + 3*wp + 3*m - zz - th - k - 2*loss + R - 2*fw - 2*x + sc + ep + 2*pb := by clear * - v34r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v38r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v38 : 1 ≤ pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 90))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 118)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 170))))]


theorem small_exterior_leaf106 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 0 ≤ g)
    (h6 : g1 = 0)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : pb = 0)
    (h12 : fw = wp + (R - g1))
    (h13 : o = 2 * e2 + zz)
    (h14 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u16 : 0 ≤ o := by clear * - h10; omega
  have u17 : 0 ≤ -pb := by clear * - h11; omega
  have u20 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u23 : 0 ≤ wp := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 8))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)))))]


theorem small_exterior_leaf107 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : g1 = 8)
    (h8 : zd = 0)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u12 : 8 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zd := by clear * - h8; omega
  have u15 : 0 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ o := by clear * - h12; omega
  have u21 : 0 ≤ -pb := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u27 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)))))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 64)))]


theorem small_exterior_leaf108 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 0 ≤ g)
    (h7 : 16 ≤ g1)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g := by clear * - h6; omega
  have u11 : 16 ≤ g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exterior_leaf109 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : th ≤ 2 * m)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u15 : 0 ≤ zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th := by clear * - h17; omega
  have u29 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 88)) u20) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 43)))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
