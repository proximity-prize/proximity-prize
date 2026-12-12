import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_exterior_leaf44 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : ep ≤ th - m)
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
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 36)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 52)))))]


theorem small_exterior_leaf45 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : ep ≤ th - m)
    (h15 : fw = wp + (R - g1))
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 12))))]


theorem small_exterior_leaf46 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 8)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : ep ≤ th - m)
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
  have u14 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ o := by clear * - h12; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 36)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 52)))))]


theorem small_exterior_leaf47 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : 16 ≤ g1)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : ep ≤ th - m)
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
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 36)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 52)))))]


theorem small_exterior_leaf48 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ o)
    (h11 : ep ≤ th - m)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2 * m - th)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ o := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u19 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u20 : 0 ≤ 2*m - th - loss := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u25 : 0 ≤ zd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)))]


theorem small_exterior_leaf49 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ o)
    (h11 : ep ≤ th - m)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2 * m - th)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ o := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u19 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u20 : 0 ≤ 2*m - th - loss := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u25 : 0 ≤ zd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)))]


theorem small_exterior_leaf50 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ o)
    (h11 : ep ≤ th - m)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2 * m - th)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ o := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u19 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u20 : 0 ≤ 2*m - th - loss := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u25 : 0 ≤ zd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)))]


theorem small_exterior_leaf51 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ o)
    (h11 : ep ≤ th - m)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2 * m - th)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ o := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u19 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u20 : 0 ≤ 2*m - th - loss := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u25 : 0 ≤ zd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)))]


theorem small_exterior_leaf52 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : zz = 1)
    (h5 : loss = -(o + 2 * fw))
    (h6 : 0 ≤ o)
    (h7 : fw = wp + (R - g1))
    (h8 : loss ≤ 0)
    (h9 : o = 2 * e2 + zz)
    (h10 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : -1 ≤ -zz := by clear * - h4; omega
  have u8 : 0 ≤ -o - loss - 2*fw := by clear * - h5; omega
  have u12 : 0 ≤ g1 - wp - R + fw := by clear * - h7; omega
  have u13 : 0 ≤ -loss := by clear * - h8; omega
  have u15 : 0 ≤ o - zz - 2*e2 := by clear * - h9; omega
  have u16 : 0 ≤ wp := by clear * - h10; omega
  have u14 : 0 ≤ -o + zz + 2*e2 := by clear * - h9; omega
  have u7 : 1 ≤ zz := by clear * - h4; omega
  have u10 : 0 ≤ o := by clear * - h6; omega
  have v17r : 1 ≤ 2*(zz + e2) := by linarith only [(add_le_add (add_le_add u14 u7) u10)]
  have v17 : 1 ≤ zz + e2 := by clear * - v17r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 64))) (mul_le_mul_of_nonneg_left v17 (by decide : (0 : ℤ) ≤ 64))))]


theorem small_exterior_leaf53 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : zz = 0)
    (h5 : loss = -(o + 2 * fw))
    (h6 : 0 ≤ o)
    (h7 : fw = wp + (R - g1))
    (h8 : loss ≤ 0)
    (h9 : o = 2 * e2 + zz)
    (h10 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -zz := by clear * - h4; omega
  have u8 : 0 ≤ -o - loss - 2*fw := by clear * - h5; omega
  have u10 : 0 ≤ o := by clear * - h6; omega
  have u12 : 0 ≤ g1 - wp - R + fw := by clear * - h7; omega
  have u13 : 0 ≤ -loss := by clear * - h8; omega
  have u14 : 0 ≤ -o + zz + 2*e2 := by clear * - h9; omega
  have u16 : 0 ≤ wp := by clear * - h10; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 64))))]


theorem small_exterior_leaf54 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : zz = 0)
    (h5 : loss = -(o + 2 * fw))
    (h6 : 0 ≤ o)
    (h7 : fw = wp + (R - g1))
    (h8 : loss ≤ 0)
    (h9 : o = 2 * e2 + zz)
    (h10 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -zz := by clear * - h4; omega
  have u8 : 0 ≤ -o - loss - 2*fw := by clear * - h5; omega
  have u10 : 0 ≤ o := by clear * - h6; omega
  have u12 : 0 ≤ g1 - wp - R + fw := by clear * - h7; omega
  have u13 : 0 ≤ -loss := by clear * - h8; omega
  have u14 : 0 ≤ -o + zz + 2*e2 := by clear * - h9; omega
  have u16 : 0 ≤ wp := by clear * - h10; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 64))))]


theorem small_exterior_leaf55 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 0 ≤ g)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g := by clear * - h6; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u25 : 0 ≤ zd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exterior_leaf56 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 0 ≤ g)
    (h7 : g1 = 0)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ g := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)))))]


theorem small_exterior_leaf57 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : g1 = 8)
    (h8 : zd = 0)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : pb = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u9 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have u12 : 8 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zd := by clear * - h8; omega
  have u15 : 0 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ -pb := by clear * - h12; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u28 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u16 : 0 ≤ zz := by clear * - h9; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u11 : -8 ≤ -g1 := by clear * - h7; omega
  have v32r : -1657 ≤ 136*(o - 2*g1 - zd - e2 - 23*k + 24*loss + fw - 40*x + 23*sc - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 135)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 131))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 112))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 93)))))]
  have v32 : -12 ≤ o - 2*g1 - zd - e2 - 23*k + 24*loss + fw - 40*x + 23*sc - 4*chg := by clear * - v32r; omega
  have v31r : -383 ≤ 136*(2*o + g - zd + wp + m - th - 2*R + 2*fw - x) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 100)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 72)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 43)))))]
  have v31 : -2 ≤ 2*o + g - zd + wp + m - th - 2*R + 2*fw - x := by clear * - v31r; omega
  have u22 : 0 ≤ a + m - th + 2*R := by clear * - h13; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u14 : 0 ≤ zd := by clear * - h8; omega
  have v33r : -301 ≤ 123*(a + m + zz + e2 - th + fw) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v32 (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 111))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 135)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 199)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 111))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 111)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 47))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 151)))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 223)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 42)))))]
  have v33 : -2 ≤ a + m + zz + e2 - th + fw := by clear * - v33r; omega
  have v34r : -3389 ≤ 123*(a + o - 4*g1 - 2*zd + m + zz - e2 - th - 22*k + 23*loss + fw - 40*x + 22*sc - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 245)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 135))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 111)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 47)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 222)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 223))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 242)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 135))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 135)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 199))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 175)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 95)))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 204)))))]
  have v34 : -27 ≤ a + o - 4*g1 - 2*zd + m + zz - e2 - th - 22*k + 23*loss + fw - 40*x + 22*sc - 3*chg := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 53)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 30)) v34))))]


theorem small_exterior_leaf58 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 16 ≤ g1)
    (h8 : zd = 0)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : pb = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u9 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have u12 : 0 ≤ -zd := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u22 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u29 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u15 : 0 ≤ zz := by clear * - h9; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u11 : 16 ≤ g1 := by clear * - h7; omega
  have v31r : -225 ≤ 136*(-o - g - zd + m + zz + e2 - 24*k + 23*loss - R - 40*x + 24*sc - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 135)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 131))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 112))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 43)))))]
  have v31 : -1 ≤ -o - g - zd + m + zz + e2 - 24*k + 23*loss - R - 40*x + 24*sc - 4*chg := by clear * - v31r; omega
  have v30r : 1449 ≤ 136*(-2*o - 2*g + 2*g1 - zd + wp + zz + 2*e2 + th - k - loss - 3*R - fw - x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 72)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 93)))))]
  have v30 : 11 ≤ -2*o - 2*g + 2*g1 - zd + wp + zz + 2*e2 + th - k - loss - 3*R - fw - x + sc := by clear * - v30r; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u20 : 0 ≤ pb := by clear * - h12; omega
  have v32r : 11 ≤ 2*(-o + 2*g1 - wp + m + 2*zz + 3*e2 - k - 3*R + 2*fw - x + sc + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v31 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 75)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 81))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 70)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 83))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 23)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 68)))]
  have v32 : 6 ≤ -o + 2*g1 - wp + m + 2*zz + 3*e2 - k - 3*R + 2*fw - x + sc + pb := by clear * - v32r; omega
  have v33r : -7 ≤ 2*(-o - g + g1 - 2*zd + 2*wp + m + 2*zz + 3*e2 - 25*k + 22*loss - 4*R - 40*x + 25*sc + pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 85)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 73)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 83))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 67)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 70)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 67)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 63)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 18)))]
  have v33 : -3 ≤ -o - g + g1 - 2*zd + 2*wp + m + 2*zz + 3*e2 - 25*k + 22*loss - 4*R - 40*x + 25*sc + pb - 3*chg := by clear * - v33r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 47)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 47))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 53)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 5)) v33))]


theorem small_exterior_leaf59 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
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
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ -g1 := by clear * - h7; omega
  have u14 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u30 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 32)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 96))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 184))))]


theorem small_exterior_leaf60 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : 0 ≤ a)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 0)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u15 : 1 ≤ zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u29 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u22 : 0 ≤ h - th + ep + 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u6 : 0 ≤ a := by clear * - h4; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u13 : 0 ≤ g1 := by clear * - h8; omega
  have v32r : -7 ≤ 8*(h + o + g + wp + 2*e2 - th - R + fw + 2*ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))))]
  have v32 : 0 ≤ h + o + g + wp + 2*e2 - th - R + fw + 2*ep + pb := by clear * - v32r; omega
  have v35r : -3 ≤ 4*(wp + 2*e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v35 : 0 ≤ wp + 2*e2 := by clear * - v35r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 72)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 72))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 24)))))) (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 8)))]


theorem small_exterior_leaf61 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 8)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : -8 ≤ -g1 := by clear * - h8; omega
  have u15 : 0 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u23 : 0 ≤ a + m - th + 2*R := by clear * - h14; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u16 : 0 ≤ zz := by clear * - h9; omega
  have u32 : 0 ≤ zd := by clear * - h19; omega
  have u14 : 8 ≤ g1 := by clear * - h8; omega
  have v34r : 1743 ≤ 272*(a + g + m + zz - th - 24*k + 23*loss + R - fw - 39*x + 24*sc + ep - pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 271)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 116)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 148))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 204))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 267)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 208)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 156))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 228)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 232)))))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 184))))]
  have v34 : 7 ≤ a + g + m + zz - th - 24*k + 23*loss + R - fw - 39*x + 24*sc + ep - pb - 4*chg := by clear * - v34r; omega
  have v33r : 705 ≤ 272*(a - o + g1 + wp + m + zz + e2 - th - k - loss + R - 2*fw + sc - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 228))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 156)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 240)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 68))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 248))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 116))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 88))))]
  have v33 : 3 ≤ a - o + g1 + wp + m + zz + e2 - th - k - loss + R - 2*fw + sc - pb := by clear * - v33r; omega
  have v35r : 201 ≤ 40*(a - o - g + 2*g1 + 2*wp + m + zz + 2*e2 - th - 2*k + R - fw - x + 2*sc) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 32)))))]
  have v35 : 6 ≤ a - o - g + 2*g1 + 2*wp + m + zz + 2*e2 - th - 2*k + R - fw - x + 2*sc := by clear * - v35r; omega
  have u11 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have v36r : 11 ≤ 2*(a + o + g + 2*g1 + wp + 2*m + e2 - 2*th - k + R + fw + sc - ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) u27) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))))]
  have v36 : 6 ≤ a + o + g + 2*g1 + wp + 2*m + e2 - 2*th - k + R + fw + sc - ep := by clear * - v36r; omega
  have u22 : 0 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u29 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v39r : 9 ≤ 17*(2*a + h + 2*o + g + 2*g1 + 3*wp + 3*m + e2 - 3*th - 3*k + loss + R + fw - 2*x + 3*sc - 2*ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v34 (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 35)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 17)))))) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 32)))]
  have v39 : 1 ≤ 2*a + h + 2*o + g + 2*g1 + 3*wp + 3*m + e2 - 3*th - 3*k + loss + R + fw - 2*x + 3*sc - 2*ep + pb := by clear * - v39r; omega
  have u31 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have v42r : 1 ≤ 2*(a + h - g + g1 + 2*wp + m + e2 - th - k + R - x + sc + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v39 u18) (add_le_add u31 u6)) (add_le_add (add_le_add u12 u20) (add_le_add u26 u17))) u3)]
  have v42 : 1 ≤ a + h - g + g1 + 2*wp + m + e2 - th - k + R - x + sc + pb := by clear * - v42r; omega
  have v43r : 267 ≤ 64*(a + h - o - g + g1 + wp + m + e2 - th - 24*k + 23*loss + 2*R - fw - 39*x + 24*sc + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 52)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 59))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12))))))]
  have v43 : 5 ≤ a + h - o - g + g1 + wp + m + e2 - th - 24*k + 23*loss + 2*R - fw - 39*x + 24*sc + pb - 4*chg := by clear * - v43r; omega
  have v44r : 49 ≤ 6*(2*a + h - 3*g + 2*g1 + 4*wp + 2*m + 2*e2 - th - 5*k + 4*loss + 2*R + fw - 8*x + 5*sc + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v43 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add u11 (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 10)))))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 10)))]
  have v44 : 9 ≤ 2*a + h - 3*g + 2*g1 + 4*wp + 2*m + 2*e2 - th - 5*k + 4*loss + 2*R + fw - 8*x + 5*sc + 2*pb := by clear * - v44r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 25)))))) (add_le_add (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 6))))]


theorem small_exterior_leaf62 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 0)
    (h8 : 16 ≤ g1)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u22 : 0 ≤ a + m - th + 2*R := by clear * - h14; omega
  have u28 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u31 : 0 ≤ zd := by clear * - h19; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have v32r : 1449 ≤ 272*(a + 2*o + g + 2*g1 + wp + 2*m - zz - 2*th - k + 2*fw - x + sc - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 228))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 116)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 260))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 192)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 68))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 232)))))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 93))))]
  have v32 : 6 ≤ a + 2*o + g + 2*g1 + wp + 2*m - zz - 2*th - k + 2*fw - x + sc - pb := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 47))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) u14))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 7))))]


theorem small_exterior_leaf63 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 0)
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
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v30r : 1 ≤ 248*(h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 104))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : 1 ≤ h - o - 3*g + 3*wp + m + e2 - loss + R - fw - x + ep + pb := by clear * - v30r; omega
  have u10 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u8 : 0 ≤ g + zd - wp := by clear * - h5; omega
  have v32r : 105 ≤ 352*(h - o + g + zd + 2*wp + m + 3*e2 - th - loss + R - 2*fw - x - ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 104))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 288)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 272)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 248))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 312)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 208)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 288)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v32 : 1 ≤ h - o + g + zd + 2*wp + m + 3*e2 - th - loss + R - 2*fw - x - ep + pb := by clear * - v32r; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have v34r : 257 ≤ 168*(2*h - 2*o - 2*g + g1 + zd + 4*wp + 3*m + 4*e2 - 2*th - k - 2*loss + R - 2*fw - x + sc + ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 85)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 112)))))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 128)))]
  have v34 : 2 ≤ 2*h - 2*o - 2*g + g1 + zd + 4*wp + 3*m + 4*e2 - 2*th - k - 2*loss + R - 2*fw - x + sc + ep + 2*pb := by clear * - v34r; omega
  have v35r : -929 ≤ 168*(2*h - g - g1 + 2*wp + e2 - th - 24*k + 24*loss + R - 40*x + 24*sc + 2*ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 128)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 163))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 83)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 56)))))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)))]
  have v35 : -5 ≤ 2*h - g - g1 + 2*wp + e2 - th - 24*k + 24*loss + R - 40*x + 24*sc + 2*ep + 2*pb - 4*chg := by clear * - v35r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v38r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v38 : 1 ≤ pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 124)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 23))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 118))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 2)))))) (add_le_add (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 168))))]


theorem small_exterior_leaf64 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 0)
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
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u11 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v30r : -1239 ≤ 248*(h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : -4 ≤ h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg := by clear * - v30r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v39r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v39 : 1 ≤ pb := by clear * - v39r; omega
  have u9 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have v32r : -583 ≤ 168*(-o + zd + wp + 2*m + 2*e2 - loss - fw - x - 3*ep - pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 85))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40))))))]
  have v32 : -3 ≤ -o + zd + wp + 2*m + 2*e2 - loss - fw - x - 3*ep - pb + chg := by clear * - v32r; omega
  have u6 : 0 ≤ P - 2*wp - e2 := by clear * - h3; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have v36r : -293 ≤ 104*(h - o - 2*g - g1 + zd + P - wp + m + zz - 24*k + 24*loss + R - 39*x + 24*sc - ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 103)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 68))))]
  have v36 : -2 ≤ h - o - 2*g - g1 + zd + P - wp + m + zz - 24*k + 24*loss + R - 39*x + 24*sc - ep + 2*pb - 4*chg := by clear * - v36r; omega
  have v33r : -257 ≤ 168*(h - o - g1 + zd + wp + 3*m + 2*e2 - th - 23*k + 22*loss + R - fw - 41*x + 23*sc - ep - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 160))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 83))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 128))))))]
  have v33 : -1 ≤ h - o - g1 + zd + wp + 3*m + 2*e2 - th - 23*k + 22*loss + R - fw - 41*x + 23*sc - ep - 4*chg := by clear * - v33r; omega
  have v35r : -9 ≤ 2*(h - o - g - g1 + zd + P - wp + m + zz + e2 + R - ep + pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v32 u21) (add_le_add u28 u6)) (add_le_add (add_le_add u17 u25) (add_le_add u18 u8))) (add_le_add (add_le_add (add_le_add u9 u14) (add_le_add u15 u2)) u22))]
  have v35 : -4 ≤ h - o - g - g1 + zd + P - wp + m + zz + e2 + R - ep + pb + chg := by clear * - v35r; omega
  have v40r : -953 ≤ 159*(3*h - 2*o - g - 2*g1 + 3*zd + 2*P + 4*m + 2*zz + 3*e2 - 2*th - 32*k + 30*loss + 2*R - 2*fw - 53*x + 32*sc - 3*ep + 4*pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 118)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 115)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 158))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 140)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 148)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 127)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 101)))))) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)))]
  have v40 : -5 ≤ 3*h - 2*o - g - 2*g1 + 3*zd + 2*P + 4*m + 2*zz + 3*e2 - 2*th - 32*k + 30*loss + 2*R - 2*fw - 53*x + 32*sc - 3*ep + 4*pb - 3*chg := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 37))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 77))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 109)))))) v40)]


theorem small_exterior_leaf65 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 0)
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
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u11 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v31r : -185 ≤ 248*(h - g - 2*g1 + 2*wp + m - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 247)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 104))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 163)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 192))))]
  have v31 : 0 ≤ h - g - 2*g1 + 2*wp + m - e2 - th - 23*k + 23*loss + 2*R - 2*fw - 40*x + 23*sc + 2*pb - 4*chg := by clear * - v31r; omega
  have v30r : -1303 ≤ 248*(h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : -5 ≤ h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg := by clear * - v30r; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have v33r : -272 ≤ 167*(3*h - 3*g - 3*g1 + 4*wp + 2*m - zz - e2 - 2*th - 22*k + 22*loss + 3*R - 2*fw - 41*x + 22*sc + 2*ep + 4*pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 332)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 160))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 256)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 208)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 151))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 286)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 288))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 110)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 166)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 254))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 254))))))]
  have v33 : -1 ≤ 3*h - 3*g - 3*g1 + 4*wp + 2*m - zz - e2 - 2*th - 22*k + 22*loss + 3*R - 2*fw - 41*x + 22*sc + 2*ep + 4*pb - 3*chg := by clear * - v33r; omega
  have v32r : -396 ≤ 167*(h - 4*g + 2*wp + 2*m - zz + 2*fw - x + pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 174))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 311)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 183))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 46))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 263)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 286))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 224)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 286)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 80))))))]
  have v32 : -2 ≤ h - 4*g + 2*wp + 2*m - zz + 2*fw - x + pb + chg := by clear * - v32r; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have v35r : -2627 ≤ 448*(4*h - 9*g - 3*g1 + 7*wp + 3*m - 2*zz - 2*e2 - th - 22*k + 22*loss + 3*R - 42*x + 22*sc + 3*ep + 5*pb - chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 447)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 347))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 38)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 386)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 181))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 244)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 22))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 181)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 408))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 181)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 306)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 284))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 365)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 306)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 156))))]
  have v35 : -5 ≤ 4*h - 9*g - 3*g1 + 7*wp + 3*m - 2*zz - 2*e2 - th - 22*k + 22*loss + 3*R - 42*x + 22*sc + 3*ep + 5*pb - chg := by clear * - v35r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v37r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v37 : 1 ≤ pb := by clear * - v37r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 236)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 83))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 77)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 162))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 177)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 106)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 236)))))) (add_le_add (add_le_add v33 (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 329))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
