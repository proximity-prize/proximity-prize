import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_one_leaf44 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = 8)
    (h9 : zz = 1)
    (h10 : (-1) ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ m)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : (-1) ≤ o)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 8 ≤ g1 := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : -1 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ m := by clear * - h12; omega
  have u21 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 40)))))]


theorem small_one_leaf45 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : (-1) ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h - 1)
    (h13 : 2 * pb - (th - ep - h - 1) = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th + 2)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : -1 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 1 ≤ -h + th - ep := by clear * - h12; omega
  have u20 : 1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 32)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 96))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 184))))]


theorem small_one_leaf46 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : (-1) ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h - 1)
    (h13 : 2 * pb - (th - ep - h - 1) = 1)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th + 2)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : -1 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 1 ≤ -h + th - ep := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 32)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 96))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 184))))]


theorem small_one_leaf47 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : zd = 0)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - 1 - R - pb ≤ P)
    (h11 : (-1) ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ -zd := by clear * - h7; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : -1 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 24))))))]


theorem small_one_leaf48 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : (-1) ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : (-1) ≤ o)
    (h14 : 2 * pb - (th - ep - h - 1) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th + 2)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ g := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : -1 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : -1 ≤ o := by clear * - h13; omega
  have u21 : 1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 224))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 153)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 108)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 216)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 224)))))]


theorem small_one_leaf49 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep - m = 1)
    (h8 : 16 ≤ g1)
    (h9 : zd = 0)
    (h10 : zz = 1)
    (h11 : (-1) ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : (-1) ≤ o)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zd := by clear * - h9; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u18 : -1 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 224))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 177)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 36)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 248))))]


theorem small_one_leaf50 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 0 ≤ g)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : (-1) ≤ o)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 16 ≤ g1 := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40)))]


theorem small_one_leaf51 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : 16 ≤ g1)
    (h9 : zd = 0)
    (h10 : zz = 1)
    (h11 : (-1) ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : (-1) ≤ o)
    (h15 : 2 * pb - (th - ep - h - 1) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : th ≤ 2 * m)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zd := by clear * - h9; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u18 : -1 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u23 : 1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 9)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 46))))]


theorem small_one_leaf52 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : 16 ≤ g1)
    (h9 : zd = 0)
    (h10 : zz = 1)
    (h11 : (-1) ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : (-1) ≤ o)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zd := by clear * - h9; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u18 : -1 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 248))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 177)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 36)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 248))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
