import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_three_leaf22 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 16 ≤ g1)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 16 ≤ g1 := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u27 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 11))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 23)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 11)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 46))))]


theorem small_three_leaf23 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : 2 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ g := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 2 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 224))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 153)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 108)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 216)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 224)))))]


theorem small_three_leaf24 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : 2 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ g := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 2 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 224))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 108)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 216)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 224)))))]


theorem small_three_leaf25 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 0 ≤ g)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd)
    (h16 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  have u25 : 0 ≤ zd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 24)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 16)))]


theorem small_three_leaf26 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 1)
    (h9 : 2 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 2 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 56))))]


theorem small_three_leaf27 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ m := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 88)))]


theorem small_three_leaf28 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : g1 - 8 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : 0 ≤ g)
    (h9 : zz = 1)
    (h10 : 2 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 2 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u21 : 0 ≤ a + m - th + 2*R := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ yd := by clear * - h18; omega
  have u30 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 69)))))]


theorem small_three_leaf29 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : m ≤ 2 * th)
    (h9 : ep ≤ th - m)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u14 : 0 ≤ -m + 2*th := by clear * - h8; omega
  have u15 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u17 : 0 ≤ g1 - wp - R + fw := by clear * - h10; omega
  have u18 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u23 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 64)) u9) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 32))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 64)))))]


theorem small_three_leaf30 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ o)
    (h11 : ep ≤ th - m)
    (h12 : ep ≤ a + 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ o := by clear * - h10; omega
  have u18 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 76))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 64))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 38)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 76)))]


theorem small_three_leaf31 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : 0 ≤ g1)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ o)
    (h12 : ep ≤ th - m)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 76))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 38)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 76))))]


theorem small_three_leaf32 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : m ≤ 2 * th)
    (h9 : ep ≤ th - m)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : -1 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u14 : 0 ≤ -m + 2*th := by clear * - h8; omega
  have u15 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u17 : 0 ≤ g1 - wp - R + fw := by clear * - h10; omega
  have u18 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u23 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 64)) u9) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 32))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 64)))))]


theorem small_three_leaf33 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = 8)
    (h9 : zd = 0)
    (h10 : zz = 1)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : th ≤ 2 * m)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 8 ≤ g1 := by clear * - h8; omega
  have u15 : 0 ≤ -zd := by clear * - h9; omega
  have u17 : -1 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u21 : 0 ≤ o := by clear * - h12; omega
  have u22 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u29 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u30 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 70)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 3)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 94))))]


theorem small_three_leaf34 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = 8)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 8 ≤ g1 := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u20 : 0 ≤ o := by clear * - h12; omega
  have u21 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 164))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 164))))]


theorem small_three_leaf35 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : 0 ≤ o)
    (h11 : ep ≤ a + 2 * R)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2 * m - th)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ wp)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ zd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u17 : 0 ≤ o := by clear * - h10; omega
  have u18 : 0 ≤ a + 2*R - ep := by clear * - h11; omega
  have u20 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ wp := by clear * - h15; omega
  have u25 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u27 : 0 ≤ zd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 160))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 80))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 71))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 116)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 68)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 208))))]


theorem small_three_leaf36 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 1)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : 0 ≤ o)
    (h12 : ep ≤ a + 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ m := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 69))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 88))))))]


theorem small_three_leaf37 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 1)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ m := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))))) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 88)))]


theorem small_three_leaf38 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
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
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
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


theorem small_three_leaf39 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
    (h9 : 2 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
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
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 2 ≤ h := by clear * - h9; omega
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


theorem small_three_leaf40 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
    (h9 : 2 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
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
  have u12 : 0 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 2 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 32)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 96))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 184))))]


theorem small_three_leaf41 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g1 = 0)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : -1 ≤ -a := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 := by clear * - h6; omega
  have u12 : 0 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ a + m - th + 2*R := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u27 : 0 ≤ wp := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 14)))))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 6))))]


theorem small_three_leaf42 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 2 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 2 * pb - (th - ep - h) = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : th ≤ 2 * m)
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 1 ≤ a := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ -g1 := by clear * - h7; omega
  have u15 : 0 ≤ zz := by clear * - h8; omega
  have u16 : 2 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u26 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u29 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 64))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 128)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 64))))]


theorem small_three_leaf43 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+64)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : a = 1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 2 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 2 * pb - (th - ep - h) = 1)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : th ≤ 2 * m)
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 65 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 1 ≤ a := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h5; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ -g1 := by clear * - h7; omega
  have u15 : 0 ≤ zz := by clear * - h8; omega
  have u16 : 2 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u26 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u29 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 64))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 128)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 64))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
