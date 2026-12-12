import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_exterior_leaf66 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 0)
    (h7 : zz = 0)
    (h8 : 0 ≤ h)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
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
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ h := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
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
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u17 : 0 ≤ m := by clear * - h10; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v32r : -1009 ≤ 156*(h - 2*g - 2*g1 + 3*wp - zz - 23*k + 23*loss + 2*R - fw - 40*x + 23*sc + 2*ep + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 308)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 226)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 128)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 118)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 98))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 292)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 307))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 292))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 292)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 76)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 302))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 71)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 116))))]
  have v32 : -6 ≤ h - 2*g - 2*g1 + 3*wp - zz - 23*k + 23*loss + 2*R - fw - 40*x + 23*sc + 2*ep + pb - 4*chg := by clear * - v32r; omega
  have v33r : 1 ≤ 2*(h + m - zz - e2 - th - loss - fw + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u11 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) u17)))]
  have v33 : 1 ≤ h + m - zz - e2 - th - loss - fw + ep + pb := by clear * - v33r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have v39r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u19 u20)]
  have v39 : 0 ≤ -h + th - ep - pb := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 37))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 58)))))) (add_le_add (add_le_add v32 (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 77))))]


theorem small_exterior_leaf67 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 0 ≤ g)
    (h8 : g1 = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ yd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)))))]


theorem small_exterior_leaf68 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 0 ≤ g)
    (h8 : g1 = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ yd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)))))]


theorem small_exterior_leaf69 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 0 ≤ g)
    (h7 : g1 = 8)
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
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g := by clear * - h6; omega
  have u12 : 8 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u25 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exterior_leaf70 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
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
  have u7 : 0 ≤ chg := by clear * - h4; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exterior_leaf71 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : 0 ≤ g1)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 12)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 28))))]


theorem small_exterior_leaf72 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 0)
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
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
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


theorem small_exterior_leaf73 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 8)
    (h9 : zd = 0)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 8 ≤ g1 := by clear * - h8; omega
  have u15 : 0 ≤ -zd := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u20 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ o := by clear * - h14; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u27 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u28 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u33 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 224))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 152)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 36)))) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 248))))]


theorem small_exterior_leaf74 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : 16 ≤ g1)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 12)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 28))))]


theorem small_exterior_leaf75 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : 0 ≤ g1)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd)
    (h21 : yy = 0) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u15 : 0 ≤ g1 := by clear * - h9; omega
  have u16 : 0 ≤ -zz := by clear * - h10; omega
  have u18 : 0 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u33 : 0 ≤ yd := by clear * - h20; omega
  have u34 : 0 ≤ -yy := by clear * - h21; omega
  have u24 : 1 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have v38r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u24 u22)]
  have v38 : 1 ≤ pb := by clear * - v38r; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u26 : 0 ≤ -a - m + th - 2*R := by clear * - h16; omega
  have u7 : 0 ≤ P - 2*wp - e2 := by clear * - h4; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u32 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u30 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u11 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u17 : 0 ≤ zz := by clear * - h10; omega
  have u27 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have v39r : 9 ≤ 8*(o - g + P - e2 + th - 24*k + 24*loss + fw - 39*x + 24*sc - ep + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 4)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 16)))))]
  have v39 : 2 ≤ o - g + P - e2 + th - 24*k + 24*loss + fw - 39*x + 24*sc - ep + pb - 4*chg := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 31))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 53)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 94)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 2)))))]


theorem small_exterior_leaf76 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : 0 ≤ a)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : g1 = 0)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : yy = 0) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u14 : 0 ≤ -g1 := by clear * - h9; omega
  have u17 : 1 ≤ zz := by clear * - h10; omega
  have u18 : 0 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u33 : 0 ≤ -yy := by clear * - h20; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u24 : 1 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have u13 : 0 ≤ a + h - 2*o - yy := by clear * - h8; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u32 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u30 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u10 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u34 : 0 ≤ yy := by clear * - h20; omega
  have u6 : 0 ≤ a := by clear * - h4; omega
  have u15 : 0 ≤ g1 := by clear * - h9; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v38r : 123 ≤ 160*(2*a - o - g + P + m - zz - e2 - 23*k + 24*loss + 3*R + fw - 40*x + 23*sc - ep + pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 159)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 148)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 154)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 118))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 148)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 155)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 154)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 148)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 112)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)))))]
  have v38 : 1 ≤ 2*a - o - g + P + m - zz - e2 - 23*k + 24*loss + 3*R + fw - 40*x + 23*sc - ep + pb - 4*chg := by clear * - v38r; omega
  have v39r : 1 ≤ 2*(a + h - o - 2*g + wp + m - zz - e2 + R - ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u25 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add u22 u16) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 2)) u6)))]
  have v39 : 1 ≤ a + h - o - 2*g + wp + m - zz - e2 + R - ep + 2*pb := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 320)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 318)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 93))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 101)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 192))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 159))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 192)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 93))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 376)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 93))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 101)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 8)))) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 60))))]


theorem small_exterior_leaf77 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : g1 = 8)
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
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd)
    (h21 : yy = 0) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u15 : 8 ≤ g1 := by clear * - h8; omega
  have u16 : 0 ≤ -zz := by clear * - h9; omega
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
  have u35 : 0 ≤ -yy := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 6)))))]


theorem small_exterior_leaf78 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : 16 ≤ g1)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : g - R - pb ≤ P)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd)
    (h21 : yy = 0) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u15 : 16 ≤ g1 := by clear * - h9; omega
  have u16 : 0 ≤ -zz := by clear * - h10; omega
  have u18 : 0 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u33 : 0 ≤ yd := by clear * - h20; omega
  have u34 : 0 ≤ -yy := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 16)))))]


theorem small_exterior_leaf79 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : g1 = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : yy = 1) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u15 : 0 ≤ -g1 := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u32 : -1 ≤ -yy := by clear * - h20; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u7 : 0 ≤ P - 2*wp - e2 := by clear * - h4; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u16 : 0 ≤ g1 := by clear * - h9; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  have v34r : 1 ≤ 24*(P - k + loss - 2*x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)))))]
  have v34 : 1 ≤ P - k + loss - 2*x + sc := by clear * - v34r; omega
  have u13 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u33 : 1 ≤ yy := by clear * - h20; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have v35r : 1 ≤ 2*(2*o + g + yy - th + R + ep) := by linarith only [(add_le_add (add_le_add (add_le_add u13 u25) (add_le_add u29 u12)) (add_le_add (add_le_add u33 u17) u21))]
  have v35 : 1 ≤ 2*o + g + yy - th + R + ep := by clear * - v35r; omega
  have u24 : 1 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have v36r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u24 u22)]
  have v36 : 1 ≤ pb := by clear * - v36r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4)) u3) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) u17) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) u20))) (add_le_add (add_le_add (add_le_add u23 (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u32 (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add v35 v36)))]


theorem small_exterior_leaf80 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : g1 = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : yy = 1) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u15 : 0 ≤ -g1 := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u28 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u32 : -1 ≤ -yy := by clear * - h20; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u7 : 0 ≤ P - 2*wp - e2 := by clear * - h4; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u16 : 0 ≤ g1 := by clear * - h9; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  have v34r : 1 ≤ 24*(P - k + loss - 2*x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)))))]
  have v34 : 1 ≤ P - k + loss - 2*x + sc := by clear * - v34r; omega
  have u13 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u25 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u33 : 1 ≤ yy := by clear * - h20; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have v35r : 1 ≤ 2*(2*o + g + yy - th + R + ep) := by linarith only [(add_le_add (add_le_add (add_le_add u13 u25) (add_le_add u29 u12)) (add_le_add (add_le_add u33 u17) u21))]
  have v35 : 1 ≤ 2*o + g + yy - th + R + ep := by clear * - v35r; omega
  have u24 : 1 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have v36r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u24 u22)]
  have v36 : 1 ≤ pb := by clear * - v36r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4)) u3) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) u17) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) u20))) (add_le_add (add_le_add (add_le_add u23 (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u32 (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add v35 v36)))]


theorem small_exterior_leaf81 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : g1 = 8)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd)
    (h21 : yy = 1) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u16 : 8 ≤ g1 := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u20 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ a + m - th + 2*R := by clear * - h16; omega
  have u29 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u32 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u34 : 0 ≤ yd := by clear * - h20; omega
  have u35 : -1 ≤ -yy := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 16)))))]


theorem small_exterior_leaf82 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : 16 ≤ g1)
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
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd)
    (h21 : yy = 1) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u14 : 16 ≤ g1 := by clear * - h8; omega
  have u15 : 0 ≤ -zz := by clear * - h9; omega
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
  have u34 : -1 ≤ -yy := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 6)))))]


theorem small_exterior_leaf83 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd ≤ wp)
    (h6 : g1 = 0)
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
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ -pb := by clear * - h11; omega
  have u20 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u26 : 0 ≤ zd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 96)))))) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 184)))]


theorem small_exterior_leaf84 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : g + zd ≤ wp)
    (h8 : g1 = 8)
    (h9 : zd = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u13 : 8 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zd := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ -pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 32))))))]


theorem small_exterior_leaf85 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : g + zd ≤ wp)
    (h8 : 16 ≤ g1)
    (h9 : zd = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u12 : 16 ≤ g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zd := by clear * - h9; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 32))))))]


theorem small_exterior_leaf86 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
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


theorem small_exterior_leaf87 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : 0 ≤ g)
    (h9 : g1 = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : th ≤ 2 * m)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g := by clear * - h8; omega
  have u13 : 0 ≤ -g1 := by clear * - h9; omega
  have u15 : 0 ≤ h := by clear * - h10; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 0 ≤ o := by clear * - h13; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u26 : 0 ≤ 2*m - th := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 10))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 8)))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
