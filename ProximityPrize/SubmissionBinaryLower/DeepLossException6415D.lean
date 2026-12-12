import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exception_leaf66 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : pb = 0)
    (h12 : ep ≤ th - m)
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have u16 : 0 ≤ -pb := by clear * - h11; omega
  have u18 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u19 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 7)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)))]


theorem loss_exception_leaf67 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_exception_leaf68 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)))]


theorem loss_exception_leaf69 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : sc = k + R - g1)
    (h5 : Vv = kr - 2 * x)
    (h6 : P = e2 + 2 * wp)
    (h7 : 0 ≤ chg)
    (h8 : wp = g + zd)
    (h9 : k = 2 * kr)
    (h10 : 2 * ep - m = 1)
    (h11 : zz = 1)
    (h12 : loss = -(o + 2 * fw))
    (h13 : 0 ≤ o)
    (h14 : ep ≤ th - m)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 6 * H ≤ 16 * az)
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u6 : 0 ≤ g1 - k - R + sc := by clear * - h4; omega
  have u7 : 0 ≤ kr - 2*x - Vv := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ chg := by clear * - h7; omega
  have u13 : 0 ≤ -g - zd + wp := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u17 : 1 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : -1 ≤ -zz := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ o := by clear * - h13; omega
  have u23 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u26 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u28 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u29 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u32 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u34 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 324))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 82)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 85)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 120)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 121)))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 4)))))]


theorem loss_exception_leaf70 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = H)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : ep ≤ th - m)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g1 - H := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ -pb := by clear * - h13; omega
  have u22 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 110))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 83))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 54)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 83))) (add_le_add u28 (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 110)))))]


theorem loss_exception_leaf71 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exception_leaf72 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exception_leaf73 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 1)
    (h9 : 0 ≤ m)
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have v25r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u20 u12) u17)]
  have v25 : 0 ≤ e2 := by clear * - v25r; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have v26r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u11 u14)]
  have v26 : 1 ≤ ep := by clear * - v26r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 28)))))) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 26)))]


theorem loss_exception_leaf74 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : g + zd = g1 + yd)
    (h8 : g + zd ≤ wp)
    (h9 : k = 2 * kr)
    (h10 : 2 * ep - m = 1)
    (h11 : g1 = H)
    (h12 : zd = 0)
    (h13 : zz = 1)
    (h14 : 0 ≤ h)
    (h15 : g - R - pb ≤ P)
    (h16 : 0 ≤ o)
    (h17 : 2 * pb - (th - ep - h) = 0)
    (h18 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h19 : 6 * H ≤ 16 * az)
    (h20 : th ≤ 2 * m)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g)
    (h23 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ g - g1 - yd + zd := by clear * - h7; omega
  have u13 : 0 ≤ -g - zd + wp := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u17 : 1 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ -g1 + H := by clear * - h11; omega
  have u20 : 0 ≤ -zd := by clear * - h12; omega
  have u22 : -1 ≤ -zz := by clear * - h13; omega
  have u24 : 0 ≤ h := by clear * - h14; omega
  have u25 : 0 ≤ -g + P + R + pb := by clear * - h15; omega
  have u26 : 0 ≤ o := by clear * - h16; omega
  have u27 : 0 ≤ -h + th - ep - 2*pb := by clear * - h17; omega
  have u29 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u31 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u32 : 0 ≤ 2*m - th := by clear * - h20; omega
  have u33 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u35 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u37 : 0 ≤ yd := by clear * - h23; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 38))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 38))))))]


theorem loss_exception_leaf75 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exception_leaf76 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : ep ≤ th - m)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ g1 := by clear * - h7; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u20 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have v29r : -1 ≤ 2*(o - zz - e2) := by linarith only [(add_le_add (add_le_add u25 u12) u17)]
  have v29 : 0 ≤ o - zz - e2 := by clear * - v29r; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have v30r : 3 ≤ 16*(-2*g + 2*wp - m - zz + th + R + ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9)) u17) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4)))))]
  have v30 : 1 ≤ -2*g + 2*wp - m - zz + th + R + ep := by clear * - v30r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)))))) (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_exception_leaf77 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : ep ≤ th - m)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : -1 ≤ -zz := by clear * - h9; omega
  have u14 : 0 ≤ h := by clear * - h10; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u18 : 0 ≤ o := by clear * - h13; omega
  have u19 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u21 : 0 ≤ -m + th - ep := by clear * - h15; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2)))))]


theorem loss_exception_leaf78 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : ep ≤ th - m)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : -1 ≤ -zz := by clear * - h9; omega
  have u14 : 0 ≤ h := by clear * - h10; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u18 : 0 ≤ o := by clear * - h13; omega
  have u19 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u21 : 0 ≤ -m + th - ep := by clear * - h15; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2)))))]


theorem loss_exception_leaf79 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ m)
    (h10 : 0 ≤ o)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 0)
    (h13 : o = 2 * e2 + zz) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have v23r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u9 u14)]
  have v23 : 1 ≤ ep := by clear * - v23r; omega
  have u20 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have u11 : 1 ≤ zz := by clear * - h7; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have v24r : 1 ≤ 4*(o + wp) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) u20) (add_le_add u11 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3)))]
  have v24 : 1 ≤ o + wp := by clear * - v24r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u12 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u17 : 0 ≤ g1 - wp - R + fw := by clear * - h11; omega
  have u18 : 0 ≤ -loss := by clear * - h12; omega
  have v27r : 5 ≤ 2*(14*g1 + 2*wp + e2 - 2*k - loss - 14*R - fw - 41*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 123)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 98)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 117))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 98))) (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 98)) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 108)))))]
  have v27 : 3 ≤ 14*g1 + 2*wp + e2 - 2*k - loss - 14*R - fw - 41*x - ep - 5*chg := by clear * - v27r; omega
  have v28r : -1 ≤ 2*(-o + wp + 2*e2 - loss - fw) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 2))))]
  have v28 : 0 ≤ -o + wp + 2*e2 - loss - fw := by clear * - v28r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 4)) v27)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 13))))]


theorem loss_exception_leaf80 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 1 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ th - ep - h)
    (h12 : 2 * pb - (th - ep - h) = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 1 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ -h + th - ep := by clear * - h11; omega
  have u17 : 0 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u20 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 59)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 84))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 19)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 63)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 63)))]


theorem loss_exception_leaf81 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 1 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ th - ep - h)
    (h12 : 2 * pb - (th - ep - h) = 1)
    (h13 : th - m - a = 2 * R)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : -1 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u20 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u18 : 1 ≤ h - th + ep + 2*pb := by clear * - h12; omega
  have u16 : 0 ≤ -h + th - ep := by clear * - h11; omega
  have v27r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u18 u16)]
  have v27 : 1 ≤ pb := by clear * - v27r; omega
  have u3 : 1 ≤ a := by clear * - h2; omega
  have u8 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have v28r : 1 ≤ 2*(2*m - R - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))]
  have v28 : 1 ≤ 2*m - R - 2*ep := by clear * - v28r; omega
  have u19 : 0 ≤ a + m - th + 2*R := by clear * - h13; omega
  have v32r : 6 ≤ 5*(a + h + m - th + R + pb) := by linarith only [(add_le_add (add_le_add (add_le_add v28 (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3)) v27))]
  have v32 : 2 ≤ a + h + m - th + R + pb := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 8)))))) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 14)))]


theorem loss_exception_leaf82 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 1 ≤ a)
    (h6 : P = e2 + 2 * wp)
    (h7 : 0 ≤ chg)
    (h8 : wp = g + zd)
    (h9 : k = 2 * kr)
    (h10 : g1 = H)
    (h11 : zd = 0)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - R - pb ≤ P)
    (h15 : pb = 0)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h19 : 6 * H ≤ 16 * az)
    (h20 : loss ≤ 2 * m - th)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 1 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ chg := by clear * - h7; omega
  have u12 : 0 ≤ g + zd - wp := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u16 : 0 ≤ -g1 + H := by clear * - h10; omega
  have u18 : 0 ≤ -zd := by clear * - h11; omega
  have u20 : -1 ≤ -zz := by clear * - h12; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u24 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u25 : 0 ≤ -pb := by clear * - h15; omega
  have u28 : 0 ≤ -a - m + th - 2*R := by clear * - h16; omega
  have u29 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u31 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u33 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u34 : 0 ≤ 2*m - th - loss := by clear * - h20; omega
  have u35 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u37 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add u3 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 94)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 78)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 94)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 94)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 34))) (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 17)))))]


theorem loss_exception_leaf83 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 1 ≤ a)
    (h6 : P = e2 + 2 * wp)
    (h7 : 0 ≤ chg)
    (h8 : wp = g + zd)
    (h9 : k = 2 * kr)
    (h10 : 2 * ep - m = 0)
    (h11 : g1 = H)
    (h12 : zd = 0)
    (h13 : zz = 1)
    (h14 : 0 ≤ h)
    (h15 : loss = -(o + 2 * fw))
    (h16 : g - R - pb ≤ P)
    (h17 : 2 * pb - (th - ep - h) = 0)
    (h18 : th - m - a = 2 * R)
    (h19 : fw = wp + (R - g1))
    (h20 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h21 : 6 * H ≤ 16 * az)
    (h22 : loss ≤ 2 * m - th)
    (h23 : o = 2 * e2 + zz)
    (h24 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 1 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ chg := by clear * - h7; omega
  have u13 : 0 ≤ -g - zd + wp := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u17 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ -g1 + H := by clear * - h11; omega
  have u20 : 0 ≤ -zd := by clear * - h12; omega
  have u22 : -1 ≤ -zz := by clear * - h13; omega
  have u24 : 0 ≤ h := by clear * - h14; omega
  have u26 : 0 ≤ o + loss + 2*fw := by clear * - h15; omega
  have u27 : 0 ≤ -g + P + R + pb := by clear * - h16; omega
  have u28 : 0 ≤ -h + th - ep - 2*pb := by clear * - h17; omega
  have u31 : 0 ≤ -a - m + th - 2*R := by clear * - h18; omega
  have u32 : 0 ≤ -g1 + wp + R - fw := by clear * - h19; omega
  have u34 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h20; omega
  have u36 : 0 ≤ -3*H + 8*az := by clear * - h21; omega
  have u37 : 0 ≤ 2*m - th - loss := by clear * - h22; omega
  have u38 : 0 ≤ -o + zz + 2*e2 := by clear * - h23; omega
  have u40 : 0 ≤ o + 2*g - th := by clear * - h24; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 486))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 188)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 54))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 81))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 78)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 95))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 94)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 51)))))) (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 188)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 94))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 102)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 149))))) (mul_le_mul_of_nonneg_left u40 (by decide : (0 : ℤ) ≤ 98))))]


theorem loss_exception_leaf84 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 1 ≤ a)
    (h6 : P = e2 + 2 * wp)
    (h7 : 0 ≤ chg)
    (h8 : wp = g + zd)
    (h9 : k = 2 * kr)
    (h10 : 2 * ep - m = 0)
    (h11 : g1 = H)
    (h12 : zd = 0)
    (h13 : zz = 1)
    (h14 : 0 ≤ h)
    (h15 : loss = -(o + 2 * fw))
    (h16 : g - R - pb ≤ P)
    (h17 : 2 * pb - (th - ep - h) = 1)
    (h18 : th - m - a = 2 * R)
    (h19 : fw = wp + (R - g1))
    (h20 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h21 : 6 * H ≤ 16 * az)
    (h22 : loss ≤ 2 * m - th)
    (h23 : o = 2 * e2 + zz)
    (h24 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ chg := by clear * - h7; omega
  have u12 : 0 ≤ g + zd - wp := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u17 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ -g1 + H := by clear * - h11; omega
  have u21 : 0 ≤ zd := by clear * - h12; omega
  have u22 : -1 ≤ -zz := by clear * - h13; omega
  have u24 : 0 ≤ h := by clear * - h14; omega
  have u26 : 0 ≤ o + loss + 2*fw := by clear * - h15; omega
  have u27 : 0 ≤ -g + P + R + pb := by clear * - h16; omega
  have u28 : -1 ≤ -h + th - ep - 2*pb := by clear * - h17; omega
  have u31 : 0 ≤ -a - m + th - 2*R := by clear * - h18; omega
  have u32 : 0 ≤ -g1 + wp + R - fw := by clear * - h19; omega
  have u34 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h20; omega
  have u36 : 0 ≤ -3*H + 8*az := by clear * - h21; omega
  have u37 : 0 ≤ 2*m - th - loss := by clear * - h22; omega
  have u38 : 0 ≤ -o + zz + 2*e2 := by clear * - h23; omega
  have u41 : 0 ≤ -o - 2*g + th := by clear * - h24; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u35 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h20; omega
  have u29 : 1 ≤ h - th + ep + 2*pb := by clear * - h17; omega
  have u30 : 0 ≤ a + m - th + 2*R := by clear * - h18; omega
  have u25 : 0 ≤ -o - loss - 2*fw := by clear * - h15; omega
  have u39 : 0 ≤ o - zz - 2*e2 := by clear * - h23; omega
  have u16 : 0 ≤ m - 2*ep := by clear * - h10; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u13 : 0 ≤ -g - zd + wp := by clear * - h8; omega
  have u19 : 0 ≤ g1 - H := by clear * - h11; omega
  have u33 : 0 ≤ g1 - wp - R + fw := by clear * - h19; omega
  have u23 : 1 ≤ zz := by clear * - h13; omega
  have u8 : 1 ≤ a := by clear * - h5; omega
  have u20 : 0 ≤ -zd := by clear * - h12; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have v42r : 3083 ≤ 188*(a + h - o - 2*g - 2*zd + wp + 2*m + zz - th + k - kr - loss + 2*R - fw - 3*x - 2*Vv - ep + pb - 2*H + 11*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 335))) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 364)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 188)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 322)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 302))) (add_le_add (mul_le_mul_of_nonneg_left u41 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u39 (by decide : (0 : ℤ) ≤ 134)) (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 74))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 282)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 364)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 336)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 188)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 228)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 146))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 52)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 361)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 268))) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 340)))))]
  have v42 : 17 ≤ a + h - o - 2*g - 2*zd + wp + 2*m + zz - th + k - kr - loss + 2*R - fw - 3*x - 2*Vv - ep + pb - 2*H + 11*az := by clear * - v42r; omega
  have v69r : 1 ≤ 2*(7*g1 - k - kr - 7*R - 21*x - 3*chg) := by linarith only [(add_le_add u0 u15)]
  have v69 : 1 ≤ 7*g1 - k - kr - 7*R - 21*x - 3*chg := by clear * - v69r; omega
  have u40 : 0 ≤ o + 2*g - th := by clear * - h24; omega
  have v70r : 1 ≤ 3*(a + o - zd + 2*wp + m - th + 2*R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u28 (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) u39)) (add_le_add (add_le_add u16 (mul_le_mul_of_nonneg_left u40 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add u23 u8) (add_le_add u24 u20)))]
  have v70 : 1 ≤ a + o - zd + 2*wp + m - th + 2*R - ep := by clear * - v70r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 1250)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 146))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 422)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 202)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 138)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 266))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 266))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 202)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 386)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 97)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 137)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 202))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 105)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 427)))))) (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 266)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 146))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 129)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 524)) (mul_le_mul_of_nonneg_left u41 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v69 (by decide : (0 : ℤ) ≤ 46))))) (mul_le_mul_of_nonneg_left v70 (by decide : (0 : ℤ) ≤ 419))))]


theorem loss_exception_leaf85 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : pb = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -pb := by clear * - h15; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 22)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 62))))]


theorem loss_exception_leaf86 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exception_leaf87 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = H)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : 0 ≤ m)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : th - m - a = 2 * R)
    (h16 : 0 ≤ a + zz + 4 * sc)
    (h17 : th ≤ 2 * m)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ g1 - H := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ m := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u25 : 0 ≤ a + zz + 4*sc := by clear * - h16; omega
  have u26 : 0 ≤ 2*m - th := by clear * - h17; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u31 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 100)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 25))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 19)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 100)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 118)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 50)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 136))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
