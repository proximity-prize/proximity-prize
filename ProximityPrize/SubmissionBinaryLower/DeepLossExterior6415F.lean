import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exterior_leaf110 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : sc = k + R - g1)
    (h5 : Vv = kr - 2 * x)
    (h6 : P = e2 + 2 * wp)
    (h7 : 0 ≤ chg)
    (h8 : g + zd ≤ wp)
    (h9 : k = 2 * kr)
    (h10 : 0 ≤ g)
    (h11 : g1 = 0)
    (h12 : zz = 1)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : pb = 0)
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 6 * H ≤ 16 * az)
    (h18 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u6 : 0 ≤ g1 - k - R + sc := by clear * - h4; omega
  have u7 : 0 ≤ kr - 2*x - Vv := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ chg := by clear * - h7; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h8; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u15 : 0 ≤ g := by clear * - h10; omega
  have u16 : 0 ≤ -g1 := by clear * - h11; omega
  have u18 : -1 ≤ -zz := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -pb := by clear * - h15; omega
  have u24 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u26 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15))))]


theorem loss_exterior_leaf111 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : g1 = H)
    (h11 : zd = 0)
    (h12 : zz = 0)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : pb = 0)
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 6 * H ≤ 16 * az)
    (h18 : o = 2 * e2 + zz)
    (h19 : 0 ≤ yd) : False := by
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
  have u17 : 0 ≤ g1 - H := by clear * - h10; omega
  have u18 : 0 ≤ -zd := by clear * - h11; omega
  have u20 : 0 ≤ -zz := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ o := by clear * - h14; omega
  have u24 : 0 ≤ -pb := by clear * - h15; omega
  have u26 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u28 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 34))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 34)))))]


theorem loss_exterior_leaf112 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : sc = k + R - g1)
    (h5 : Vv = kr - 2 * x)
    (h6 : P = e2 + 2 * wp)
    (h7 : g1 - H ≤ chg)
    (h8 : g + zd = g1 + yd)
    (h9 : k = 2 * kr)
    (h10 : 2 * H ≤ g1)
    (h11 : zd = 0)
    (h12 : zz = 0)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : pb = 0)
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 6 * H ≤ 16 * az)
    (h18 : o = 2 * e2 + zz)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u6 : 0 ≤ g1 - k - R + sc := by clear * - h4; omega
  have u7 : 0 ≤ kr - 2*x - Vv := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ -g1 + chg + H := by clear * - h7; omega
  have u13 : 0 ≤ g - g1 - yd + zd := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u16 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u17 : 0 ≤ -zd := by clear * - h11; omega
  have u19 : 0 ≤ -zz := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -pb := by clear * - h15; omega
  have u25 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u27 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 52)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 40)))))]


theorem loss_exterior_leaf113 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 0)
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
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)))]


theorem loss_exterior_leaf114 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 0)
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
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)))]


theorem loss_exterior_leaf115 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd ≤ wp)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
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
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u19 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u28 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 61)) u19) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 42))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 82))))]


theorem loss_exterior_leaf116 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 0 ≤ g1)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u30 : 0 ≤ yd := by clear * - h20; omega
  have u22 : 1 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have v32r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u22 u20)]
  have v32 : 1 ≤ pb := by clear * - v32r; omega
  have u19 : 0 ≤ o := by clear * - h13; omega
  have v33r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u26 u13) u19)]
  have v33 : 0 ≤ e2 := by clear * - v33r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u29 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u10 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have v34r : 2 ≤ 3*(-o - g + 13*g1 + 2*m - 2*k - loss - 13*R - fw - 40*x - 3*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 15)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)) u19) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)))))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 18))))]
  have v34 : 1 ≤ -o - g + 13*g1 + 2*m - 2*k - loss - 13*R - fw - 40*x - 3*ep - 5*chg := by clear * - v34r; omega
  have u4 : 0 ≤ P - 2*wp - e2 := by clear * - h2; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have v35r : 53 ≤ 79*(h + g1 + P - 2*wp - zz - 2*e2 - th - loss - fw + 2*ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v34 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 33))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 46)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 66)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 65)))))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)))]
  have v35 : 1 ≤ h + g1 + P - 2*wp - zz - 2*e2 - th - loss - fw + 2*ep + 2*pb := by clear * - v35r; omega
  have u14 : 1 ≤ zz := by clear * - h9; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v38r : 163 ≤ 68*(h - o + 15*g1 + P - wp + zz + e2 - th - 2*k - loss - 14*R - fw - 42*x - ep + 2*pb - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 67)) (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 65))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 42)))))]
  have v38 : 3 ≤ h - o + 15*g1 + P - wp + zz + e2 - th - 2*k - loss - 14*R - fw - 42*x - ep + 2*pb - 5*chg := by clear * - v38r; omega
  have v37r : 109 ≤ 68*(2*h + g + 2*g1 + 2*P - 3*wp - e2 - 2*th - loss - fw - x + 2*ep + 3*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 54))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 26)))))]
  have v37 : 2 ≤ 2*h + g + 2*g1 + 2*P - 3*wp - e2 - 2*th - loss - fw - x + 2*ep + 3*pb := by clear * - v37r; omega
  have v36r : 105 ≤ 79*(h + 14*g1 + P - 2*wp + 3*m - zz - 2*e2 - 2*th - k - 2*loss - 13*R - fw - 39*x - 4*ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 33)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 65)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 47))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 77))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 65))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 74)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 33))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 14)))))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 39)))]
  have v36 : 2 ≤ h + 14*g1 + P - 2*wp + 3*m - zz - 2*e2 - 2*th - k - 2*loss - 13*R - fw - 39*x - 4*ep + 2*pb - 4*chg := by clear * - v36r; omega
  have u6 : 0 ≤ -g + g1 + yd - zd := by clear * - h4; omega
  have v39r : 30 ≤ 7*(3*h - 2*g + 7*g1 + yd - zd + 2*P - 2*wp + 2*m - zz - 2*e2 - 3*th - 2*loss - 3*R - fw - 12*x + 2*ep + 6*pb - chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 49)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 49)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 35))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 54))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 42)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2)))))]
  have v39 : 5 ≤ 3*h - 2*g + 7*g1 + yd - zd + 2*P - 2*wp + 2*m - zz - 2*e2 - 3*th - 2*loss - 3*R - fw - 12*x + 2*ep + 6*pb - chg := by clear * - v39r; omega
  have v42r : 1 ≤ 2*(h - o - g + g1 + yd - zd + 2*P - wp + e2 - th - loss + R - 2*fw - x + ep + 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v37 u16) (add_le_add u26 u6)) (add_le_add (add_le_add u18 u13) (add_le_add u8 u4))) (add_le_add (add_le_add u23 u30) (add_le_add v33 u1)))]
  have v42 : 1 ≤ h - o - g + g1 + yd - zd + 2*P - wp + e2 - th - loss + R - 2*fw - x + ep + 2*pb := by clear * - v42r; omega
  have v43r : 245 ≤ 48*(3*h - 2*o - g + 17*g1 + yd - zd + 3*P - 3*wp + m + zz + 2*e2 - 3*th - k - 2*loss - 14*R - 2*fw - 44*x - 2*ep + 6*pb - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 27)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 35))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 25)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 25))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 19))))]
  have v43 : 6 ≤ 3*h - 2*o - g + 17*g1 + yd - zd + 3*P - 3*wp + m + zz + 2*e2 - 3*th - k - 2*loss - 14*R - 2*fw - 44*x - 2*ep + 6*pb - 5*chg := by clear * - v43r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 29)) u9) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)) u15) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 5))) (add_le_add u28 (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 29)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 12)))) v43))]


theorem loss_exterior_leaf117 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 0)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - R - pb ≤ P)
    (h15 : 0 ≤ o)
    (h16 : 2 * pb - (th - ep - h) = 1)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : 0 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u23 : 0 ≤ o := by clear * - h15; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u28 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u33 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 61)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 122)))))]


theorem loss_exterior_leaf118 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : g1 = 0)
    (h10 : zz = 0)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
    (h13 : g - R - pb ≤ P)
    (h14 : pb = 0)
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
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u15 : 0 ≤ -g1 := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -pb := by clear * - h14; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u27 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u29 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u30 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u33 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u35 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 76))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 34)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 58)))))]


theorem loss_exterior_leaf119 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : g1 = 0)
    (h10 : zz = 1)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
    (h13 : g - R - pb ≤ P)
    (h14 : pb = 0)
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
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u15 : 0 ≤ -g1 := by clear * - h9; omega
  have u17 : -1 ≤ -zz := by clear * - h10; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -pb := by clear * - h14; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u27 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u29 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u30 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u33 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u35 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 76))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 34)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 58)))))]


theorem loss_exterior_leaf120 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : g1 = H)
    (h10 : zz = 0)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
    (h13 : g - R - pb ≤ P)
    (h14 : pb = 0)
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
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u15 : 0 ≤ -g1 + H := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -pb := by clear * - h14; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u27 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u29 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u30 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u33 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u35 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add u3 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 76))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 34)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 58)))))]


theorem loss_exterior_leaf121 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 0)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
    (h13 : g - R - pb ≤ P)
    (h14 : pb = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 6 * H ≤ 16 * az)
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -pb := by clear * - h14; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u27 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u29 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u30 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u33 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u35 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add u14 u16) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 22)))))]


theorem loss_exterior_leaf122 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add u14 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 16))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 22)))))]


theorem loss_exterior_leaf123 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : -1 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u29 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u35 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v38r : 1 ≤ 4*(-2*g - zd + 2*wp + m + e2 - k + 2*kr + fw - 2*x - Vv + sc + az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 4))))))]
  have v38 : 1 ≤ -2*g - zd + 2*wp + m + e2 - k + 2*kr + fw - 2*x - Vv + sc + az := by clear * - v38r; omega
  have u33 : 0 ≤ o - zz - 2*e2 := by clear * - h20; omega
  have u20 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u8 : 0 ≤ P - 2*wp - e2 := by clear * - h4; omega
  have u27 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have v42r : 413 ≤ 186*(-2*g + 13*g1 - zd + P + wp - e2 - 3*k + kr - loss - 13*R - fw - 46*x - 3*Vv + sc + ep - 5*chg - 2*H + 11*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 185)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 116)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 172))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 138))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 180)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 180))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 90)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 67)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 164)))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 100)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 98)))))]
  have v42 : 3 ≤ -2*g + 13*g1 - zd + P + wp - e2 - 3*k + kr - loss - 13*R - fw - 46*x - 3*Vv + sc + ep - 5*chg - 2*H + 11*az := by clear * - v42r; omega
  have v40r : -1 ≤ 4*(-o - g - zd + wp + zz + 2*e2 + th + kr - 5*x - 3*Vv + sc - ep + 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6)) u21) (add_le_add u31 (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add u12 (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 4))))))]
  have v40 : 0 ≤ -o - g - zd + wp + zz + 2*e2 + th + kr - 5*x - 3*Vv + sc - ep + 3*az := by clear * - v40r; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have v43r : 251 ≤ 202*(-2*g + g1 - 2*zd + P + wp - zz - e2 - k + 2*kr - loss - R - fw - 6*x - 3*Vv + 2*sc + ep + 2*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 129)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 167)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 134))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 190))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 153)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 195)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 195)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 89)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 187)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 45)))))]
  have v43 : 2 ≤ -2*g + g1 - 2*zd + P + wp - zz - e2 - k + 2*kr - loss - R - fw - 6*x - 3*Vv + 2*sc + ep + 2*az := by clear * - v43r; omega
  have v44r : 1 ≤ 2*(-2*g + g1 - zd + wp - zz + th - k + 2*kr - R + fw - 2*x - Vv + sc - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v40 v38) (add_le_add u24 u28)) (add_le_add (add_le_add u16 u4) (add_le_add u33 u11))) (add_le_add (add_le_add (add_le_add u27 u19) (add_le_add u17 u5)) u2))]
  have v44 : 1 ≤ -2*g + g1 - zd + wp - zz + th - k + 2*kr - R + fw - 2*x - Vv + sc - pb := by clear * - v44r; omega
  have u6 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u10 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have v46r : 45 ≤ 19*(-h - 2*g + 2*g1 - zd + 2*P + wp - 2*zz + th - 3*k + 4*kr - loss - 2*R - fw - 5*x + 2*sc - 2*pb - az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left v43 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 74)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 30))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 66)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 72)))))]
  have v46 : 3 ≤ -h - 2*g + 2*g1 - zd + 2*P + wp - 2*zz + th - 3*k + 4*kr - loss - 2*R - fw - 5*x + 2*sc - 2*pb - az := by clear * - v46r; omega
  have v47r : 50 ≤ 19*(-h - 2*g + 12*g1 + 2*P + wp - zz + th - 4*k + 2*kr - loss - 12*R - fw - 44*x - 3*Vv + 2*sc - 4*chg - 4*H + 18*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 72))) (add_le_add (mul_le_mul_of_nonneg_left v43 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 46))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 46))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 70)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 4)))))]
  have v47 : 3 ≤ -h - 2*g + 12*g1 + 2*P + wp - zz + th - 4*k + 2*kr - loss - 12*R - fw - 44*x - 3*Vv + 2*sc - 4*chg - 4*H + 18*az := by clear * - v47r; omega
  have u25 : 0 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have v52r : 23 ≤ 11*(-2*g + 19*g1 + zd + P - 2*zz + th - 5*k - 19*R + fw - 51*x + 2*Vv + sc - 7*chg - 4*H + 9*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left v46 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 11)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8))))))]
  have v52 : 3 ≤ -2*g + 19*g1 + zd + P - 2*zz + th - 5*k - 19*R + fw - 51*x + 2*Vv + sc - 7*chg - 4*H + 9*az := by clear * - v52r; omega
  have v54r : 4 ≤ 7*(-g + zd + wp + m - 2*zz - e2 - k - loss - fw + 4*x + 3*Vv + ep + pb - 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v46 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 11)) u20) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 11)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2))))]
  have v54 : 1 ≤ -g + zd + wp + m - 2*zz - e2 - k - loss - fw + 4*x + 3*Vv + ep + pb - 3*az := by clear * - v54r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 121))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 38)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 19))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 15)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 16)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 61)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 46)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 49)) v52) (mul_le_mul_of_nonneg_left v54 (by decide : (0 : ℤ) ≤ 15)))))]


theorem loss_exterior_leaf124 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add u14 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 16))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 22)))))]


theorem loss_exterior_leaf125 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 61))) (add_le_add u20 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exterior_leaf126 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - m = 1)
    (h10 : g1 = 0)
    (h11 : zz = 0)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - R - pb ≤ P)
    (h15 : 0 ≤ th - ep - h)
    (h16 : 2 * pb - (th - ep - h) = 1)
    (h17 : fw = wp + (R - g1))
    (h18 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h19 : 6 * H ≤ 16 * az)
    (h20 : loss ≤ 2 * m - th)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g)
    (h23 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -g1 := by clear * - h10; omega
  have u19 : 0 ≤ -zz := by clear * - h11; omega
  have u21 : 0 ≤ h := by clear * - h12; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u24 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u25 : 0 ≤ -h + th - ep := by clear * - h15; omega
  have u26 : -1 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u28 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u30 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u32 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u33 : 0 ≤ 2*m - th - loss := by clear * - h20; omega
  have u34 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u36 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u38 : 0 ≤ zd := by clear * - h23; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 76))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 50)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 55)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 58))))))]


theorem loss_exterior_leaf127 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : -1 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u25 : 1 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  have u29 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u35 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v38r : 1 ≤ 4*(-2*g - zd + 2*wp + m + e2 - k + 2*kr + fw - 2*x - Vv + sc + az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 4))))))]
  have v38 : 1 ≤ -2*g - zd + 2*wp + m + e2 - k + 2*kr + fw - 2*x - Vv + sc + az := by clear * - v38r; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have v39r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u24 u23)]
  have v39 : 0 ≤ -h + th - ep - pb := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 254))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 37))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 86))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 23)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 22)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 85)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 8))) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 186)))))]


theorem loss_exterior_leaf128 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add u14 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 16))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 22)))))]


theorem loss_exterior_leaf129 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ th - ep - h)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add u14 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 16))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 22)))))]


theorem loss_exterior_leaf130 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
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
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ yd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_exterior_leaf131 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 1)
    (h8 : 0 ≤ m)
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ -pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  have u20 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have v25r : -1 ≤ 2*(o - zz - e2) := by linarith only [(add_le_add (add_le_add u20 u11) u16)]
  have v25 : 0 ≤ o - zz - e2 := by clear * - v25r; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 0 ≤ m := by clear * - h8; omega
  have v26r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u10 u13)]
  have v26 : 1 ≤ ep := by clear * - v26r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v27r : 17 ≤ 14*(13*g1 - 2*k - 13*R - 39*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)))]
  have v27 : 2 ≤ 13*g1 - 2*k - 13*R - 39*x - ep - 5*chg := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 52)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 4))))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
