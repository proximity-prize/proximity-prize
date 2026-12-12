import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exception_leaf88 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 22)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 62))))]


theorem loss_exception_leaf89 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 0 ≤ th - ep - h)
    (h16 : 2 * pb - (th - ep - h) = 0)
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
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 0 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h15; omega
  have u23 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u32 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 69)))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exception_leaf90 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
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


theorem loss_exception_leaf91 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : pb = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 1 ≤ a := by clear * - h3; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 83))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 86))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 80)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 83))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 43))))]


theorem loss_exception_leaf92 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : 1 ≤ a)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 1 ≤ a := by clear * - h4; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u8 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u13 : -1 ≤ -zz := by clear * - h10; omega
  have u15 : 0 ≤ h := by clear * - h11; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u19 : 0 ≤ o := by clear * - h14; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h16; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add u19 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 55)))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exception_leaf93 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : 1 ≤ a)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 1 ≤ a := by clear * - h4; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u8 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u13 : -1 ≤ -zz := by clear * - h10; omega
  have u15 : 0 ≤ h := by clear * - h11; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u19 : 0 ≤ o := by clear * - h14; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h16; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add u19 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 55)))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exception_leaf94 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ g := by clear * - h7; omega
  have u11 : 0 ≤ -g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 78)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 45))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6))))]


theorem loss_exception_leaf95 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = 0)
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
    (h19 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 1 ≤ a := by clear * - h3; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u7 : 0 ≤ chg := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 0 ≤ o := by clear * - h13; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56)) u19) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_exception_leaf96 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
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
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u18 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 84))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 63)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42)))]


theorem loss_exception_leaf97 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - m = 1)
    (h10 : g1 = H)
    (h11 : zz = 1)
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : g - R - pb ≤ P)
    (h15 : pb = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u15 : -1 ≤ m - 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -g1 + H := by clear * - h10; omega
  have u19 : -1 ≤ -zz := by clear * - h11; omega
  have u22 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u24 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u25 : 0 ≤ -pb := by clear * - h15; omega
  have u27 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u29 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u31 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u32 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u33 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u35 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u37 : 0 ≤ zd := by clear * - h22; omega
  have u9 : 0 ≤ P - 2*wp - e2 := by clear * - h5; omega
  have u21 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u23 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u11 : 0 ≤ g + zd - wp := by clear * - h7; omega
  have u20 : 1 ≤ zz := by clear * - h11; omega
  have u26 : 0 ≤ pb := by clear * - h15; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have v38r : 17 ≤ 3*(-o - g1 + zd + P - wp + m + zz + e2 - loss + R - fw + pb + H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u9 u21) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) u23) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add u27 u20) (add_le_add u26 u3)) u37))]
  have v38 : 6 ≤ -o - g1 + zd + P - wp + m + zz + e2 - loss + R - fw + pb + H := by clear * - v38r; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have v39r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u16 u23)]
  have v39 : 1 ≤ -m + th + ep := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 19)) v38) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 22)))))]


theorem loss_exception_leaf98 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : g1 = H)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : m ≤ 2 * th)
    (h15 : g - R - pb ≤ P)
    (h16 : 2 * pb - (th - ep - h) = 0)
    (h17 : fw = wp + (R - g1))
    (h18 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h19 : 6 * H ≤ 16 * az)
    (h20 : loss ≤ 2 * m - th)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g)
    (h23 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u15 : -1 ≤ m - 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -g1 + H := by clear * - h10; omega
  have u19 : -1 ≤ -zz := by clear * - h11; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u25 : 0 ≤ -g + P + R + pb := by clear * - h15; omega
  have u26 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u28 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u30 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u32 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u33 : 0 ≤ 2*m - th - loss := by clear * - h20; omega
  have u34 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u36 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u38 : 0 ≤ zd := by clear * - h23; omega
  have u24 : 0 ≤ -m + 2*th := by clear * - h14; omega
  have u21 : 0 ≤ h := by clear * - h12; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have v40r : 1 ≤ 4*(-m + 2*th - pb) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) u16))]
  have v40 : 1 ≤ -m + 2*th - pb := by clear * - v40r; omega
  have v41r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u24 u16)]
  have v41 : 1 ≤ -m + th + ep := by clear * - v41r; omega
  have u31 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h18; omega
  have u22 : 0 ≤ -o - loss - 2*fw := by clear * - h13; omega
  have u37 : 0 ≤ -o - 2*g + th := by clear * - h22; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u20 : 1 ≤ zz := by clear * - h11; omega
  have u29 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have v42r : 11 ≤ 8*(-2*o - 2*g - zd - wp + 2*zz + e2 + th + k + kr - loss - 4*x - 3*Vv + ep + 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 6)) u12) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))))]
  have v42 : 2 ≤ -2*o - 2*g - zd - wp + 2*zz + e2 + th + k + kr - loss - 4*x - 3*Vv + ep + 3*az := by clear * - v42r; omega
  have u6 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have v45r : 16 ≤ 5*(-2*o - 4*g - g1 - 2*zd - m + 3*zz + e2 + 3*th + k + kr + R + fw - 3*x - 3*Vv + ep - pb + 4*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u26 (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) u14) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u21 (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 3)))))) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)))]
  have v45 : 4 ≤ -2*o - 4*g - g1 - 2*zd - m + 3*zz + e2 + 3*th + k + kr + R + fw - 3*x - 3*Vv + ep - pb + 4*az := by clear * - v45r; omega
  have u27 : 0 ≤ h - th + ep + 2*pb := by clear * - h16; omega
  have u35 : 0 ≤ o - zz - 2*e2 := by clear * - h21; omega
  have u10 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v47r : 579 ≤ 128*(h - o - 2*g + 13*g1 + zd + 2*wp + zz + 2*e2 - 4*k + 2*kr - loss - 13*R - 40*x + Vv + 3*ep + 2*pb - 5*chg - 2*H + 7*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 127)) (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 94))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 114)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 37))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 91))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 103)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 88)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 106)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 77)))))]
  have v47 : 5 ≤ h - o - 2*g + 13*g1 + zd + 2*wp + zz + 2*e2 - 4*k + 2*kr - loss - 13*R - 40*x + Vv + 3*ep + 2*pb - 5*chg - 2*H + 7*az := by clear * - v47r; omega
  have v46r : 61 ≤ 128*(h - g1 + wp - zz - e2 - loss + R - 2*fw + ep + az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 91))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 37))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 116)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 114))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 84))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 51)))))]
  have v46 : 1 ≤ h - g1 + wp - zz - e2 - loss + R - 2*fw + ep + az := by clear * - v46r; omega
  have v48r : 55 ≤ 26*(h - 2*g - 2*g1 - zd + wp - m - e2 + th + k + kr + 2*R - x - Vv - sc + 2*ep + pb + 2*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v47 (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 23))) (add_le_add u32 (mul_le_mul_of_nonneg_left v46 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left v41 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add u6 (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 35)))))]
  have v48 : 3 ≤ h - 2*g - 2*g1 - zd + wp - m - e2 + th + k + kr + 2*R - x - Vv - sc + 2*ep + pb + 2*az := by clear * - v48r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 19)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v41 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v48 (by decide : (0 : ℤ) ≤ 4))))))]


theorem loss_exception_leaf99 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - m = 1)
    (h9 : 0 ≤ g)
    (h10 : g1 = H)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - R - pb ≤ P)
    (h15 : 0 ≤ o)
    (h16 : 0 ≤ th - ep - h)
    (h17 : 2 * pb - (th - ep - h) = 1)
    (h18 : fw = wp + (R - g1))
    (h19 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h20 : 6 * H ≤ 16 * az)
    (h21 : loss ≤ 2 * m - th)
    (h22 : o = 2 * e2 + zz)
    (h23 : th = o + 2 * g)
    (h24 : 0 ≤ zd) : False := by
  have h0i : 3*k+42*x+6*chg+0+1 ≤ 14*(g1-R) := by omega
  by_cases b1 : pb ≤ (0 : ℤ)
  · linarith only [h17, h16, b1]
  · have b1a : (1 : ℤ) ≤ pb := by omega
    linarith only [h22, h21, h20, h2, h3, h1, h19, h18, h17, h15, h14, h13, h0i, h24, b1a, h12, h23, h11, h10, h9, h8, h7, h6, h5, h4]

theorem loss_exception_leaf100 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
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


theorem loss_exception_leaf101 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - R - pb ≤ P)
    (h15 : 0 ≤ o)
    (h16 : 2 * pb - (th - ep - h) = 0)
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
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u22 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u23 : 0 ≤ o := by clear * - h15; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u28 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u33 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 61)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 122)))))]


theorem loss_exception_leaf102 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 61)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 122)))))]


theorem loss_exception_leaf103 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : pb = 0)
    (h15 : th ≤ 2 * m)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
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
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -pb := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u28 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 62))))]


theorem loss_exception_leaf104 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : zd = 0)
    (h10 : zz = 1)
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
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ -zd := by clear * - h9; omega
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 0 ≤ h := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u31 : 0 ≤ yd := by clear * - h20; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u28 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u16 : 1 ≤ zz := by clear * - h10; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have v32r : 31 ≤ 88*(2*o + g + g1 - zd + wp + m - th - R + 2*fw - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 74))) (add_le_add u28 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add u16 (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 43)))))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))))]
  have v32 : 1 ≤ 2*o + g + g1 - zd + wp + m - th - R + 2*fw - pb := by clear * - v32r; omega
  have v34r : 1 ≤ 2*(o - e2) := by linarith only [(add_le_add (add_le_add u28 u16) u21)]
  have v34 : 1 ≤ o - e2 := by clear * - v34r; omega
  have v36r : 1 ≤ 4*(o + wp) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) u28) (add_le_add u16 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3)))]
  have v36 : 1 ≤ o + wp := by clear * - v36r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 5)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 26)))))]


theorem loss_exception_leaf105 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 1)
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
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have v26r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u20 u12) u17)]
  have v26 : 0 ≤ e2 := by clear * - v26r; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v27r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u11 u15)]
  have v27 : 1 ≤ ep := by clear * - v27r; omega
  have u19 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ -o - 2*g + th := by clear * - h15; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have v29r : 3 ≤ 2*(h - g - e2 + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add u19 u21) (add_le_add u23 u13)) (add_le_add u14 v27))]
  have v29 : 2 ≤ h - g - e2 + ep + pb := by clear * - v29r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_exception_leaf106 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 1 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : pb = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 1 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have v30r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u16 u9)]
  have v30 : 1 ≤ -m + th + ep := by clear * - v30r; omega
  have u20 : 0 ≤ a + m - th + 2*R := by clear * - h14; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u13 : 1 ≤ zz := by clear * - h9; omega
  have u10 : 0 ≤ g1 := by clear * - h7; omega
  have v31r : 1 ≤ 2*(a + o + 2*wp + m - th + 3*R) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 5))) (add_le_add u3 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 10)))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))]
  have v31 : 1 ≤ a + o + 2*wp + m - th + 3*R := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 67)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 53)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 67)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exception_leaf107 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : 1 ≤ a)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 1 ≤ a := by clear * - h4; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u8 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u13 : -1 ≤ -zz := by clear * - h10; omega
  have u15 : 0 ≤ h := by clear * - h11; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u19 : 0 ≤ o := by clear * - h14; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h16; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add u19 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 55)))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exception_leaf108 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : 1 ≤ a)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : th - m - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 1 ≤ a := by clear * - h4; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u8 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u13 : -1 ≤ -zz := by clear * - h10; omega
  have u15 : 0 ≤ h := by clear * - h11; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u19 : 0 ≤ o := by clear * - h14; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h16; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add u19 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 55)))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 28))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
