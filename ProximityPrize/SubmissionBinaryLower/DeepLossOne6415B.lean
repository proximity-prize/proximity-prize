import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_one_leaf22 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - 2 ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : 2 * H ≤ g1)
    (h11 : zz = 1)
    (h12 : loss = -(o + 2 * fw))
    (h13 : -1 ≤ o)
    (h14 : ep ≤ th - m)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : loss ≤ 2 * m - th + 2)
    (h19 : o = 2 * e2 + zz)
    (h20 : 0 ≤ yd)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -g1 - yd + wp := by clear * - h6; omega
  have u11 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u13 : -2 ≤ k - 2*ep := by clear * - h8; omega
  have u15 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u16 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u21 : -1 ≤ o := by clear * - h13; omega
  have u22 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u26 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u27 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u28 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u31 : 0 ≤ yd := by clear * - h20; omega
  have u32 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 323)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 80)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 4)) u27) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 4)))))]


theorem loss_one_leaf23 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ m)
    (h9 : ep ≤ th - m)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 2 * m - th + 2)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u5 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : -1 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ m := by clear * - h8; omega
  have u13 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u16 : -2 ≤ 2*m - th - loss := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 56)))))]


theorem loss_one_leaf24 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ a)
    (h4 : 0 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = H)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : th - m - 1 - a = 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ a := by clear * - h3; omega
  have u5 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ m := by clear * - h11; omega
  have u19 : 1 ≤ -a - m + th - 2*R := by clear * - h12; omega
  have u20 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u22 : -2 ≤ -loss := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u27 : 0 ≤ zd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 14))))]


theorem loss_one_leaf25 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = H)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : -1 ≤ o)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g1 - H := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ m := by clear * - h10; omega
  have u17 : -1 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h12; omega
  have u20 : -2 ≤ -loss := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 28))))))]


theorem loss_one_leaf26 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ m)
    (h9 : fw = wp + (R - g1))
    (h10 : 2 * m ≤ th)
    (h11 : loss ≤ 2)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u7 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : -1 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u15 : 0 ≤ -2*m + th := by clear * - h10; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u10 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u6 : -1 ≤ m - 2*ep := by clear * - h5; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u5 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u16 : -2 ≤ -loss := by clear * - h11; omega
  have u12 : 0 ≤ m := by clear * - h8; omega
  have v22r : -3 ≤ 4*(-o + m - loss - 2*fw - x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 14))))]
  have v22 : 0 ≤ -o + m - loss - 2*fw - x - 2*ep := by clear * - v22r; omega
  have v24r : -1 ≤ 2*(m - ep) := by linarith only [(add_le_add u6 u12)]
  have v24 : 0 ≤ m - ep := by clear * - v24r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4)) u8)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) u15) (add_le_add u17 u19))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v22 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 4))))]


theorem loss_one_leaf27 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ m)
    (h9 : fw = wp + (R - g1))
    (h10 : 2 * m ≤ th)
    (h11 : loss ≤ 2)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u6 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u17 : -2 ≤ -loss := by clear * - h11; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have v23r : -3 ≤ 2*(e2 + fw) := by linarith only [(add_le_add (add_le_add u12 u18) (add_le_add u17 u9))]
  have v23 : -1 ≤ e2 + fw := by clear * - v23r; omega
  have u21 : 0 ≤ -o - 2*g + th := by clear * - h13; omega
  have u16 : 0 ≤ -2*m + th := by clear * - h10; omega
  have v24r : -1 ≤ 2*(-o - g - m + e2 + th) := by linarith only [(add_le_add (add_le_add u21 u18) (add_le_add u16 u9))]
  have v24 : 0 ≤ -o - g - m + e2 + th := by clear * - v24r; omega
  have u7 : -1 ≤ m - 2*ep := by clear * - h5; omega
  have u13 : 0 ≤ m := by clear * - h8; omega
  have v25r : -1 ≤ 2*(m - ep) := by linarith only [(add_le_add u7 u13)]
  have v25 : 0 ≤ m - ep := by clear * - v25r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 62)))))]


theorem loss_one_leaf28 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 2 * H ≤ g1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : -1 ≤ o)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 2)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ g1 - 2*H := by clear * - h7; omega
  have u11 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : -1 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -g1 + wp + R - fw := by clear * - h12; omega
  have u19 : -2 ≤ -loss := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28))))))]


theorem loss_one_leaf29 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : -1 ≤ o)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u16 : 0 ≤ m := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u20 : -2 ≤ -loss := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 21)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 28)))]


theorem loss_one_leaf30 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ m)
    (h10 : m ≤ 2 * th)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : pb = 0)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_one_leaf31 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : -1 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 0 ≤ th - ep - h - 1)
    (h14 : 2 * pb - (th - ep - h - 1) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th + 2)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ o := by clear * - h12; omega
  have u19 : 1 ≤ -h + th - ep := by clear * - h13; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 142)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 60))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 97)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 52)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 97))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 30))))]


theorem loss_one_leaf32 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - 2 ≤ k)
    (h10 : 2 * ep - m = 0)
    (h11 : g1 = H)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : th - m - 1 - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : loss ≤ 2 * m - th + 2)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have h0i : 3*k+42*x+6*chg+30+1 ≤ 14*(g1-R) := by omega
  by_cases b1 : Vv ≤ (-2 : ℤ)
  · linarith only [b1, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h1, h0i]
  · have b1a : (-1 : ℤ) ≤ Vv := by omega
    by_cases b2 : zd ≤ (0 : ℤ)
    · by_cases b3 : Vv ≤ (-1 : ℤ)
      · by_cases b4 : sc ≤ (-3 : ℤ)
        · by_cases b5 : a ≤ (0 : ℤ)
          · by_cases b6 : chg ≤ (0 : ℤ)
            · by_cases b7 : az ≤ (7 : ℤ)
              · by_cases b8 : az ≤ (6 : ℤ)
                · by_cases b9 : R ≤ (-6 : ℤ)
                  · by_cases b10 : R ≤ (-7 : ℤ)
                    · linarith only [b2, b3, b5, b8, b10, h20, h19, h16, h14, h12, h10, h9, h8, h7, h6, h4, h3, h1, h0i]
                    · have b10a : (-6 : ℤ) ≤ R := by omega
                      by_cases b11 : az ≤ (5 : ℤ)
                      · linarith only [h19, h16, b9, b11, h14, h12, b5, b3, h10, b2, h9, h8, h7, h6, h4, h3, h20, h1, h0i]
                      · have b11a : (6 : ℤ) ≤ az := by omega
                        linarith only [h19, h18, b10a, b11a, h16, b3, h15, h14, h13, h12, h8, h7, h6, h5, h21, h4, h3, h20, h1, h0i]
                  · have b9a : (-5 : ℤ) ≤ R := by omega
                    linarith only [h19, h20, h18, h21, b1a, b9a, h15, h14, h13, h12, h11, h8, h7, h6, h5, h4, h2, h1, h0i]
                · have b8a : (7 : ℤ) ≤ az := by omega
                  by_cases b9 : g1 ≤ (22 : ℤ)
                  · linarith only [h17, b8a, h11, b9]
                  · have b9a : (23 : ℤ) ≤ g1 := by omega
                    linarith only [h21, h4, h3, h20, b1a, h19, h18, h5, h16, h1, h15, h14, h13, h0i, b9a, h12, h8, h7, b7, h6]
              · have b7a : (8 : ℤ) ≤ az := by omega
                by_cases b8 : x ≤ (8 : ℤ)
                · linarith only [h18, h16, h15, h13, h12, h10, h9, h20, h7, b8, b7a, b3, b2, h3]
                · have b8a : (9 : ℤ) ≤ x := by omega
                  by_cases b9 : az ≤ (8 : ℤ)
                  · linarith only [b9, b1a, h12, h21, b4, b8a, h16]
                  · have b9a : (9 : ℤ) ≤ az := by omega
                    linarith only [h20, h5, h7, h4, h19, h3, h18, h17, b9a, h16, h15, b4, h1, h14, h13, h12, h11, h8, b1a, h21]
            · have b6a : (1 : ℤ) ≤ chg := by omega
              by_cases b7 : az ≤ (8 : ℤ)
              · linarith only [h18, h16, h20, h15, h13, h12, b3, h10, h9, h8, h7, h4, b7, h3, b2, b6a, h0i]
              · have b7a : (9 : ℤ) ≤ az := by omega
                linarith only [b7a, h16, h15, h14, h13, h12, b6a, h11, b1a, h8, h7, h21, h20, h5, h4, h17, h3, h1, h19, h18, h0i]
          · have b5a : (1 : ℤ) ≤ a := by omega
            by_cases b6 : x ≤ (6 : ℤ)
            · by_cases b7 : az ≤ (5 : ℤ)
              · linarith only [b7, h20, h18, h16, h15, h13, h12, b3, h10, b2, h9, h8, h7, h6, h4, h3, h0i]
              · have b7a : (6 : ℤ) ≤ az := by omega
                linarith only [h16, h15, h14, h13, b7a, h12, b1a, h11, b6, h21, h8, h7, h4, h3, h20, b5a, h1, h17, h19, h18]
            · have b6a : (7 : ℤ) ≤ x := by omega
              linarith only [h19, h18, h17, h16, h15, h14, h13, h12, b6a, h11, b5a, h8, b4, h7, h21, h4, h3, h1, b1a, h20]
        · have b4a : (-2 : ℤ) ≤ sc := by omega
          linarith only [h19, h20, h18, h17, h21, h16, h15, h14, h13, h12, h11, h8, h7, h6, h5, b4a, h4, h3, b3, h1, h0i]
      · have b3a : (0 : ℤ) ≤ Vv := by omega
        linarith only [h20, h19, h18, h17, h16, h21, h15, h14, h13, h12, h11, h8, h7, h6, h5, h4, h3, h2, b3a, h1, h0i]
    · have b2a : (1 : ℤ) ≤ zd := by omega
      linarith only [h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, b2a, h8, h7, h6, h5, h4, h3, h2, h1, h0i, b1a]

theorem loss_one_leaf33 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : g1 + yd ≤ g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - 2 ≤ k)
    (h10 : 2 * ep - m = 0)
    (h11 : g1 = H)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : -1 ≤ o)
    (h15 : th - m - 1 - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th + 2)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ yd)
    (h23 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h7; omega
  have u11 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u13 : -2 ≤ k - 2*ep := by clear * - h9; omega
  have u15 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u17 : 0 ≤ g1 - H := by clear * - h11; omega
  have u18 : -1 ≤ -zz := by clear * - h12; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u24 : 1 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u29 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u30 : -2 ≤ 2*m - th - loss := by clear * - h19; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u35 : 0 ≤ yd := by clear * - h22; omega
  have u36 : 0 ≤ zd := by clear * - h23; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 100)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 300)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 150)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 74))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 74)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 62)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 88))))))]


theorem loss_one_leaf34 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : g + zd ≤ wp)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - 2 ≤ k)
    (h10 : 2 * ep - m = 0)
    (h11 : g1 = H)
    (h12 : zz = 1)
    (h13 : -1 ≤ o)
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 16 * az ≤ 5 * H)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u14 : -2 ≤ k - 2*ep := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ g1 - H := by clear * - h11; omega
  have u19 : -1 ≤ -zz := by clear * - h12; omega
  have u21 : -1 ≤ o := by clear * - h13; omega
  have u23 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h14; omega
  have u24 : 0 ≤ 5*H - 16*az := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 7)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 48)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 8))))]


theorem loss_one_leaf35 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : g1 - H ≤ chg)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - 2 ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : 0 ≤ g)
    (h11 : 2 * H ≤ g1)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : -1 ≤ o)
    (h15 : th - m - 1 - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th + 2)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u12 : -2 ≤ k - 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u15 : 0 ≤ g := by clear * - h10; omega
  have u16 : 0 ≤ g1 - 2*H := by clear * - h11; omega
  have u17 : -1 ≤ -zz := by clear * - h12; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u21 : -1 ≤ o := by clear * - h14; omega
  have u23 : 1 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u29 : -2 ≤ 2*m - th - loss := by clear * - h19; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u33 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u34 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 171)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 100)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 300)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 150))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 74)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 74))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 172)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 62)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 100)))))]


theorem loss_one_leaf36 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 0 ≤ g)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th + 2)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ g := by clear * - h7; omega
  have u11 : 0 ≤ -g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 78)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 45))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6))))]


theorem loss_one_leaf37 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : -1 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 0)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_one_leaf38 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : -1 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 1)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_one_leaf39 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - 2 ≤ k)
    (h10 : 2 * ep - m = 1)
    (h11 : g1 = H)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : th - m - 1 - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : loss ≤ 2 * m - th + 2)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u10 : 0 ≤ g + zd - wp := by clear * - h7; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u14 : -2 ≤ k - 2*ep := by clear * - h9; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ g1 - H := by clear * - h11; omega
  have u19 : -1 ≤ -zz := by clear * - h12; omega
  have u22 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u28 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u29 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u30 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u33 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u35 : 0 ≤ zd := by clear * - h21; omega
  have u27 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u24 : 1 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u32 : 0 ≤ o - zz - 2*e2 := by clear * - h19; omega
  have u34 : 0 ≤ -o - 2*g + th := by clear * - h20; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u17 : 0 ≤ -g1 + H := by clear * - h11; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u15 : -1 ≤ m - 2*ep := by clear * - h10; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have v36r : 21 ≤ 10*(o - g + m - zz - e2 + 2*kr - 2*R + 2*fw - 2*ep + H - az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u29 (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 48)))))]
  have v36 : 3 ≤ o - g + m - zz - e2 + 2*kr - 2*R + 2*fw - 2*ep + H - az := by clear * - v36r; omega
  have v37r : -1 ≤ 2*(-g - zz - e2 + th - R - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u24 u32) (add_le_add u34 u8)) (add_le_add u15 u19))]
  have v37 : 0 ≤ -g - zz - e2 + th - R - ep := by clear * - v37r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 430))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 352)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 1056)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 496)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 225))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 456)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 462))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 352)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 212)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 488)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 352))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 212)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 430)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 186))) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 294)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 32)))) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 398))))]


theorem loss_one_leaf40 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : wp = g1 + yd)
    (h8 : g1 + yd ≤ g + zd)
    (h9 : k = 2 * kr)
    (h10 : 2 * ep - 2 ≤ k)
    (h11 : 2 * ep - m = 1)
    (h12 : g1 = H)
    (h13 : zz = 1)
    (h14 : loss = -(o + 2 * fw))
    (h15 : th - m - 1 - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th + 2)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u10 : 0 ≤ g1 + yd - wp := by clear * - h7; omega
  have u12 : 0 ≤ g - g1 - yd + zd := by clear * - h8; omega
  have u13 : 0 ≤ -k + 2*kr := by clear * - h9; omega
  have u15 : -2 ≤ k - 2*ep := by clear * - h10; omega
  have u17 : 1 ≤ -m + 2*ep := by clear * - h11; omega
  have u19 : 0 ≤ g1 - H := by clear * - h12; omega
  have u20 : -1 ≤ -zz := by clear * - h13; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h14; omega
  have u25 : 1 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u29 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u30 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u31 : -2 ≤ 2*m - th - loss := by clear * - h19; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  have u24 : -1 ≤ a + m - th + 2*R := by clear * - h15; omega
  have u22 : 0 ≤ -o - loss - 2*fw := by clear * - h14; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u35 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u21 : 1 ≤ zz := by clear * - h13; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v37r : 497 ≤ 47*(a - o - g1 + wp + m + 2*zz + e2 - th + kr - loss + 3*R - 2*fw - 3*x - 2*Vv + ep + 5*H - 12*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 185))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 134)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 114)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 170))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 94)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 74))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 176)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 148)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 146)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 123)))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 152)))))]
  have v37 : 11 ≤ a - o - g1 + wp + m + 2*zz + e2 - th + kr - loss + 3*R - 2*fw - 3*x - 2*Vv + ep + 5*H - 12*az := by clear * - v37r; omega
  have v38r : 1 ≤ 2*(a - o - g + zz + e2 + R + ep) := by linarith only [(add_le_add (add_le_add (add_le_add u24 u32) (add_le_add u35 u17)) (add_le_add u21 u8))]
  have v38 : 1 ≤ a - o - g + zz + e2 + R + ep := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 218))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 496)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 244))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 123)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 210)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 386)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 218))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 160)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 98)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 146)))) (add_le_add (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 210)))))]


theorem loss_one_leaf41 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : g + zd = g1 + yd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - 2 ≤ k)
    (h10 : 2 * ep - m = 1)
    (h11 : g1 = H)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : -1 ≤ o)
    (h15 : th - m - 1 - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th + 2)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ yd)
    (h23 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u11 : 0 ≤ g - g1 - yd + zd := by clear * - h7; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u14 : -2 ≤ k - 2*ep := by clear * - h9; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ g1 - H := by clear * - h11; omega
  have u19 : -1 ≤ -zz := by clear * - h12; omega
  have u22 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u23 : -1 ≤ o := by clear * - h14; omega
  have u25 : 1 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u29 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u30 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u31 : -2 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u35 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u36 : 0 ≤ yd := by clear * - h22; omega
  have u37 : 0 ≤ zd := by clear * - h23; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 100)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 300)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 150)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 74))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 74)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 62)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 88))))))]


theorem loss_one_leaf42 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : g1 - H ≤ chg)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - 2 ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : 0 ≤ g)
    (h11 : 2 * H ≤ g1)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : -1 ≤ o)
    (h15 : th - m - 1 - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th + 2)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u12 : -2 ≤ k - 2*ep := by clear * - h8; omega
  have u14 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u15 : 0 ≤ g := by clear * - h10; omega
  have u16 : 0 ≤ g1 - 2*H := by clear * - h11; omega
  have u17 : -1 ≤ -zz := by clear * - h12; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u21 : -1 ≤ o := by clear * - h14; omega
  have u23 : 1 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u29 : -2 ≤ 2*m - th - loss := by clear * - h19; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u33 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u34 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 171)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 100)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 300)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 150))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 74)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 74))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 172)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 62)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 100)))))]


theorem loss_one_leaf43 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : sc = k + R - g1)
    (h5 : Vv = kr - 2 * x)
    (h6 : P = e2 + 2 * wp)
    (h7 : 0 ≤ chg)
    (h8 : k = 2 * kr)
    (h9 : zd = 0)
    (h10 : zz = 1)
    (h11 : loss = -(o + 2 * fw))
    (h12 : -1 ≤ o)
    (h13 : fw = wp + (R - g1))
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 6 * H ≤ 16 * az)
    (h16 : loss ≤ 2)
    (h17 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u6 : 0 ≤ g1 - k - R + sc := by clear * - h4; omega
  have u7 : 0 ≤ kr - 2*x - Vv := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ chg := by clear * - h7; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u14 : 0 ≤ -zd := by clear * - h9; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u20 : -1 ≤ o := by clear * - h12; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u23 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h14; omega
  have u25 : 0 ≤ -3*H + 8*az := by clear * - h15; omega
  have u26 : -2 ≤ -loss := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 37))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
