import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_three_leaf0 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : a = 1)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ o)
    (h10 : fw = wp + (R - g1))
    (h11 : 18 ≤ a + zz + 4 * sc)
    (h12 : loss ≤ 0)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : -1 ≤ -a := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ o := by clear * - h9; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u18 : 18 ≤ a + zz + 4*sc := by clear * - h11; omega
  have u19 : 0 ≤ -loss := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 53)))))]


theorem loss_three_leaf1 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : a = 1)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ o)
    (h10 : fw = wp + (R - g1))
    (h11 : 18 ≤ a + zz + 4 * sc)
    (h12 : loss ≤ 0)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : -1 ≤ -a := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u18 : 18 ≤ a + zz + 4*sc := by clear * - h11; omega
  have u19 : 0 ≤ -loss := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u9 : 0 ≤ P - 2*wp - e2 := by clear * - h5; omega
  have u15 : 0 ≤ o := by clear * - h9; omega
  have v22r : -3 ≤ 4*(P - wp + e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v22 : 0 ≤ P - wp + e2 := by clear * - v22r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 504))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 248))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 75))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 66)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 132))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 66)))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 66)) (mul_le_mul_of_nonneg_left v22 (by decide : (0 : ℤ) ≤ 124)))))]


theorem loss_three_leaf2 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : sc = k + R - g1)
    (h5 : a = 1)
    (h6 : P = e2 + 2 * wp)
    (h7 : g1 - H ≤ chg)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ o)
    (h12 : fw = wp + (R - g1))
    (h13 : 18 ≤ a + zz + 4 * sc)
    (h14 : loss ≤ 0)
    (h15 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 0 ≤ -g1 + k + R - sc := by clear * - h4; omega
  have u7 : -1 ≤ -a := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ -g1 + chg + H := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h12; omega
  have u20 : 18 ≤ a + zz + 4*sc := by clear * - h13; omega
  have u21 : 0 ≤ -loss := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 53))))))]


theorem loss_three_leaf3 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : a = 1)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : g1 = 0)
    (h7 : zz = 0)
    (h8 : m + 4 ≤ 2 * th)
    (h9 : 0 ≤ o)
    (h10 : ep ≤ a + 2 * R)
    (h11 : th ≤ 2 * m)
    (h12 : o = 2 * e2 + zz)
    (h13 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : -1 ≤ -a := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 4 ≤ -m + 2*th := by clear * - h8; omega
  have u14 : 0 ≤ o := by clear * - h9; omega
  have u15 : 0 ≤ a + 2*R - ep := by clear * - h10; omega
  have u16 : 0 ≤ 2*m - th := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ wp := by clear * - h13; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 39))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 126))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 252)))))]


theorem loss_three_leaf4 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : m + 4 ≤ 2 * th)
    (h9 : ep ≤ th - m)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u13 : 4 ≤ -m + 2*th := by clear * - h8; omega
  have u14 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u15 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u17 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 112)))))]


theorem loss_three_leaf5 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ -o - 2*g + th := by clear * - h16; omega
  have u26 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 138)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 138))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 97)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 194))))]


theorem loss_three_leaf6 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zz = 1)
    (h11 : 0 ≤ o)
    (h12 : ep ≤ th - m)
    (h13 : ep ≤ a + 2 * R)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 21)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42)))]


theorem loss_three_leaf7 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m + 4 ≤ 2 * th)
    (h12 : ep ≤ a + 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 4 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u26 : 0 ≤ zd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 420))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 284))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 31))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 105)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 210)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 284))))]


theorem loss_three_leaf8 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : m + 4 ≤ 2 * th)
    (h11 : 0 ≤ o)
    (h12 : ep ≤ a + 2 * R)
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 4 ≤ -m + 2*th := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u18 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u21 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 336)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 39))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 252))))))]


theorem loss_three_leaf9 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ m)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u16 : 0 ≤ m := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u21 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 84))))))]


theorem loss_three_leaf10 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : m + 4 ≤ 2 * th)
    (h9 : ep ≤ th - m)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u13 : 4 ≤ -m + 2*th := by clear * - h8; omega
  have u14 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u15 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u17 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 112)))))]


theorem loss_three_leaf11 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : a = 1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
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
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : -1 ≤ -a := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ o := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u18 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add u3 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add u18 (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 42)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 58)))]


theorem loss_three_leaf12 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : a = 1)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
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
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : -1 ≤ -a := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u20 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u22 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u25 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add u3 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)) u19) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)))))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 58))))]


theorem loss_three_leaf13 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : m + 4 ≤ 2 * th)
    (h9 : ep ≤ th - m)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u13 : 4 ≤ -m + 2*th := by clear * - h8; omega
  have u14 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u15 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u17 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 112)))))]


theorem loss_three_leaf14 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ -o - 2*g + th := by clear * - h16; omega
  have u26 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 138)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 138))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 97)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 194))))]


theorem loss_three_leaf15 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zz = 1)
    (h11 : m + 4 ≤ 2 * th)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 4 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 252)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 126)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 252)))]


theorem loss_three_leaf16 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : a = 1)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m + 4 ≤ 2 * th)
    (h12 : ep ≤ a + 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 4 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u26 : 0 ≤ zd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 420))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 284))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 31))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 105)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 210)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 284))))]


theorem loss_three_leaf17 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : a = 1)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ o)
    (h13 : ep ≤ th - m)
    (h14 : ep ≤ a + 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : -1 ≤ -a := by clear * - h4; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u10 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -m + th - ep := by clear * - h13; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h14; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 52)))))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 55))))]


theorem loss_three_leaf18 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : a = 1)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m + 4 ≤ 2 * th)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ th - m)
    (h14 : ep ≤ a + 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -m + th - ep := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u14 : 1 ≤ zz := by clear * - h9; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have v28r : 1 ≤ 4*(wp + zz + 2*e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u14 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v28 : 1 ≤ wp + zz + 2*e2 := by clear * - v28r; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h14; omega
  have u17 : 4 ≤ -m + 2*th := by clear * - h11; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u10 : -1 ≤ m - 2*ep := by clear * - h7; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have v31r : 1 ≤ 4*(g1 + m + zz + 2*e2 + 2*fw - ep - H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u17 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add u10 u14) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) u18)) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)))))]
  have v31 : 1 ≤ g1 + m + zz + 2*e2 + 2*fw - ep - H := by clear * - v31r; omega
  have v32r : -7 ≤ 8*(th + R - 3*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4)) u17) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))]
  have v32 : 0 ≤ th + R - 3*ep := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2)))))) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2)))]


theorem loss_three_leaf19 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ m)
    (h9 : m + 4 ≤ 2 * th)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 0)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ m := by clear * - h8; omega
  have u14 : 4 ≤ -m + 2*th := by clear * - h9; omega
  have u15 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u17 : 0 ≤ -loss := by clear * - h11; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_three_leaf20 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : a = 1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : m + 4 ≤ 2 * th)
    (h11 : 0 ≤ o)
    (h12 : th - m - a = 2 * R)
    (h13 : 2 * m ≤ th)
    (h14 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : -1 ≤ -a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 4 ≤ -m + 2*th := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ a + m - th + 2*R := by clear * - h12; omega
  have u20 : 0 ≤ -2*m + th := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 63))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 63)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 63)))))]


theorem loss_three_leaf21 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ m)
    (h9 : m + 4 ≤ 2 * th)
    (h10 : fw = wp + (R - g1))
    (h11 : loss ≤ 0)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u5 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ m := by clear * - h8; omega
  have u13 : 4 ≤ -m + 2*th := by clear * - h9; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u16 : 0 ≤ -loss := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
