import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_one_leaf66 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : g - 1 - R - pb ≤ P)
    (h11 : -1 ≤ o)
    (h12 : 0 ≤ th - ep - h - 1)
    (h13 : 2 * pb - (th - ep - h - 1) = 1)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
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
  have u15 : -1 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : -1 ≤ o := by clear * - h11; omega
  have u17 : 1 ≤ -h + th - ep := by clear * - h12; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 84))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 63)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42)))]


theorem loss_one_leaf67 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 1)
    (h6 : a + h = 2 * o + yy)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : th - ep - h - 1 ≤ 0)
    (h10 : ep ≤ th - m)
    (h11 : fw = wp + (R - g1))
    (h12 : -10 ≤ a + zz + 4 * sc)
    (h13 : th ≤ 2 * m)
    (h14 : loss ≤ 2 * m - th + 2)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : th = o + 2 * g)
    (h18 : yy = 0)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -a - h + 2*o + yy := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h7; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : -1 ≤ h - th + ep := by clear * - h9; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h10; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u20 : -10 ≤ a + zz + 4*sc := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u22 : -2 ≤ 2*m - th - loss := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ wp := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u28 : 0 ≤ -yy := by clear * - h18; omega
  have u30 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 115))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 87))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 233)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 112)))))]


theorem loss_one_leaf68 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 1)
    (h6 : a + h = 2 * o + yy)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : th - ep - h - 1 ≤ 0)
    (h10 : ep ≤ th - m)
    (h11 : fw = wp + (R - g1))
    (h12 : -10 ≤ a + zz + 4 * sc)
    (h13 : th ≤ 2 * m)
    (h14 : loss ≤ 2 * m - th + 2)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : th = o + 2 * g)
    (h18 : yy = 1)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -a - h + 2*o + yy := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h7; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : -1 ≤ h - th + ep := by clear * - h9; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h10; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u20 : -10 ≤ a + zz + 4*sc := by clear * - h12; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u22 : -2 ≤ 2*m - th - loss := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ wp := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u28 : -1 ≤ -yy := by clear * - h18; omega
  have u30 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 115))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 87))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 233)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 112)))))]


theorem loss_one_leaf69 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : P = e2 + 2 * wp)
    (h7 : 0 ≤ chg)
    (h8 : wp = g + zd)
    (h9 : k = 2 * kr)
    (h10 : g1 = H)
    (h11 : zd = 0)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - 1 - R - pb ≤ P)
    (h15 : pb = 0)
    (h16 : th - m - 1 - a = 2 * R)
    (h17 : fw = wp + (R - g1))
    (h18 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h19 : 6 * H ≤ 16 * az)
    (h20 : loss ≤ 2 * m - th + 2)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ chg := by clear * - h7; omega
  have u12 : 0 ≤ g + zd - wp := by clear * - h8; omega
  have u15 : 0 ≤ k - 2*kr := by clear * - h9; omega
  have u16 : 0 ≤ -g1 + H := by clear * - h10; omega
  have u18 : 0 ≤ -zd := by clear * - h11; omega
  have u20 : -1 ≤ -zz := by clear * - h12; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u24 : -1 ≤ -g + P + R + pb := by clear * - h14; omega
  have u25 : 0 ≤ -pb := by clear * - h15; omega
  have u28 : 1 ≤ -a - m + th - 2*R := by clear * - h16; omega
  have u29 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u31 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u33 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u34 : -2 ≤ 2*m - th - loss := by clear * - h20; omega
  have u35 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u37 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u36 : 0 ≤ o - zz - 2*e2 := by clear * - h21; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u13 : 0 ≤ -g - zd + wp := by clear * - h8; omega
  have u19 : 0 ≤ zd := by clear * - h11; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have v39r : 313 ≤ 94*(2*o + g - 2*g1 + 2*wp + m - zz - th + k - kr + fw + x + Vv - sc - 2*H + 7*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 341))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 296)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 336)) (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 80))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 336)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 352))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 296)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 160)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 296))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 272)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 296)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 272)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 111))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 304)))))]
  have v39 : 4 ≤ 2*o + g - 2*g1 + 2*wp + m - zz - th + k - kr + fw + x + Vv - sc - 2*H + 7*az := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 386))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 134)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 74)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 222))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 148))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 190)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 222))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 222)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 74)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 74)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 33)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 33))) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 8)))))]


theorem loss_one_leaf70 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - 2 ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : zz = 1)
    (h11 : -1 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : g - 1 - R - pb ≤ P)
    (h15 : 2 * pb - (th - ep - h - 1) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 6 * H ≤ 16 * az)
    (h19 : loss ≤ 2 * m - th + 2)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u13 : 0 ≤ k - 2*kr := by clear * - h7; omega
  have u15 : -1 ≤ m - 2*ep := by clear * - h9; omega
  have u17 : -1 ≤ -zz := by clear * - h10; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u23 : -1 ≤ -g + P + R + pb := by clear * - h14; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : -2 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  have u29 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u35 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u14 : -2 ≤ k - 2*ep := by clear * - h8; omega
  have u22 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u27 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v37r : 13 ≤ 4*(-2*g + 3*g1 - zd + wp + m + zz + e2 - k + 2*kr - 3*R + 2*fw - 12*x - 3*Vv + sc - chg - H + 6*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u22 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 8)))))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8)))]
  have v37 : 4 ≤ -2*g + 3*g1 - zd + wp + m + zz + e2 - k + 2*kr - 3*R + 2*fw - 12*x - 3*Vv + sc - chg - H + 6*az := by clear * - v37r; omega
  have u24 : 1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u19 : -1 ≤ h := by clear * - h11; omega
  have v39r : 1 ≤ 4*(-m + 2*th - pb) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) u16))]
  have v39 : 1 ≤ -m + 2*th - pb := by clear * - v39r; omega
  have v40r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u22 u16)]
  have v40 : 1 ≤ -m + th + ep := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 86))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 7)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 16)))))]


theorem loss_one_leaf71 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - m = 1)
    (h10 : g1 = H)
    (h11 : zz = 1)
    (h12 : -1 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - 1 - R - pb ≤ P)
    (h15 : 0 ≤ th - ep - h - 1)
    (h16 : 2 * pb - (th - ep - h - 1) = 1)
    (h17 : fw = wp + (R - g1))
    (h18 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h19 : 6 * H ≤ 16 * az)
    (h20 : loss ≤ 2 * m - th + 2)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g)
    (h23 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -g1 + H := by clear * - h10; omega
  have u19 : -1 ≤ -zz := by clear * - h11; omega
  have u21 : -1 ≤ h := by clear * - h12; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u24 : -1 ≤ -g + P + R + pb := by clear * - h14; omega
  have u25 : 1 ≤ -h + th - ep := by clear * - h15; omega
  have u26 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u28 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u30 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u32 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u33 : -2 ≤ 2*m - th - loss := by clear * - h20; omega
  have u34 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u36 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u38 : 0 ≤ zd := by clear * - h23; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add u3 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 76))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 50)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 55)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 58))))))]


theorem loss_one_leaf72 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g1 + yd ≤ g + zd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = H)
    (h9 : zd = 0)
    (h10 : zz = 1)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : pb = 0)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - H := by clear * - h8; omega
  have u13 : 0 ≤ -zd := by clear * - h9; omega
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ wp := by clear * - h16; omega
  have u26 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u27 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 34))))]


theorem loss_one_leaf73 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 1)
    (h8 : -1 ≤ h)
    (h9 : 0 ≤ m)
    (h10 : g - 1 - R - pb ≤ P)
    (h11 : -1 ≤ o)
    (h12 : 2 * pb - (th - ep - h - 1) = 0)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : -1 ≤ h := by clear * - h8; omega
  have u15 : -1 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : -1 ≤ o := by clear * - h11; omega
  have u17 : 1 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  have u22 : 0 ≤ -o - 2*g + th := by clear * - h14; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have v25r : 1 ≤ 4*(-g + th + ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))]
  have v25 : 1 ≤ -g + th + ep - pb := by clear * - v25r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v27r : 55 ≤ 2*(13*g1 - 2*k - 13*R - 39*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4)))]
  have v27 : 28 ≤ 13*g1 - 2*k - 13*R - 39*x - ep - 5*chg := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 39))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 39)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 39))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 39))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 23))) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 3)))))]


theorem loss_one_leaf74 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 1)
    (h8 : -1 ≤ h)
    (h9 : 0 ≤ m)
    (h10 : g - 1 - R - pb ≤ P)
    (h11 : -1 ≤ o)
    (h12 : 2 * pb - (th - ep - h - 1) = 1)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u15 : -1 ≤ -g + P + R + pb := by clear * - h10; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have v26r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u10 u14)]
  have v26 : 1 ≤ ep := by clear * - v26r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v27r : 55 ≤ 2*(13*g1 - 2*k - 13*R - 39*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4)))]
  have v27 : 28 ≤ 13*g1 - 2*k - 13*R - 39*x - ep - 5*chg := by clear * - v27r; omega
  have u17 : 0 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u22 : 0 ≤ -o - 2*g + th := by clear * - h14; omega
  have u13 : -1 ≤ h := by clear * - h8; omega
  have u16 : -1 ≤ o := by clear * - h11; omega
  have v28r : -3 ≤ 4*(-g + th - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u10 (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) u14))]
  have v28 : 0 ≤ -g + th - pb := by clear * - v28r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 5)) v27)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 13))))]


theorem loss_one_leaf75 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : 0 ≤ m)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : pb = 0)
    (h16 : o = 2 * e2 + zz)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ m := by clear * - h12; omega
  have u20 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : -1 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -pb := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_one_leaf76 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 1)
    (h9 : -1 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 0)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u18 : 1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v25r : 1 ≤ 4*(o + g + ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))]
  have v25 : 1 ≤ o + g + ep - pb := by clear * - v25r; omega
  have v27r : -1 ≤ 4*(o + g - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u11 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u15))]
  have v27 : 0 ≤ o + g - pb := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 8))))]


theorem loss_one_leaf77 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 1)
    (h9 : -1 ≤ h)
    (h10 : 0 ≤ m)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 1)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v26r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u11 u15)]
  have v26 : 1 ≤ ep := by clear * - v26r; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have v27r : -3 ≤ 4*(o + g - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u11 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u15))]
  have v27 : 0 ≤ o + g - pb := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 14))))]


theorem loss_one_leaf78 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : g1 - H ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 2 * H ≤ g1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : m ≤ 2 * th)
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th + 2)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u28 : 0 ≤ zd := by clear * - h18; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u16 : 0 ≤ m := by clear * - h10; omega
  have v34r : -3 ≤ 2*(m - zz - e2 - loss - fw) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) u17)) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) u16))]
  have v34 : -1 ≤ m - zz - e2 - loss - fw := by clear * - v34r; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h7; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u6 : 0 ≤ g + zd - wp := by clear * - h4; omega
  have v38r : -1 ≤ 2*(o + g1 + zd - zz - e2 + fw + ep - H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u15 u11) (add_le_add u3 u25)) (add_le_add (add_le_add u18 u22) (add_le_add u10 u28))) (add_le_add (add_le_add u19 u6) v34))]
  have v38 : 0 ≤ o + g1 + zd - zz - e2 + fw + ep - H := by clear * - v38r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have v33r : 68 ≤ 3*(12*g1 + zd - wp + m - zz - e2 + th - 2*k - loss - 12*R - 35*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4)) u16)))]
  have v33 : 23 ≤ 12*g1 + zd - wp + m - zz - e2 + th - 2*k - loss - 12*R - 35*x - ep - 5*chg := by clear * - v33r; omega
  have v39r : 251 ≤ 8*(-g + 15*g1 + zd + m - zz - e2 - 3*k - loss - 15*R - 45*x + ep - 6*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 26))))]
  have v39 : 32 ≤ -g + 15*g1 + zd + m - zz - e2 - 3*k - loss - 15*R - 45*x + ep - 6*chg := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add u9 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 17))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 2))))))]


theorem loss_one_leaf79 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : g1 - H ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 2 * H ≤ g1)
    (h8 : zz = 1)
    (h9 : -1 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : m ≤ 2 * th)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : 2 * pb - (th - ep - h - 1) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th + 2)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : 1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ zd := by clear * - h19; omega
  have u21 : -1 ≤ h - th + ep + 2*pb := by clear * - h14; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u6 : 0 ≤ g + zd - wp := by clear * - h4; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ m := by clear * - h11; omega
  have v31r : -15 ≤ 8*(h - o - g + zd + wp - zz - loss + R - 2*fw + 2*ep + pb - H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)))))]
  have v31 : -1 ≤ h - o - g + zd + wp - zz - loss + R - 2*fw + 2*ep + pb - H := by clear * - v31r; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u9 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have v32r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u10 u17)]
  have v32 : 1 ≤ ep := by clear * - v32r; omega
  have v36r : -3 ≤ 4*(-g - zz - e2 + 2*th - ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2))))]
  have v36 : 0 ≤ -g - zz - e2 + 2*th - ep := by clear * - v36r; omega
  have v38r : -1 ≤ 2*(th - ep) := by linarith only [(add_le_add u18 u9)]
  have v38 : 0 ≤ th - ep := by clear * - v38r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v39r : 107 ≤ 4*(h - o - g + 12*g1 + 2*zd + wp + m - zz - 2*k - loss - 12*R - 2*fw - 41*x + pb - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 72))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 22))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 44))))))]
  have v39 : 27 ≤ h - o - g + 12*g1 + 2*zd + wp + m - zz - 2*k - loss - 12*R - 2*fw - 41*x + pb - 5*chg := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 52)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 32))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 46)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 2)))))]


theorem loss_one_leaf80 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : -1 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : 0 ≤ th - ep - h - 1)
    (h14 : 2 * pb - (th - ep - h - 1) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th + 2)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : -1 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 1 ≤ -h + th - ep := by clear * - h13; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 61))) (add_le_add u20 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_one_leaf81 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 0 ≤ g)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ m)
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : -1 ≤ o)
    (h14 : pb = 0)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u16 : 0 ≤ m := by clear * - h11; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u18 : -1 ≤ o := by clear * - h13; omega
  have u19 : 0 ≤ -pb := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 14)))]


theorem loss_one_leaf82 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : 2 * H ≤ g1)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : -1 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - 1 - R - pb ≤ P)
    (h15 : -1 ≤ o)
    (h16 : 2 * pb - (th - ep - h - 1) = 0)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th + 2)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : 0 ≤ -zd := by clear * - h10; omega
  have u16 : -1 ≤ -zz := by clear * - h11; omega
  have u18 : -1 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u21 : -1 ≤ -g + P + R + pb := by clear * - h14; omega
  have u22 : -1 ≤ o := by clear * - h15; omega
  have u23 : 1 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u27 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u32 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 186)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 61)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 122)))))]


theorem loss_one_leaf83 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : -1 ≤ h)
    (h11 : 0 ≤ m)
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : -1 ≤ o)
    (h14 : 2 * pb - (th - ep - h - 1) = 1)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : -1 ≤ h := by clear * - h10; omega
  have u16 : 0 ≤ m := by clear * - h11; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u18 : -1 ≤ o := by clear * - h13; omega
  have u19 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u25 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_one_leaf84 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : g1 - H ≤ chg)
    (h4 : g + zd ≤ wp)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 2 * H ≤ g1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : m ≤ 2 * th)
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th + 2)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h3; omega
  have u6 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u8 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u20 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u25 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u27 : 0 ≤ zd := by clear * - h18; omega
  have u24 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v33r : -1 ≤ 2*(o + g - zz - e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u16 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)))) u15)]
  have v33 : 0 ≤ o + g - zz - e2 := by clear * - v33r; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u22 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u10 : 0 ≤ g1 - 2*H := by clear * - h7; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u19 : 0 ≤ pb := by clear * - h13; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v32r : 659 ≤ 25*(13*g1 + 2*wp - zz + e2 + th - 2*k - loss - 13*R - fw - 42*x - ep + pb - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 98)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 94)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 44))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 93))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 88)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 86))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 9)))))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 84)))]
  have v32 : 27 ≤ 13*g1 + 2*wp - zz + e2 + th - 2*k - loss - 13*R - fw - 42*x - ep + pb - 5*chg := by clear * - v32r; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u12 : 1 ≤ zz := by clear * - h8; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have v35r : 39 ≤ 28*(o + g1 + wp + m - e2 - th - loss - R - 3*x + ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 47))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 10))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 38)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 42)))))) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 26)))]
  have v35 : 2 ≤ o + g1 + wp + m - e2 - th - loss - R - 3*x + ep := by clear * - v35r; omega
  have v36r : -1 ≤ 2*(o + g + g1 + wp - zz - e2 - th - loss - fw + ep - H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u22 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 2))))]
  have v36 : 0 ≤ o + g + g1 + wp - zz - e2 - th - loss - fw + ep - H := by clear * - v36r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 66))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 6))))))]


theorem loss_one_leaf85 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : g1 - H ≤ chg)
    (h4 : g + zd ≤ wp)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : 2 * H ≤ g1)
    (h8 : zz = 1)
    (h9 : -1 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : m ≤ 2 * th)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : 2 * pb - (th - ep - h - 1) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th + 2)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h3; omega
  have u6 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ g1 - 2*H := by clear * - h7; omega
  have u11 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u23 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u28 : 0 ≤ zd := by clear * - h19; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u16 : 0 ≤ m := by clear * - h11; omega
  have v36r : -3 ≤ 2*(o + m - zz - e2 + fw) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) u17)) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) u16))]
  have v36 : -1 ≤ o + m - zz - e2 + fw := by clear * - v36r; omega
  have u19 : 1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u4 : 0 ≤ P - 2*wp - e2 := by clear * - h2; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u13 : -1 ≤ h := by clear * - h9; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v29r : -97 ≤ 100*(o - 2*g + g1 + P - wp + m - zz - 2*e2 + th + 2*fw - x + ep - pb - H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 86))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 86)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 95))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 78)))))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 16))))]
  have v29 : 0 ≤ o - 2*g + g1 + P - wp + m - zz - 2*e2 + th + 2*fw - x + ep - pb - H := by clear * - v29r; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u12 : 1 ≤ zz := by clear * - h8; omega
  have v37r : -1 ≤ 2*(-g - zz - e2 + th) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u17 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)))) u16)]
  have v37 : 0 ≤ -g - zz - e2 + th := by clear * - v37r; omega
  have v38r : 9 ≤ 38*(-o - 2*g + 2*wp + m + e2 + th - loss - fw - 2*x - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 36)))))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 28)))]
  have v38 : 1 ≤ -o - 2*g + 2*wp + m + e2 + th - loss - fw - 2*x - pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 17)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 3))))]


theorem loss_one_leaf86 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : -1 ≤ h)
    (h12 : 0 ≤ m)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u16 : -1 ≤ h := by clear * - h11; omega
  have u17 : 0 ≤ m := by clear * - h12; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u19 : -1 ≤ o := by clear * - h14; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u26 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 28))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
