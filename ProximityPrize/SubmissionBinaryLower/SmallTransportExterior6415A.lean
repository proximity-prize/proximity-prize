import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_exterior_leaf0 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ o := by clear * - h8; omega
  have u15 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u16 : 0 ≤ -loss := by clear * - h10; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)))))]


theorem small_exterior_leaf1 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : g1 = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 0)
    (h16 : yy = 0) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u13 : 0 ≤ -g1 := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ m := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ -loss := by clear * - h15; omega
  have u24 : 0 ≤ -yy := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 8)))]


theorem small_exterior_leaf2 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : g1 = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 0)
    (h16 : yy = 1) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u13 : 0 ≤ -g1 := by clear * - h8; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ -loss := by clear * - h15; omega
  have u24 : -1 ≤ -yy := by clear * - h16; omega
  have u12 : 0 ≤ a + h - 2*o - yy := by clear * - h7; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u25 : 1 ≤ yy := by clear * - h16; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u18 : 0 ≤ m := by clear * - h11; omega
  have v27r : 1 ≤ 2*(a + h - o + R) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u10 (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) u18))]
  have v27 : 1 ≤ a + h - o + R := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 16)))))]


theorem small_exterior_leaf3 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g1 = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ m)
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : pb = 0)
    (h12 : fw = wp + (R - g1))
    (h13 : 2 * m ≤ th)
    (h14 : loss ≤ 0)
    (h15 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ m := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have u16 : 0 ≤ -pb := by clear * - h11; omega
  have u19 : 0 ≤ g1 - wp - R + fw := by clear * - h12; omega
  have u20 : 0 ≤ -2*m + th := by clear * - h13; omega
  have u21 : 0 ≤ -loss := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8))))))]


theorem small_exterior_leaf4 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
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
    (h11 : 0 ≤ m)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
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
  have u18 : 0 ≤ m := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))))]


theorem small_exterior_leaf5 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 1 ≤ zz := by clear * - h6; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u15 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u16 : 0 ≤ -loss := by clear * - h10; omega
  have u18 : 0 ≤ o - zz - 2*e2 := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have u13 : 0 ≤ o := by clear * - h8; omega
  have v19r : -3 ≤ 4*(wp + 2*e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v19 : 0 ≤ wp + 2*e2 := by clear * - v19r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 72)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left v19 (by decide : (0 : ℤ) ≤ 64)))))]


theorem small_exterior_leaf6 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ o := by clear * - h8; omega
  have u15 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u16 : 0 ≤ -loss := by clear * - h10; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)))))]


theorem small_exterior_leaf7 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ o := by clear * - h8; omega
  have u15 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u16 : 0 ≤ -loss := by clear * - h10; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)))))]


theorem small_exterior_leaf8 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u14 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u16 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u17 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u18 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u23 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 32))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 64)))))]


theorem small_exterior_leaf9 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : -1 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u14 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u16 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u17 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u23 : 0 ≤ zd := by clear * - h14; omega
  have u20 : 0 ≤ o - zz - 2*e2 := by clear * - h12; omega
  have u18 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u13 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have v25r : -1 ≤ 2*(o + 2*m - zz - e2 - th + fw) := by linarith only [(add_le_add (add_le_add (add_le_add u20 u18) (add_le_add u13 u10)) u17)]
  have v25 : 0 ≤ o + 2*m - zz - e2 - th + fw := by clear * - v25r; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u22 : 0 ≤ -o - 2*g + th := by clear * - h13; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have v27r : 1 ≤ 16*(-o - g + m + e2 - k + loss - 3*x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5))))) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)))]
  have v27 : 1 ≤ -o - g + m + e2 - k + loss - 3*x + sc := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add u10 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 2)))))]


theorem small_exterior_leaf10 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 0)
    (h6 : 0 ≤ g)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ o)
    (h10 : ep ≤ th - m)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2 * m - th)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ g := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ o := by clear * - h9; omega
  have u16 : 0 ≤ -m + th - ep := by clear * - h10; omega
  have u18 : 0 ≤ g1 - wp - R + fw := by clear * - h11; omega
  have u19 : 0 ≤ 2*m - th - loss := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u24 : 0 ≤ zd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 64))))))]


theorem small_exterior_leaf11 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - m = 0)
    (h6 : 0 ≤ g)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ o)
    (h10 : ep ≤ th - m)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2 * m - th)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ g := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u15 : 0 ≤ o := by clear * - h9; omega
  have u16 : 0 ≤ -m + th - ep := by clear * - h10; omega
  have u18 : 0 ≤ g1 - wp - R + fw := by clear * - h11; omega
  have u19 : 0 ≤ 2*m - th - loss := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u24 : 0 ≤ zd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 64))))))]


theorem small_exterior_leaf12 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 0 ≤ g)
    (h7 : 0 ≤ g1)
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
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exterior_leaf13 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 0 ≤ g)
    (h7 : 0 ≤ g1)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have v25r : 5 ≤ 24*(zz + e2 - k + loss - x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 16)))]
  have v25 : 1 ≤ zz + e2 - k + loss - x + sc := by clear * - v25r; omega
  have v26r : 1 ≤ 2*(zz + e2) := by linarith only [(add_le_add (add_le_add u22 u13) u17)]
  have v26 : 1 ≤ zz + e2 := by clear * - v26r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u2 u3) (add_le_add u5 u9)) (add_le_add (add_le_add u10 u12) (add_le_add u14 u16))) (add_le_add (add_le_add (add_le_add u18 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u23 u24)) (add_le_add v25 v26)))]


theorem small_exterior_leaf14 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 0 ≤ g)
    (h7 : 0 ≤ g1)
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
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exterior_leaf15 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 0 ≤ g)
    (h7 : 0 ≤ g1)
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
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exterior_leaf16 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : 0 ≤ g1)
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
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ g := by clear * - h7; omega
  have u13 : 0 ≤ g1 := by clear * - h8; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 40)))))]


theorem small_exterior_leaf17 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : 0 ≤ g1)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ g := by clear * - h7; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u15 : 1 ≤ zz := by clear * - h9; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u13 : 0 ≤ g1 := by clear * - h8; omega
  have v31r : 5 ≤ 24*(wp + zz + 2*e2 - k + loss - 2*x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 16)))]
  have v31 : 1 ≤ wp + zz + 2*e2 - k + loss - 2*x + sc := by clear * - v31r; omega
  have v32r : 1 ≤ 2*(zz + e2) := by linarith only [(add_le_add (add_le_add u26 u15) u20)]
  have v32 : 1 ≤ zz + e2 := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add u25 (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 8)))))) (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 2))))]


theorem small_exterior_leaf18 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 8)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 0)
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
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 8 ≤ g1 := by clear * - h7; omega
  have u14 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ o := by clear * - h12; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 36)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 52)))))]


theorem small_exterior_leaf19 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : 16 ≤ g1)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 0)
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
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 36)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 52)))))]


theorem small_exterior_leaf20 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 0 ≤ a)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : 0 ≤ g1)
    (h9 : zz = 0)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ m)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd)
    (h17 : yy = 0) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u13 : 0 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ m := by clear * - h12; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ yd := by clear * - h16; omega
  have u26 : 0 ≤ -yy := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 22))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 22))))]


theorem small_exterior_leaf21 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : g1 = 0)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ th - ep - h)
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : th ≤ 2 * m)
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : yy = 0) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u13 : 0 ≤ -g1 := by clear * - h8; omega
  have u16 : 1 ≤ zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u21 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ -yy := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 360))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 384)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 384)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 45))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 96))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 192)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 204)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 408)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 96))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
