import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exterior_leaf88 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : g1 = H)
    (h11 : zz = 0)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : 0 ≤ th - ep - h)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u12 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u14 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u16 : 0 ≤ g1 - H := by clear * - h10; omega
  have u17 : 0 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u22 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u29 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u30 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u33 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 172)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 516)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 110))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 258))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 134))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 220)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 294)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 110)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 244)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 172))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 172)))))]


theorem loss_exterior_leaf89 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ a)
    (h6 : 0 ≤ chg)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : 2 * H ≤ g1)
    (h11 : zz = 0)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : 0 ≤ th - ep - h)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ a := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u12 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u14 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have u15 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u16 : 0 ≤ -zz := by clear * - h11; omega
  have u18 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep := by clear * - h14; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u29 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u32 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 225)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 172)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 516)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 110))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 258))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 134))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 220)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 294)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 110)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 244)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 172))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 172)))))]


theorem loss_exterior_leaf90 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : 0 ≤ wp)
    (h19 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ wp := by clear * - h18; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add u18 (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_exterior_leaf91 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : 0 ≤ th - ep - h)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u18 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u17 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v26r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u18 u17)]
  have v26 : 0 ≤ -h + th - ep - pb := by clear * - v26r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u8 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have v31r : 13 ≤ 42*(13*g1 + m - 2*k - 13*R - 39*x - 3*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))))]
  have v31 : 1 ≤ 13*g1 + m - 2*k - 13*R - 39*x - 3*ep - 5*chg := by clear * - v31r; omega
  have u22 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have v32r : 1 ≤ 4*(o + wp) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) u22) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) u13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))]
  have v32 : 1 ≤ o + wp := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 234)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 65))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 23)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 65)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 39))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 6)))))) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 26)))]


theorem loss_exterior_leaf92 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = H)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : 0 ≤ o)
    (h12 : fw = wp + (R - g1))
    (h13 : loss ≤ 0)
    (h14 : o = 2 * e2 + zz) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g1 - H := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ m := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h12; omega
  have u20 : 0 ≤ -loss := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 7))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_exterior_leaf93 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : pb = 0)
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 6 * H ≤ 16 * az)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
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
  have u19 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ -pb := by clear * - h13; omega
  have u23 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h14; omega
  have u25 : 0 ≤ -3*H + 8*az := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 42))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 9)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 51))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 24)))))]


theorem loss_exterior_leaf94 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : pb = 0)
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 6 * H ≤ 16 * az)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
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
  have u19 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ -pb := by clear * - h13; omega
  have u23 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h14; omega
  have u25 : 0 ≤ -3*H + 8*az := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 42))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 9)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 51))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 24)))))]


theorem loss_exterior_leaf95 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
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
  have u10 : 0 ≤ chg := by clear * - h6; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 162))) (add_le_add u3 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 76))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 34)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 68)))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 58)))))]


theorem loss_exterior_leaf96 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 0)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u28 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 42))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 82))))]


theorem loss_exterior_leaf97 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : g - R - pb ≤ P)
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
  have u16 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u23 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 32))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 44)))))]


theorem loss_exterior_leaf98 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : 2 * ep - m = 0)
    (h11 : 0 ≤ g)
    (h12 : g1 = 0)
    (h13 : zz = 1)
    (h14 : 0 ≤ h)
    (h15 : 0 ≤ m)
    (h16 : g - R - pb ≤ P)
    (h17 : 0 ≤ o)
    (h18 : 2 * pb - (th - ep - h) = 0)
    (h19 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h20 : 6 * H ≤ 16 * az)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g) : False := by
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
  have u17 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ g := by clear * - h11; omega
  have u19 : 0 ≤ -g1 := by clear * - h12; omega
  have u21 : -1 ≤ -zz := by clear * - h13; omega
  have u23 : 0 ≤ h := by clear * - h14; omega
  have u24 : 0 ≤ m := by clear * - h15; omega
  have u25 : 0 ≤ -g + P + R + pb := by clear * - h16; omega
  have u26 : 0 ≤ o := by clear * - h17; omega
  have u27 : 0 ≤ -h + th - ep - 2*pb := by clear * - h18; omega
  have u29 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h19; omega
  have u31 : 0 ≤ -3*H + 8*az := by clear * - h20; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 5)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 15))) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 10)))))]


theorem loss_exterior_leaf99 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : g - R - pb ≤ P)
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
  have u16 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u23 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 32))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 44)))))]


theorem loss_exterior_leaf100 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : zz = 0)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : g - R - pb ≤ P)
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
  have u16 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
  have u19 : 0 ≤ h := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u23 : 0 ≤ -g + P + R + pb := by clear * - h14; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h17; omega
  have u30 : 0 ≤ -3*H + 8*az := by clear * - h18; omega
  have u31 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u32 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ o + 2*g - th := by clear * - h21; omega
  have u36 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 100))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 32))) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 44)))))]


theorem loss_exterior_leaf101 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g + zd)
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
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 61)) u20) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 42))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82))))]


theorem loss_exterior_leaf102 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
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
  have u16 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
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
  have v37r : 1 ≤ 6*(-2*g + 2*g1 - zd + 2*wp + m + zz + e2 - k + 2*kr - 2*R + fw - 12*x - 3*Vv + sc - chg - H + 6*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8))))]
  have v37 : 1 ≤ -2*g + 2*g1 - zd + 2*wp + m + zz + e2 - k + 2*kr - 2*R + fw - 12*x - 3*Vv + sc - chg - H + 6*az := by clear * - v37r; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have v38r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u24 u23)]
  have v38 : 0 ≤ -h + th - ep - pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 86))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 10)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 62)))))]


theorem loss_exterior_leaf103 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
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
  have u16 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -zz := by clear * - h10; omega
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
  have v37r : 1 ≤ 6*(-2*g + 2*g1 - zd + 2*wp + m + zz + e2 - k + 2*kr - 2*R + fw - 12*x - 3*Vv + sc - chg - H + 6*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8))))]
  have v37 : 1 ≤ -2*g + 2*g1 - zd + 2*wp + m + zz + e2 - k + 2*kr - 2*R + fw - 12*x - 3*Vv + sc - chg - H + 6*az := by clear * - v37r; omega
  have u24 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have v38r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u24 u23)]
  have v38 : 0 ≤ -h + th - ep - pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 86))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 10)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 62)))))]


theorem loss_exterior_leaf104 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 1)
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
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have v24r : 1 ≤ 4*(wp + zz + 2*e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u13 (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v24 : 1 ≤ wp + zz + 2*e2 := by clear * - v24r; omega
  have u19 : 0 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u21 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u8 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v27r : 1 ≤ 2*(h + o + g + m - e2 - th - ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) u15))]
  have v27 : 1 ≤ h + o + g + m - e2 - th - ep + pb := by clear * - v27r; omega
  have v28r : 1 ≤ 2*(h + o + g + m - e2 - th + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) u8)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))]
  have v28 : 1 ≤ h + o + g + m - e2 - th + pb := by clear * - v28r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 42))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 24))) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 18)))))]


theorem loss_exterior_leaf105 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h11 : zz = 0)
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
  have u17 : 0 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exterior_leaf106 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : 2 * H ≤ g1)
    (h10 : zd = 0)
    (h11 : zz = 0)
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
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : 0 ≤ -zd := by clear * - h10; omega
  have u16 : 0 ≤ -zz := by clear * - h11; omega
  have u18 : 0 ≤ h := by clear * - h12; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : 0 ≤ o := by clear * - h14; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u28 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exterior_leaf107 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : zz = 0)
    (h8 : 0 ≤ h)
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : 0 ≤ th - ep - h)
    (h12 : 2 * pb - (th - ep - h) = 1)
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ h := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have u18 : 1 ≤ h - th + ep + 2*pb := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u17 : -1 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u19 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u16 : 0 ≤ -h + th - ep := by clear * - h11; omega
  have v25r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u17 u16)]
  have v25 : 0 ≤ -h + th - ep - pb := by clear * - v25r; omega
  have v26r : -11 ≤ 14*(-h + g1 + th - R - 3*x - ep - 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 4)))))]
  have v26 : 0 ≤ -h + g1 + th - R - 3*x - ep - 2*pb := by clear * - v26r; omega
  have v29r : -2 ≤ 3*(-h + th - 2*pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u19) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) u13)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2)))]
  have v29 : 0 ≤ -h + th - 2*pb := by clear * - v29r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u13 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u15 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) u22) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 2)))) v29))]


theorem loss_exterior_leaf108 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : g1 = 0)
    (h7 : zz = 1)
    (h8 : 0 ≤ h)
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : 0 ≤ th - ep - h)
    (h12 : 2 * pb - (th - ep - h) = 1)
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ wp)
    (h16 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ h := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u17 : -1 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ wp := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have v26r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u20 u11) u15)]
  have v26 : 0 ≤ e2 := by clear * - v26r; omega
  have u18 : 1 ≤ h - th + ep + 2*pb := by clear * - h12; omega
  have u19 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u16 : 0 ≤ -h + th - ep := by clear * - h11; omega
  have v25r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u17 u16)]
  have v25 : 0 ≤ -h + th - ep - pb := by clear * - v25r; omega
  have v28r : 1 ≤ 3*(ep) := by linarith only [(add_le_add (add_le_add (add_le_add u18 u19) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)) u13)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2)))]
  have v28 : 1 ≤ ep := by clear * - v28r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v30r : 47 ≤ 42*(13*g1 - 2*k - 13*R - 39*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 33)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 16)))))]
  have v30 : 2 ≤ 13*g1 - 2*k - 13*R - 39*x - ep - 5*chg := by clear * - v30r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 23))) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)))))]


theorem loss_exterior_leaf109 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h12 : zz = 0)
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
  have u18 : 0 ≤ -zz := by clear * - h12; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : 0 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -pb := by clear * - h15; omega
  have u24 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u26 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
