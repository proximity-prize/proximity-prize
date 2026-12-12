import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exterior_leaf154 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_exterior_leaf155 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_exterior_leaf156 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
