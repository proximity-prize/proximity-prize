import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exterior_leaf66 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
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
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ yd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_exterior_leaf67 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : zz = 0)
    (h8 : 0 ≤ h)
    (h9 : 0 ≤ m)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : 2 * pb - (th - ep - h) = 0)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ h := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 28))))))]


theorem loss_exterior_leaf68 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g1)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h14; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have v31r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v31 : 1 ≤ pb := by clear * - v31r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have v32r : 95 ≤ 82*(-g + 14*g1 + wp + m - zz - e2 - 2*k - loss - 13*R - fw - 41*x - 2*ep + pb - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 81)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 79))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)))))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40)))]
  have v32 : 2 ≤ -g + 14*g1 + wp + m - zz - e2 - 2*k - loss - 13*R - fw - 41*x - 2*ep + pb - 5*chg := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 328)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 162)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 100)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 133))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 81)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 141)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 162))) (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 8)))))]


theorem loss_exterior_leaf69 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : zz = 1)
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
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ h := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u17 : -1 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have v26r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u20 u11) u15)]
  have v26 : 0 ≤ e2 := by clear * - v26r; omega
  have u18 : 1 ≤ h - th + ep + 2*pb := by clear * - h12; omega
  have u19 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u9 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u16 : 0 ≤ -h + th - ep := by clear * - h11; omega
  have v25r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u17 u16)]
  have v25 : 0 ≤ -h + th - ep - pb := by clear * - v25r; omega
  have v28r : 1 ≤ 3*(m - ep) := by linarith only [(add_le_add (add_le_add (add_le_add u18 u19) (add_le_add u9 u13)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2)))]
  have v28 : 1 ≤ m - ep := by clear * - v28r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v30r : 47 ≤ 42*(13*g1 + m - 2*k - 13*R - 39*x - 3*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 33)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 16)))))]
  have v30 : 2 ≤ 13*g1 + m - 2*k - 13*R - 39*x - 3*ep - 5*chg := by clear * - v30r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 25))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2))))))]


theorem loss_exterior_leaf70 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : 0 ≤ -zd := by clear * - h10; omega
  have u16 : 0 ≤ -zz := by clear * - h11; omega
  have u18 : 0 ≤ h := by clear * - h12; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : 0 ≤ o := by clear * - h14; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u28 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_exterior_leaf71 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ g := by clear * - h7; omega
  have u11 : 0 ≤ -g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 21)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 7)))]


theorem loss_exterior_leaf72 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : 0 ≤ -zz := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -pb := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u28 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 62))))]


theorem loss_exterior_leaf73 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : 16 ≤ H)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : 0 ≤ a)
    (h5 : g1 - H ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : 2 * H ≤ g1)
    (h11 : zz = 0)
    (h12 : 0 ≤ o)
    (h13 : th - m - a = 2 * R)
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 16 * az ≤ 5 * H)
    (h16 : th ≤ 2 * m)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u1 : 16 ≤ H := by clear * - h1; omega
  have u2 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u6 : 0 ≤ a := by clear * - h4; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u12 : 0 ≤ k - 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u15 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u16 : 0 ≤ -zz := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u22 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h14; omega
  have u23 : 0 ≤ 5*H - 16*az := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u26 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u27 : 0 ≤ yd := by clear * - h18; omega
  have u28 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 252)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 126))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 92)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 44)))))]


theorem loss_exterior_leaf74 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_exterior_leaf75 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : zz = 1)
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
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have v25r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u20 u12) u17)]
  have v25 : 0 ≤ e2 := by clear * - v25r; omega
  have u19 : 0 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u21 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u10 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v26r : -1 ≤ 2*(h + o + g + m - zz - e2 - th - ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) u15))]
  have v26 : 0 ≤ h + o + g + m - zz - e2 - th - ep + pb := by clear * - v26r; omega
  have v27r : -1 ≤ 2*(h + o + g + m - zz - e2 - th + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) u10)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))]
  have v27 : 0 ≤ h + o + g + m - zz - e2 - th + pb := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 8))) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 6)))))]


theorem loss_exterior_leaf76 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : g + zd ≤ wp)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep ≤ k)
    (h10 : 2 * ep - m = 0)
    (h11 : g1 = H)
    (h12 : zz = 0)
    (h13 : 0 ≤ o)
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 16 * az ≤ 5 * H)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u18 : 0 ≤ g1 - H := by clear * - h11; omega
  have u19 : 0 ≤ -zz := by clear * - h12; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have u23 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h14; omega
  have u24 : 0 ≤ 5*H - 16*az := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u30 : 0 ≤ yd := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 7)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 48)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 8))))]


theorem loss_exterior_leaf77 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : g + zd ≤ wp)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep ≤ k)
    (h10 : 2 * ep - m = 0)
    (h11 : 2 * H ≤ g1)
    (h12 : zz = 0)
    (h13 : 0 ≤ o)
    (h14 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h15 : 16 * az ≤ 5 * H)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u14 : 0 ≤ k - 2*ep := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u17 : 0 ≤ g1 - 2*H := by clear * - h11; omega
  have u18 : 0 ≤ -zz := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u22 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h14; omega
  have u23 : 0 ≤ 5*H - 16*az := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  have u30 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 61)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 7)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 48)))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 8))))]


theorem loss_exterior_leaf78 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd)
    (h20 : 0 ≤ zd) : False := by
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
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  have u30 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u18 (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 39))) (add_le_add u20 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 52))))]


theorem loss_exterior_leaf79 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd ≤ wp)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : zz = 1)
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
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u19 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u28 : 0 ≤ zd := by clear * - h18; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u4 : 0 ≤ P - 2*wp - e2 := by clear * - h2; omega
  have u27 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v30r : 81 ≤ 122*(o - g + 14*g1 + P - wp - zz - 2*e2 - 2*k - 14*R + fw - 42*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 121)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 82)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 102)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 119))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 116)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 42))))]
  have v30 : 1 ≤ o - g + 14*g1 + P - wp - zz - 2*e2 - 2*k - 14*R + fw - 42*x - ep - 5*chg := by clear * - v30r; omega
  have v29r : -203 ≤ 122*(-3*g + P + m - zz + th + 2*fw - x - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 102))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 88)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 68))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 102))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 102)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 82)))))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 80))))]
  have v29 : -1 ≤ -3*g + P + m - zz + th + 2*fw - x - pb := by clear * - v29r; omega
  have u20 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u18 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v31r : 1 ≤ 4*(-g + P - wp + fw + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2))))]
  have v31 : 1 ≤ -g + P - wp + fw + ep + pb := by clear * - v31r; omega
  have v32r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u20 u18)]
  have v32 : 1 ≤ pb := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 26)) v30)))) (add_le_add v31 (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 39))))]


theorem loss_exterior_leaf80 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u18 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v25r : -1 ≤ 2*(o + g + ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))]
  have v25 : 0 ≤ o + g + ep - pb := by clear * - v25r; omega
  have v26r : -1 ≤ 2*(o + g - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u11 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u15))]
  have v26 : 0 ≤ o + g - pb := by clear * - v26r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 8))))]


theorem loss_exterior_leaf81 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u18 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have v25r : -1 ≤ 2*(o + g + ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))]
  have v25 : 0 ≤ o + g + ep - pb := by clear * - v25r; omega
  have v26r : -1 ≤ 2*(o + g - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u11 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u15))]
  have v26 : 0 ≤ o + g - pb := by clear * - v26r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 8))))]


theorem loss_exterior_leaf82 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : 0 ≤ g)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ m)
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : o = 2 * e2 + zz)
    (h14 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ g := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ o := by clear * - h11; omega
  have u17 : 0 ≤ -pb := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ wp := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_exterior_leaf83 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ a)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : zz = 1)
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : pb = 0)
    (h12 : th - m - a = 2 * R)
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : 0 ≤ -pb := by clear * - h11; omega
  have u19 : 0 ≤ -a - m + th - 2*R := by clear * - h12; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u14 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u8 : -1 ≤ m - 2*ep := by clear * - h6; omega
  have v26r : -1 ≤ 2*(th - ep) := by linarith only [(add_le_add u14 u8)]
  have v26 : 0 ≤ th - ep := by clear * - v26r; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u18 : 0 ≤ a + m - th + 2*R := by clear * - h12; omega
  have u11 : 0 ≤ g1 := by clear * - h7; omega
  have v27r : 17 ≤ 42*(a + 14*g1 + m - 2*k - 13*R - 41*x - 3*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 123)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 117)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 72))))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 84)))]
  have v27 : 1 ≤ a + 14*g1 + m - 2*k - 13*R - 41*x - 3*ep - 5*chg := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 492)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 33))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 246)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 119))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 123))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 246)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 246))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 76)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 123)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 123))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 154)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 12))))))]


theorem loss_exterior_leaf84 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : 0 ≤ a)
    (h5 : 0 ≤ chg)
    (h6 : k = 2 * kr)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : 0 ≤ g)
    (h10 : g1 = H)
    (h11 : zz = 0)
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : 0 ≤ o)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th)
    (h20 : o = 2 * e2 + zz)
    (h21 : th = o + 2 * g)
    (h22 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u7 : 0 ≤ a := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ -k + 2*kr := by clear * - h6; omega
  have u11 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u13 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g := by clear * - h9; omega
  have u16 : 0 ≤ g1 - H := by clear * - h10; omega
  have u17 : 0 ≤ -zz := by clear * - h11; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u24 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u28 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u29 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u30 : 0 ≤ 2*m - th - loss := by clear * - h19; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u34 : 0 ≤ -o - 2*g + th := by clear * - h21; omega
  have u35 : 0 ≤ zd := by clear * - h22; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 154))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 336)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 70)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 83))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 83)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 140)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 189)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 77)) u21) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 70)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 154)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 77)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 77)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 5))) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 112)))))]


theorem loss_exterior_leaf85 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h12 : loss = -(o + 2 * fw))
    (h13 : m ≤ 2 * th)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 16 * az ≤ 5 * H)
    (h18 : loss ≤ 2 * m - th)
    (h19 : o = 2 * e2 + zz)
    (h20 : 0 ≤ zd) : False := by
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
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u20 : 0 ≤ -m + 2*th := by clear * - h13; omega
  have u22 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u26 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u27 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u28 : 0 ≤ 2*m - th - loss := by clear * - h18; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u31 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 225)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 172)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 516)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 110))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 258))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 128))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 220)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 294)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 244)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 172)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 43))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 122)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 172))))]


theorem loss_exterior_leaf86 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g) : False := by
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
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 0 ≤ o := by clear * - h13; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 142)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 60))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 97)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 52)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 97))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 30))))]


theorem loss_exterior_leaf87 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : m ≤ 2 * th)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have v30r : 3 ≤ 4*(-m + th + ep - pb) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) u15) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))]
  have v30 : 1 ≤ -m + th + ep - pb := by clear * - v30r; omega
  have u22 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u17 : 0 ≤ o := by clear * - h12; omega
  have v31r : -3 ≤ 4*(o + wp - zz) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) u22) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))]
  have v31 : 0 ≤ o + wp - zz := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 14))))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
