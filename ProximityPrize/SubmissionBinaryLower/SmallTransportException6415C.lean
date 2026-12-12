import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem small_exception_leaf44 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 0)
    (h8 : 0 ≤ h)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 2 * pb - (th - ep - h) = 1)
    (h14 : fw = wp + (R - g1))
    (h15 : 0 ≤ wp)
    (h16 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u23 : 0 ≤ wp := by clear * - h15; omega
  have v26r : 1 ≤ 24*(wp - k + loss - x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 16))))]
  have v26 : 1 ≤ wp - k + loss - x + sc := by clear * - v26r; omega
  have u20 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 0 ≤ h := by clear * - h8; omega
  have u16 : 0 ≤ m := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have v29r : 1 ≤ 2*(h + o + g - th + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u10 (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add u16 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))))]
  have v29 : 1 ≤ h + o + g - th + ep + pb := by clear * - v29r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u2 u4) (add_le_add u6 u11)) (add_le_add (add_le_add u14 u17) (add_le_add u19 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add v26 v29))]


theorem small_exception_leaf45 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g1 = 8)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : m ≤ 2 * th)
    (h10 : g - R - pb ≤ P)
    (h11 : pb = 0)
    (h12 : th - m - a = 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : -8 ≤ -g1 := by clear * - h6; omega
  have u11 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -o - loss - 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ -pb := by clear * - h11; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u20 : 0 ≤ -a - m + th - 2*R := by clear * - h12; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u14 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h9; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u12 : 1 ≤ zz := by clear * - h7; omega
  have u5 : 1 ≤ a := by clear * - h3; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u10 : 8 ≤ g1 := by clear * - h6; omega
  have v28r : 33 ≤ 8*(o + g1 + wp - m - e2 + 2*th - k - 2*R - x + sc) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 132))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 180)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 176))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 180))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 132)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 160)))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64))))]
  have v28 : 5 ≤ o + g1 + wp - m - e2 + 2*th - k - 2*R - x + sc := by clear * - v28r; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have v30r : 1385 ≤ 312*(-o + g1 + zz + 2*e2 + th - loss - 3*R - x) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 200)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 288)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 288))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 272)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 288)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 160)))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 64))))]
  have v30 : 5 ≤ -o + g1 + zz + 2*e2 + th - loss - 3*R - x := by clear * - v30r; omega
  have v31r : 3607 ≤ 312*(g1 + wp + zz + th - 24*k + 23*loss - R - fw - 41*x + 24*sc - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 311)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 307))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 288))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 152)))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 248))))]
  have v31 : 12 ≤ g1 + wp + zz + th - 24*k + 23*loss - R - fw - 41*x + 24*sc - 4*chg := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 900)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 438))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 574)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 140)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 206))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 151)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 574))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 574)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 318))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 287)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 190))) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 16)))))]


theorem small_exception_leaf46 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g1 - 8 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : 2 * ep - m = 0)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 1 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u9 : -8 ≤ -g1 + chg := by clear * - h6; omega
  have u11 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u13 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u28 : 0 ≤ o - zz - 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u22 : 0 ≤ a + m - th + 2*R := by clear * - h14; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u31 : 0 ≤ zd := by clear * - h19; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have v33r : -321 ≤ 272*(a + o - g1 + wp - zz - e2 - 24*k + 24*loss + R - 40*x + 24*sc + ep - pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 271)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 156)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 204))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 116)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 228))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 179))))]
  have v33 : -1 ≤ a + o - g1 + wp - zz - e2 - 24*k + 24*loss + R - 40*x + 24*sc + ep - pb - 4*chg := by clear * - v33r; omega
  have v32r : -1583 ≤ 272*(a + 2*o + g + 2*wp + 2*m - zz - 2*th - k + R + fw - x + sc - pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 228))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 116)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 260))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 192)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 68))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 184))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 232)))))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 248)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 93))))]
  have v32 : -5 ≤ a + 2*o + g + 2*wp + 2*m - zz - 2*th - k + R + fw - x + sc - pb + chg := by clear * - v32r; omega
  have u7 : 0 ≤ P - 2*wp - e2 := by clear * - h4; omega
  have u15 : 1 ≤ zz := by clear * - h9; omega
  have v37r : -3 ≤ 2*(a + o + g1 + P - wp + m - e2 - th - k + fw + sc + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v32 u7) (add_le_add u4 u19)) (add_le_add (add_le_add u8 u5) (add_le_add u15 u25))) u2)]
  have v37 : -1 ≤ a + o + g1 + P - wp + m - e2 - th - k + fw + sc + chg := by clear * - v37r; omega
  have u21 : 0 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u12 : 0 ≤ m - 2*ep := by clear * - h8; omega
  have u30 : 0 ≤ -o - 2*g + th := by clear * - h18; omega
  have u10 : 0 ≤ g + zd - wp := by clear * - h7; omega
  have v38r : 1 ≤ 3*(h - o + zd + P - 2*wp + zz + e2 + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 5))) (add_le_add u23 u12)) (add_le_add (add_le_add u30 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u15 (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 2)))))]
  have v38 : 1 ≤ h - o + zd + P - 2*wp + zz + e2 + pb := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 53))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 38)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 53))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 13)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 30)))))]


theorem small_exception_leaf47 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 8)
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
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 8 ≤ g1 := by clear * - h7; omega
  have u14 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u22 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u30 : 0 ≤ zd := by clear * - h18; omega
  have u29 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u12 : -8 ≤ -g1 := by clear * - h7; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v31r : -1487 ≤ 248*(h - o - 3*g - g1 + 3*wp + m + 3*e2 + R + fw - x + ep + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 104))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 184)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 163)))))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 56))))]
  have v31 : -5 ≤ h - o - 3*g - g1 + 3*wp + m + 3*e2 + R + fw - x + ep + pb := by clear * - v31r; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u10 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u20 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have u15 : 1 ≤ zz := by clear * - h8; omega
  have v33r : -307 ≤ 120*(-o - 3*g + wp + 2*m + th - loss - x - ep - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 92)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 76)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 104))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 88)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 16))))))]
  have v33 : -2 ≤ -o - 3*g + wp + 2*m + th - loss - x - ep - pb := by clear * - v33r; omega
  have v34r : -1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u21 u20)]
  have v34 : 0 ≤ -h + th - ep - pb := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 64)))))) (add_le_add (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 88))))]


theorem small_exception_leaf48 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : g1 = 8)
    (h8 : zd = 0)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u12 : 8 ≤ g1 := by clear * - h7; omega
  have u13 : 0 ≤ -zd := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u20 : 0 ≤ o := by clear * - h12; omega
  have u21 : 0 ≤ -pb := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u27 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)))))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 64)))]


theorem small_exception_leaf49 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 8)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 8 ≤ g1 := by clear * - h7; omega
  have u14 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ m := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u30 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 12))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 40))))]


theorem small_exception_leaf50 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : g1 = 8)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u13 : 8 ≤ g1 := by clear * - h7; omega
  have u14 : -1 ≤ -zz := by clear * - h8; omega
  have u16 : 0 ≤ h := by clear * - h9; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u19 : 0 ≤ m := by clear * - h11; omega
  have u20 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u21 : 0 ≤ o := by clear * - h13; omega
  have u22 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u30 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 12))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 40))))]


theorem small_exception_leaf51 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : zd = 0)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : fw = wp + (R - g1))
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u11 : 0 ≤ -zd := by clear * - h7; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u18 : 0 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u24 : 0 ≤ o - zz - 2*e2 := by clear * - h14; omega
  have u25 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 24))))))]


theorem small_exception_leaf52 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 8)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ m)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 8 ≤ g1 := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ m := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 40)))))]


theorem small_exception_leaf53 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = 8)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ m)
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 8 ≤ g1 := by clear * - h8; omega
  have u15 : -1 ≤ -zz := by clear * - h9; omega
  have u17 : 0 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u20 : 0 ≤ m := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 40)))))]


theorem small_exception_leaf54 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 16 ≤ g1)
    (h8 : zd = 0)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : pb = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 1 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u9 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have u11 : 16 ≤ g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zd := by clear * - h8; omega
  have u15 : 1 ≤ zz := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ -pb := by clear * - h12; omega
  have u22 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 32)))))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 32))))]


theorem small_exception_leaf55 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 0)
    (h8 : 16 ≤ g1)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - R - pb ≤ P)
    (h13 : 2 * pb - (th - ep - h) = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 1 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u31 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 360))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 124)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 272)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 45))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 68))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 120)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 272)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 136))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 240)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 56)))))]


theorem small_exception_leaf56 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g1 - 8 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : 2 * ep - m = 0)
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
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ zd := by clear * - h18; omega
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u21 : 1 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u26 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u11 : 0 ≤ m - 2*ep := by clear * - h7; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u8 : -8 ≤ -g1 + chg := by clear * - h5; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have v30r : -1239 ≤ 248*(h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 176)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 144)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 208))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 85)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56))))]
  have v30 : -4 ≤ h - o - 3*g - g1 + 3*wp + 2*m + e2 - loss + R - fw - x - ep + pb + chg := by clear * - v30r; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h12; omega
  have v39r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u21 u19)]
  have v39 : 1 ≤ pb := by clear * - v39r; omega
  have u9 : 0 ≤ g + zd - wp := by clear * - h6; omega
  have v32r : -583 ≤ 168*(-o + zd + wp + 2*m + 2*e2 - loss - fw - x - 3*ep - pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 88))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 112)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 85))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40))))))]
  have v32 : -3 ≤ -o + zd + wp + 2*m + 2*e2 - loss - fw - x - 3*ep - pb + chg := by clear * - v32r; omega
  have u6 : 0 ≤ P - 2*wp - e2 := by clear * - h3; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u4 : 0 ≤ g1 - k - R + sc := by clear * - h2; omega
  have v36r : -293 ≤ 104*(h - o - 2*g - g1 + zd + P - wp + m + zz - 24*k + 24*loss + R - 39*x + 24*sc - ep + 2*pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 103)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 68))))]
  have v36 : -2 ≤ h - o - 2*g - g1 + zd + P - wp + m + zz - 24*k + 24*loss + R - 39*x + 24*sc - ep + 2*pb - 4*chg := by clear * - v36r; omega
  have v33r : -257 ≤ 168*(h - o - g1 + zd + wp + 3*m + 2*e2 - th - 23*k + 22*loss + R - fw - 41*x + 23*sc - ep - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 167)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 64)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 160))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 144))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 144))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 64)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 83))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 128))))))]
  have v33 : -1 ≤ h - o - g1 + zd + wp + 3*m + 2*e2 - th - 23*k + 22*loss + R - fw - 41*x + 23*sc - ep - 4*chg := by clear * - v33r; omega
  have v35r : -9 ≤ 2*(h - o - g - g1 + zd + P - wp + m + zz + e2 + R - ep + pb + chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v32 u21) (add_le_add u28 u6)) (add_le_add (add_le_add u17 u25) (add_le_add u18 u8))) (add_le_add (add_le_add (add_le_add u9 u14) (add_le_add u15 u2)) u22))]
  have v35 : -4 ≤ h - o - g - g1 + zd + P - wp + m + zz + e2 + R - ep + pb + chg := by clear * - v35r; omega
  have v40r : -953 ≤ 159*(3*h - 2*o - g - 2*g1 + 3*zd + 2*P + 4*m + 2*zz + 3*e2 - 2*th - 32*k + 30*loss + 2*R - 2*fw - 53*x + 32*sc - 3*ep + 4*pb - 3*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 118)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 115)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 158))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 140)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 148)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 127)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 101)))))) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)))]
  have v40 : -5 ≤ 3*h - 2*o - g - 2*g1 + 3*zd + 2*P + 4*m + 2*zz + 3*e2 - 2*th - 32*k + 30*loss + 2*R - 2*fw - 53*x + 32*sc - 3*ep + 4*pb - 3*chg := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 37))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 77))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 109)))))) v40)]


theorem small_exception_leaf57 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 0 ≤ g)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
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
  have u11 : 16 ≤ g1 := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u24 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40))))))]


theorem small_exception_leaf58 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ m := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 40))))]


theorem small_exception_leaf59 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - m = 0)
    (h7 : 16 ≤ g1)
    (h8 : zz = 1)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : g - R - pb ≤ P)
    (h13 : 0 ≤ o)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u12 : 16 ≤ g1 := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u18 : 0 ≤ m := by clear * - h11; omega
  have u19 : 0 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : 0 ≤ o := by clear * - h13; omega
  have u21 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u29 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 40))))]


theorem small_exception_leaf60 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : g + zd = g1 + yd)
    (h7 : zd = 0)
    (h8 : zz = 1)
    (h9 : loss = -(o + 2 * fw))
    (h10 : 0 ≤ m)
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : pb = 0)
    (h14 : th - m - a = 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 1 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u11 : 0 ≤ -zd := by clear * - h7; omega
  have u14 : 1 ≤ zz := by clear * - h8; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u17 : 0 ≤ m := by clear * - h10; omega
  have u18 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u19 : 0 ≤ o := by clear * - h12; omega
  have u20 : 0 ≤ -pb := by clear * - h13; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u30 : 0 ≤ yd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 10))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 24))))]


theorem small_exception_leaf61 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : 16 ≤ g1)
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
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zd := by clear * - h9; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u18 : 0 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 248))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 177)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 36)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 248))))]


theorem small_exception_leaf62 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - 8 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - m = 0)
    (h8 : 16 ≤ g1)
    (h9 : zd = 0)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - R - pb ≤ P)
    (h14 : 0 ≤ o)
    (h15 : 2 * pb - (th - ep - h) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u7 : -8 ≤ -g1 + chg := by clear * - h4; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u10 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 16 ≤ g1 := by clear * - h8; omega
  have u14 : 0 ≤ -zd := by clear * - h9; omega
  have u16 : -1 ≤ -zz := by clear * - h10; omega
  have u18 : 0 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u21 : 0 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ o := by clear * - h14; omega
  have u23 : -1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u27 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 200))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 120)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 248))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 224)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 177)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 48)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 216)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 36)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 248))))]


theorem small_exception_leaf63 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 0 ≤ g)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : pb = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 1 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u9 : 0 ≤ g := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -pb := by clear * - h12; omega
  have u21 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 32))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 20))))]


theorem small_exception_leaf64 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : 1 ≤ a)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : 2 * ep - m = 1)
    (h7 : g1 = 0)
    (h8 : 0 ≤ h)
    (h9 : loss = -(o + 2 * fw))
    (h10 : g - R - pb ≤ P)
    (h11 : 0 ≤ o)
    (h12 : 2 * pb - (th - ep - h) = 0)
    (h13 : th - m - a = 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : th ≤ 2 * m)
    (h16 : loss ≤ 2 * m - th)
    (h17 : 0 ≤ wp)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u5 : 1 ≤ a := by clear * - h3; omega
  have u6 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u8 : 0 ≤ chg := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -g1 := by clear * - h7; omega
  have u13 : 0 ≤ h := by clear * - h8; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -g + P + R + pb := by clear * - h10; omega
  have u17 : 0 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h12; omega
  have u21 : 0 ≤ -a - m + th - 2*R := by clear * - h13; omega
  have u23 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u26 : 0 ≤ wp := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 8)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 20))))]


theorem small_exception_leaf65 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg : ℤ)
    (h0 : 24*((loss-k)+sc)>40*x+5*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : sc = k + R - g1)
    (h4 : 1 ≤ a)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - R - pb ≤ P)
    (h12 : 0 ≤ o)
    (h13 : 0 ≤ th - ep - h)
    (h14 : 2 * pb - (th - ep - h) = 1)
    (h15 : th - m - a = 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 1 ≤ -24*k + 24*loss - 40*x + 24*sc - 5*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have u7 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u9 : 0 ≤ chg := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -g1 := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u15 : 0 ≤ -o - loss - 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u20 : -1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have u26 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u23 : 0 ≤ -a - m + th - 2*R := by clear * - h15; omega
  have u19 : 0 ≤ -h + th - ep := by clear * - h13; omega
  have u6 : 1 ≤ a := by clear * - h4; omega
  have v29r : 1 ≤ 4*(-h + o + g + P - m + th - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u23 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u6 u18))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))))]
  have v29 : 1 ≤ -h + o + g + P - m + th - pb := by clear * - v29r; omega
  have v31r : 3 ≤ 4*(o + P - m + th - R) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)) u20) (add_le_add u27 u11)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u19) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))))]
  have v31 : 1 ≤ o + P - m + th - R := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 8)))))) (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
