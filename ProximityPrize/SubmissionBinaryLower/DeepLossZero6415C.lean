import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_zero_leaf44 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : g1 = 0)
    (h7 : zz = 0)
    (h8 : -1 ≤ h)
    (h9 : loss = -(o + 2 * fw))
    (h10 : m ≤ 2 * th)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 0)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th + 2)
    (h16 : o = 2 * e2 + zz)
    (h17 : 0 ≤ wp)
    (h18 : th = o + 2 * g) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : -1 ≤ h := by clear * - h8; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ o := by clear * - h12; omega
  have u19 : 1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ wp := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 48)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 39))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 138))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 138)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 164))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 30))))]


theorem loss_zero_leaf45 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : g1 = 0)
    (h7 : zz = 0)
    (h8 : -1 ≤ h)
    (h9 : loss = -(o + 2 * fw))
    (h10 : m ≤ 2 * th)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 1)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th + 2)
    (h16 : o = 2 * e2 + zz)
    (h17 : 0 ≤ wp)
    (h18 : th = o + 2 * g) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u6 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u9 : 0 ≤ -g1 := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : -1 ≤ h := by clear * - h8; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h9; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ wp := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u14 : 0 ≤ -o - loss - 2*fw := by clear * - h9; omega
  have u4 : 0 ≤ P - 2*wp - e2 := by clear * - h2; omega
  have u25 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u16 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u22 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u12 : 0 ≤ zz := by clear * - h7; omega
  have u10 : 0 ≤ g1 := by clear * - h6; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v31r : 1088 ≤ 41*(o + g + 15*g1 + P - wp + m - e2 - th - 2*k - loss - 14*R - 42*x - 2*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 158))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 108)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 136)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 152)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 56)))))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 84)))]
  have v31 : 27 ≤ o + g + 15*g1 + P - wp + m - e2 - th - 2*k - loss - 14*R - 42*x - 2*ep - 5*chg := by clear * - v31r; omega
  have v32r : -1 ≤ 2*(-m + th + ep - pb) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) u16) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2))))]
  have v32 : 0 ≤ -m + th + ep - pb := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 336)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 141))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 29))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 81))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 141))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 23)))))) (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 50))))]


theorem loss_zero_leaf46 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : g1 = H)
    (h10 : zz = 1)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : pb = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h17 : 6 * H ≤ 16 * az)
    (h18 : loss ≤ 2 * m - th + 2)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u15 : 0 ≤ -g1 + H := by clear * - h9; omega
  have u17 : -1 ≤ -zz := by clear * - h10; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u21 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u22 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u23 : 0 ≤ -pb := by clear * - h14; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u27 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h16; omega
  have u29 : 0 ≤ -3*H + 8*az := by clear * - h17; omega
  have u30 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u33 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u35 : 0 ≤ zd := by clear * - h21; omega
  have u9 : 0 ≤ P - 2*wp - e2 := by clear * - h5; omega
  have u34 : 0 ≤ -o - 2*g + th := by clear * - h20; omega
  have u32 : 0 ≤ o - zz - 2*e2 := by clear * - h19; omega
  have u16 : 0 ≤ g1 - H := by clear * - h9; omega
  have u11 : 0 ≤ g + zd - wp := by clear * - h7; omega
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u24 : 0 ≤ pb := by clear * - h14; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have v37r : 25 ≤ 3*(o - g + g1 + zd + P - 2*wp + m - zz - 2*e2 + th + 2*fw + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 4)))))]
  have v37 : 9 ≤ o - g + g1 + zd + P - 2*wp + m - zz - 2*e2 + th + 2*fw + pb := by clear * - v37r; omega
  have u18 : 1 ≤ zz := by clear * - h10; omega
  have v39r : 35 ≤ 8*(o + g + 2*zd + 2*P - 3*wp - e2 + th + R + fw + 2*pb + az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 18))) (add_le_add u30 (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add u20 (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26))) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 20)))))]
  have v39 : 5 ≤ o + g + 2*zd + 2*P - 3*wp - e2 + th + R + fw + 2*pb + az := by clear * - v39r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u13 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have v40r : 251 ≤ 8*(2*g + 13*g1 + 2*zd + P - 2*wp + zz + e2 - 3*k + kr - 13*R - 39*x + 2*Vv - sc + pb - 5*chg - 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 848)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 768)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 159)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 615))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 159))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 820)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 134)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 684)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 180)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 364))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 768)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 858)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 410)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 684))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 576)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 678)))) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 236))))]
  have v40 : 32 ≤ 2*g + 13*g1 + 2*zd + P - 2*wp + zz + e2 - 3*k + kr - 13*R - 39*x + 2*Vv - sc + pb - 5*chg - 3*az := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 954)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 306)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 182)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 476))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 150))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 312)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 89))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 178)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 182)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 192))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 50)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 89)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 384))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 281)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 322)))) (add_le_add (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 18)))))]


theorem loss_zero_leaf47 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - m = 0)
    (h10 : g1 = H)
    (h11 : zz = 1)
    (h12 : -1 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : m ≤ 2 * th)
    (h15 : g - 1 - R - pb ≤ P)
    (h16 : 2 * pb - (th - ep - h - 1) = 0)
    (h17 : fw = wp + (R - g1))
    (h18 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h19 : 6 * H ≤ 16 * az)
    (h20 : loss ≤ 2 * m - th + 2)
    (h21 : o = 2 * e2 + zz)
    (h22 : th = o + 2 * g)
    (h23 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u16 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -g1 + H := by clear * - h10; omega
  have u19 : -1 ≤ -zz := by clear * - h11; omega
  have u21 : -1 ≤ h := by clear * - h12; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u24 : 0 ≤ -m + 2*th := by clear * - h14; omega
  have u25 : -1 ≤ -g + P + R + pb := by clear * - h15; omega
  have u26 : 1 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u28 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u30 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u32 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u33 : -2 ≤ 2*m - th - loss := by clear * - h20; omega
  have u34 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u36 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u38 : 0 ≤ zd := by clear * - h23; omega
  have u22 : 0 ≤ -o - loss - 2*fw := by clear * - h13; omega
  have u29 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u20 : 1 ≤ zz := by clear * - h11; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have v40r : 11 ≤ 3*(-o - g + wp + zz + 2*e2 + 2*th - loss - pb + H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 11))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 4)))))]
  have v40 : 4 ≤ -o - g + wp + zz + 2*e2 + 2*th - loss - pb + H := by clear * - v40r; omega
  have u27 : -1 ≤ h - th + ep + 2*pb := by clear * - h16; omega
  have u13 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u9 : 0 ≤ P - 2*wp - e2 := by clear * - h5; omega
  have v39r : 31 ≤ 3*(-o - g + wp + zz + e2 - loss - fw + ep + H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)) u24))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 8))) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 8)))))]
  have v39 : 11 ≤ -o - g + wp + zz + e2 - loss - fw + ep + H := by clear * - v39r; omega
  have u7 : 0 ≤ -kr + 2*x + Vv := by clear * - h4; omega
  have u18 : 0 ≤ g1 - H := by clear * - h10; omega
  have v43r : 283 ≤ 8*(h - g + 14*g1 + zd + P + zz + e2 - th - 4*k - 14*R + fw - 37*x + 3*Vv + 2*ep + 2*pb - 5*chg + H - 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 1484)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 105))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 1344)) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 59)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 289)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 1061))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 1155)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 252))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 551)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 280))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 578)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 1344)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 569)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 1344))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 961)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 245)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 807)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 451)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 1421)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 504)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 383))) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 413)))))]
  have v43 : 36 ≤ h - g + 14*g1 + zd + P + zz + e2 - th - 4*k - 14*R + fw - 37*x + 3*Vv + 2*ep + 2*pb - 5*chg + H - 3*az := by clear * - v43r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 956))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 92)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 324)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 92))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 440)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 162))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 316)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 70)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 94)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 161))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 140)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 86)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 204)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 92))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 94)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 392)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 298))) (add_le_add (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 332)) (mul_le_mul_of_nonneg_left v43 (by decide : (0 : ℤ) ≤ 16))))))]


theorem loss_zero_leaf48 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : 0 ≤ chg)
    (h7 : wp = g + zd)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - m = 0)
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
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ g1 - k - R + sc := by clear * - h3; omega
  have u6 : 0 ≤ kr - 2*x - Vv := by clear * - h4; omega
  have u8 : 0 ≤ -P + 2*wp + e2 := by clear * - h5; omega
  have u10 : 0 ≤ chg := by clear * - h6; omega
  have u12 : 0 ≤ -g - zd + wp := by clear * - h7; omega
  have u14 : 0 ≤ k - 2*kr := by clear * - h8; omega
  have u16 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ -g1 + H := by clear * - h10; omega
  have u19 : -1 ≤ -zz := by clear * - h11; omega
  have u21 : -1 ≤ h := by clear * - h12; omega
  have u23 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u24 : -1 ≤ -g + P + R + pb := by clear * - h14; omega
  have u26 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u28 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u30 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u32 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u33 : -2 ≤ 2*m - th - loss := by clear * - h20; omega
  have u34 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u36 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u38 : 0 ≤ zd := by clear * - h23; omega
  have u27 : 0 ≤ h - th + ep + 2*pb := by clear * - h16; omega
  have u25 : 1 ≤ -h + th - ep := by clear * - h15; omega
  have v43r : 1 ≤ 2*(pb) := by linarith only [(add_le_add u27 u25)]
  have v43 : 1 ≤ pb := by clear * - v43r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u31 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h18; omega
  have u22 : 0 ≤ -o - loss - 2*fw := by clear * - h13; omega
  have u29 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have v39r : 55 ≤ 6*(-o - g + wp + e2 - loss - fw + ep + H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u26 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) u25) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 4)))))]
  have v39 : 10 ≤ -o - g + wp + e2 - loss - fw + ep + H := by clear * - v39r; omega
  have u13 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u9 : 0 ≤ P - 2*wp - e2 := by clear * - h5; omega
  have u37 : 0 ≤ -o - 2*g + th := by clear * - h22; omega
  have u20 : 1 ≤ zz := by clear * - h11; omega
  have v44r : 6009 ≤ 176*(-o - 3*g + 15*g1 + P - wp + zz + th - 4*k + kr - 15*R + fw - 43*x - Vv + sc + pb - 5*chg - H + 5*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 174)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 104))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 94))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 164))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 82)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 148)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 101))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 82)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 110)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 140)))) (add_le_add (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 68)))))]
  have v44 : 35 ≤ -o - 3*g + 15*g1 + P - wp + zz + th - 4*k + kr - 15*R + fw - 43*x - Vv + sc + pb - 5*chg - H + 5*az := by clear * - v44r; omega
  have v45r : 21 ≤ 4*(-o - 2*g + P - wp + zz + e2 + th + fw + pb + H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 2)) u27) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 2)))))]
  have v45 : 6 ≤ -o - 2*g + P - wp + zz + e2 + th + fw + pb + H := by clear * - v45r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 848)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 272)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 146)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 382))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 144)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 174))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 274))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 348)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 87)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 124)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 348))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 196)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 96)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 38)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 87))) (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 348)) (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 283)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 286)) (mul_le_mul_of_nonneg_left v43 (by decide : (0 : ℤ) ≤ 550))) (add_le_add (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 6))))))]


theorem loss_zero_leaf49 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : pb = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u21 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -pb := by clear * - h15; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 22)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 62))))]


theorem loss_zero_leaf50 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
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
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : -1 ≤ h := by clear * - h12; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u22 : -1 ≤ -g + P + R + pb := by clear * - h14; omega
  have u23 : -1 ≤ o := by clear * - h15; omega
  have u24 : 1 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u28 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u33 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 61)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 122)))))]


theorem loss_zero_leaf51 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : g1 = H)
    (h9 : zz = 1)
    (h10 : -1 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : -1 ≤ o)
    (h14 : 0 ≤ th - ep - h - 1)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u13 : 0 ≤ g1 - H := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : -1 ≤ h := by clear * - h10; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u20 : -1 ≤ o := by clear * - h13; omega
  have u21 : 1 ≤ -h + th - ep := by clear * - h14; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u26 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u31 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 15)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 15)))) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 82))))]


theorem loss_zero_leaf52 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : pb = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u21 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -pb := by clear * - h15; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u31 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 22)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 22)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 62))))]


theorem loss_zero_leaf53 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zz = 1)
    (h11 : -1 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : 0 ≤ th - ep - h - 1)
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
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : -1 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u20 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : -1 ≤ o := by clear * - h14; omega
  have u22 : 1 ≤ -h + th - ep := by clear * - h15; omega
  have u23 : 1 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u25 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u27 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u28 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u30 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u32 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 69)))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_zero_leaf54 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : -1 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : g - 1 - R - pb ≤ P)
    (h15 : -1 ≤ o)
    (h16 : 2 * pb - (th - ep - h - 1) = 1)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th + 2)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : -1 ≤ h := by clear * - h12; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u22 : -1 ≤ -g + P + R + pb := by clear * - h14; omega
  have u23 : -1 ≤ o := by clear * - h15; omega
  have u24 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u26 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u28 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u29 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u31 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u33 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 61)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 122)))))]


theorem loss_zero_leaf55 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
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
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : 0 ≤ -pb := by clear * - h13; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : -2 ≤ 2*m - th - loss := by clear * - h15; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u28 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 42))) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 82))))]


theorem loss_zero_leaf56 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : -1 ≤ h)
    (h11 : loss = -(o + 2 * fw))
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
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : -1 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : 1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 164))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 19))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 61)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 80)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 124))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 164)))))]


theorem loss_zero_leaf57 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : g1 - H ≤ chg)
    (h4 : wp = g + zd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : -1 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : -1 ≤ o)
    (h14 : 0 ≤ th - ep - h - 1)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h3; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h4; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ g := by clear * - h7; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : -1 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u19 : -1 ≤ o := by clear * - h13; omega
  have u22 : 0 ≤ h - th + ep + 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u25 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u30 : 0 ≤ zd := by clear * - h20; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u16 : 0 ≤ -o - loss - 2*fw := by clear * - h11; omega
  have u29 : 0 ≤ -o - 2*g + th := by clear * - h19; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v31r : -115 ≤ 58*(h - o - g + 3*wp + 2*e2 - th - loss + R - 2*fw - x + 2*ep + 2*pb - H) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 38)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 32))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 16)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 16)))))]
  have v31 : -1 ≤ h - o - g + 3*wp + 2*e2 - th - loss + R - 2*fw - x + 2*ep + 2*pb - H := by clear * - v31r; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u20 : 1 ≤ -h + th - ep := by clear * - h14; omega
  have v34r : 1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u21 u20)]
  have v34 : 1 ≤ -h + th - ep - pb := by clear * - v34r; omega
  have u27 : 0 ≤ o - zz - 2*e2 := by clear * - h18; omega
  have u9 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u14 : 1 ≤ zz := by clear * - h9; omega
  have u24 : 0 ≤ g1 - wp - R + fw := by clear * - h16; omega
  have v35r : 157 ≤ 6*(-g + 13*g1 + wp + m - 2*k - loss - 13*R - fw - 40*x - 2*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)))))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2))))]
  have v35 : 27 ≤ -g + 13*g1 + wp + m - 2*k - loss - 13*R - fw - 40*x - 2*ep - 5*chg := by clear * - v35r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 30))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 35))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 42)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 60))) (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_zero_leaf58 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : m ≤ 2 * th)
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : -1 ≤ o)
    (h14 : pb = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th + 2)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h11; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : -1 ≤ o := by clear * - h13; omega
  have u20 : 0 ≤ -pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_zero_leaf59 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : -1 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : 2 * pb - (th - ep - h - 1) = 0)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : -1 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : -1 ≤ o := by clear * - h14; omega
  have u21 : 1 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u25 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u30 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 208)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 164))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 39))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 138))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 30)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 138)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 30)))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 164))))]


theorem loss_zero_leaf60 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : -1 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : g - 1 - R - pb ≤ P)
    (h13 : -1 ≤ o)
    (h14 : 0 ≤ th - ep - h - 1)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th + 2)
    (h18 : o = 2 * e2 + zz)
    (h19 : th = o + 2 * g)
    (h20 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : -1 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h12; omega
  have u19 : -1 ≤ o := by clear * - h13; omega
  have u20 : 1 ≤ -h + th - ep := by clear * - h14; omega
  have u21 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u25 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u30 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 15)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 15)))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 82))))]


theorem loss_zero_leaf61 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : g1 - H ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : 2 * H ≤ g1)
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
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : 0 ≤ -zd := by clear * - h10; omega
  have u16 : -1 ≤ -zz := by clear * - h11; omega
  have u18 : 0 ≤ m := by clear * - h12; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : -1 ≤ o := by clear * - h14; omega
  have u21 : 0 ≤ -pb := by clear * - h15; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u25 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)))))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_zero_leaf62 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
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
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 210))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 78))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 61)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 83)))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 122)))))]


theorem loss_zero_leaf63 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : -1 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : 0 ≤ th - ep - h - 1)
    (h16 : 2 * pb - (th - ep - h - 1) = 1)
    (h17 : fw = wp + (R - g1))
    (h18 : loss ≤ 2 * m - th + 2)
    (h19 : o = 2 * e2 + zz)
    (h20 : th = o + 2 * g)
    (h21 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u9 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u16 : -1 ≤ h := by clear * - h11; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : -1 ≤ o := by clear * - h14; omega
  have u21 : 1 ≤ -h + th - ep := by clear * - h15; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u26 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u27 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u29 : 0 ≤ o + 2*g - th := by clear * - h20; omega
  have u31 : 0 ≤ yd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 69)))) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_zero_leaf64 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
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
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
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


theorem loss_zero_leaf65 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
