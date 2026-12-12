import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_zero_leaf66 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_zero_leaf67 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : P = e2 + 2 * wp)
    (h6 : g1 - H ≤ chg)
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
  have u10 : 0 ≤ -g1 + chg + H := by clear * - h6; omega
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
  have u26 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u16 : 0 ≤ g1 - H := by clear * - h9; omega
  have u24 : 0 ≤ pb := by clear * - h14; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have v37r : 25 ≤ 3*(o - 2*g + g1 + P - wp + m - zz - 2*e2 + th + 2*fw + pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 4)))))]
  have v37 : 9 ≤ o - 2*g + g1 + P - wp + m - zz - 2*e2 + th + 2*fw + pb := by clear * - v37r; omega
  have u11 : 0 ≤ g + zd - wp := by clear * - h7; omega
  have u18 : 1 ≤ zz := by clear * - h10; omega
  have v39r : 35 ≤ 8*(o + g1 + zd + 2*P - 3*wp - e2 + th + 2*fw + 2*pb + az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 18))) (add_le_add u30 (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6))) (add_le_add u20 (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26))) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 20)))))]
  have v39 : 5 ≤ o + g1 + zd + 2*P - 3*wp - e2 + th + 2*fw + 2*pb + az := by clear * - v39r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u13 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u4 : 0 ≤ -g1 + k + R - sc := by clear * - h3; omega
  have v40r : 251 ≤ 8*(2*g + 13*g1 + 2*zd + P - 3*wp + zz + e2 - 3*k + kr - 14*R + fw - 39*x + 2*Vv - sc + pb - 5*chg + H - 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 848)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 768)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 159)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 144))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 615)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 684))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 820))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 134)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 768)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 364)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 724))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 858)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 159)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 276)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 684))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 576)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 454)))) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 236))))]
  have v40 : 32 ≤ 2*g + 13*g1 + 2*zd + P - 3*wp + zz + e2 - 3*k + kr - 14*R + fw - 39*x + 2*Vv - sc + pb - 5*chg + H - 3*az := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 954)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 108))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 306)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 182)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 462))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 162)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 312)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 89))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 178)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 136)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 182)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 224))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 50)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 89)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 384))) (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 281)) (mul_le_mul_of_nonneg_left u35 (by decide : (0 : ℤ) ≤ 322)))) (add_le_add (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 18)))))]


theorem loss_zero_leaf68 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_zero_leaf69 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : P = e2 + 2 * wp)
    (h5 : 0 ≤ chg)
    (h6 : wp = g + zd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - 2 ≤ k)
    (h9 : 2 * ep - m = 1)
    (h10 : g1 = H)
    (h11 : zz = 1)
    (h12 : -1 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : m ≤ 2 * th)
    (h15 : g - 1 - R - pb ≤ P)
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
  have u25 : -1 ≤ -g + P + R + pb := by clear * - h15; omega
  have u28 : 0 ≤ -g1 + wp + R - fw := by clear * - h17; omega
  have u30 : 0 ≤ zd - zz + 4*x + 3*Vv - sc - 4*az := by clear * - h18; omega
  have u32 : 0 ≤ -3*H + 8*az := by clear * - h19; omega
  have u33 : -2 ≤ 2*m - th - loss := by clear * - h20; omega
  have u34 : 0 ≤ -o + zz + 2*e2 := by clear * - h21; omega
  have u36 : 0 ≤ o + 2*g - th := by clear * - h22; omega
  have u38 : 0 ≤ zd := by clear * - h23; omega
  have u24 : 0 ≤ -m + 2*th := by clear * - h14; omega
  have u16 : 1 ≤ -m + 2*ep := by clear * - h9; omega
  have v41r : 1 ≤ 2*(-m + th + ep) := by linarith only [(add_le_add u24 u16)]
  have v41 : 1 ≤ -m + th + ep := by clear * - v41r; omega
  have u31 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h18; omega
  have u22 : 0 ≤ -o - loss - 2*fw := by clear * - h13; omega
  have u37 : 0 ≤ -o - 2*g + th := by clear * - h22; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h7; omega
  have u14 : -2 ≤ k - 2*ep := by clear * - h8; omega
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u20 : 1 ≤ zz := by clear * - h11; omega
  have u29 : 0 ≤ g1 - wp - R + fw := by clear * - h17; omega
  have v42r : -5 ≤ 8*(-2*o - 2*g - zd - wp + 2*zz + e2 + th + k + kr - loss - 4*x - 3*Vv + ep + 3*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u37 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 6)) u12) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))))]
  have v42 : 0 ≤ -2*o - 2*g - zd - wp + 2*zz + e2 + th + k + kr - loss - 4*x - 3*Vv + ep + 3*az := by clear * - v42r; omega
  have u26 : 0 ≤ -h + th - ep - 2*pb := by clear * - h16; omega
  have u21 : -1 ≤ h := by clear * - h12; omega
  have v43r : 1 ≤ 4*(-m + th + ep - pb) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) u24) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))))]
  have v43 : 1 ≤ -m + th + ep - pb := by clear * - v43r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 146))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 19))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 6)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u34 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u36 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u38 (by decide : (0 : ℤ) ≤ 66)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v41 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 8))) (mul_le_mul_of_nonneg_left v43 (by decide : (0 : ℤ) ≤ 18)))))]


theorem loss_zero_leaf70 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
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
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_zero_leaf71 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_zero_leaf72 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : g1 + yd ≤ g + zd)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zd = 0)
    (h11 : zz = 1)
    (h12 : -1 ≤ h)
    (h13 : g - 1 - R - pb ≤ P)
    (h14 : -1 ≤ o)
    (h15 : 2 * pb - (th - ep - h - 1) = 1)
    (h16 : th ≤ 2 * m)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : 0 ≤ g - g1 - yd + zd := by clear * - h6; omega
  have u10 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : 0 ≤ -zd := by clear * - h10; omega
  have u17 : -1 ≤ -zz := by clear * - h11; omega
  have u19 : -1 ≤ h := by clear * - h12; omega
  have u20 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u21 : -1 ≤ o := by clear * - h14; omega
  have u22 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ yd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_zero_leaf73 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 1)
    (h9 : 0 ≤ m)
    (h10 : m ≤ 2 * th)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : pb = 0)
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
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have v26r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u11 u14)]
  have v26 : 1 ≤ ep := by clear * - v26r; omega
  have u23 : 0 ≤ -o - 2*g + th := by clear * - h15; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have v27r : -1 ≤ 2*(-g + th) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)) u15) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) u14))]
  have v27 : 0 ≤ -g + th := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_zero_leaf74 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_zero_leaf75 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : g - 1 - R - pb ≤ P)
    (h11 : -1 ≤ o)
    (h12 : 0 ≤ th - ep - h - 1)
    (h13 : 2 * pb - (th - ep - h - 1) = 1)
    (h14 : th ≤ 2 * m)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ yd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : -1 ≤ -zz := by clear * - h8; omega
  have u15 : -1 ≤ -g + P + R + pb := by clear * - h10; omega
  have u16 : -1 ≤ o := by clear * - h11; omega
  have u19 : 0 ≤ h - th + ep + 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u25 : 0 ≤ yd := by clear * - h17; omega
  have u18 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u17 : 1 ≤ -h + th - ep := by clear * - h12; omega
  have v27r : 1 ≤ 2*(-h + th - ep - pb) := by linarith only [(add_le_add u18 u17)]
  have v27 : 1 ≤ -h + th - ep - pb := by clear * - v27r; omega
  have u24 : 0 ≤ -o - 2*g + th := by clear * - h16; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have v28r : 1 ≤ 6*(-g + m + ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))]
  have v28 : 1 ≤ -g + m + ep := by clear * - v28r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v30r : 1159 ≤ 42*(13*g1 - 2*k - 13*R - 39*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 16))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))))]
  have v30 : 28 ≤ 13*g1 - 2*k - 13*R - 39*x - ep - 5*chg := by clear * - v30r; omega
  have u22 : 0 ≤ o - zz - 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u4 : 0 ≤ P - 2*wp - e2 := by clear * - h2; omega
  have u13 : 1 ≤ zz := by clear * - h8; omega
  have u1 : 0 ≤ wp + e2 - x := by clear * - h1; omega
  have v33r : 4 ≤ 7*(o + g + P - wp - e2 - x - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v30 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 13)))))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)))]
  have v33 : 1 ≤ o + g + P - wp - e2 - x - pb := by clear * - v33r; omega
  have v34r : 192 ≤ 7*(-h + o - g + 12*g1 + P + wp - e2 + th - k - 12*R - 39*x - 2*ep - pb - 4*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 29))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 37)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 29)))))) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 39)))]
  have v34 : 28 ≤ -h + o - g + 12*g1 + P + wp - e2 + th - k - 12*R - 39*x - 2*ep - pb - 4*chg := by clear * - v34r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 106)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 54))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 41))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 28)))))) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 2)))]


theorem loss_zero_leaf76 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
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


theorem loss_zero_leaf77 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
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
    (h14 : 2 * pb - (th - ep - h - 1) = 0)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th + 2)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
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
  have u20 : 1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u29 : 0 ≤ zd := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 61))) (add_le_add u20 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_zero_leaf78 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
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
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 61))) (add_le_add u20 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_zero_leaf79 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u6 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u8 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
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
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 82)))))]


theorem loss_zero_leaf80 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h14 : 2 * pb - (th - ep - h - 1) = 0)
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
  have u19 : 1 ≤ -h + th - ep - 2*pb := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u25 : 0 ≤ yd := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_zero_leaf81 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_zero_leaf82 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : loss = -(o + 2 * fw))
    (h12 : m ≤ 2 * th)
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
  have u12 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u19 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u20 : -1 ≤ o := by clear * - h14; omega
  have u21 : 0 ≤ -pb := by clear * - h15; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u25 : -2 ≤ 2*m - th - loss := by clear * - h17; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u28 : 0 ≤ o + 2*g - th := by clear * - h19; omega
  have u30 : 0 ≤ yd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 30)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 15)))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 82))))]


theorem loss_zero_leaf83 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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


theorem loss_zero_leaf84 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : g1 - H ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : 0 ≤ g1)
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
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h3; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u9 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u12 : 0 ≤ g1 := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u18 : -1 ≤ -g + P + R + pb := by clear * - h13; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h17; omega
  have u26 : 0 ≤ yd := by clear * - h18; omega
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u17 : 0 ≤ m := by clear * - h12; omega
  have v29r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u11 u17)]
  have v29 : 1 ≤ ep := by clear * - v29r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have v30r : 55 ≤ 2*(13*g1 - 2*k - 13*R - 39*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 11)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4))))]
  have v30 : 28 ≤ 13*g1 - 2*k - 13*R - 39*x - ep - 5*chg := by clear * - v30r; omega
  have u20 : 0 ≤ -h + th - ep - 2*pb := by clear * - h15; omega
  have u25 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u16 : -1 ≤ h := by clear * - h11; omega
  have u19 : -1 ≤ o := by clear * - h14; omega
  have v31r : -3 ≤ 4*(-g + th - pb) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u11 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) u17))]
  have v31 : 0 ≤ -g + th - pb := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 78)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 26))))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
