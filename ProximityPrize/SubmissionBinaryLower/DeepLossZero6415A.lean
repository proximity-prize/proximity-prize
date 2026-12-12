import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_zero_leaf0 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ m)
    (h10 : -1 ≤ o)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : -1 ≤ o := by clear * - h10; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u18 : -2 ≤ -loss := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_zero_leaf1 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ m)
    (h10 : -1 ≤ o)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u18 : -2 ≤ -loss := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u20 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have u11 : 1 ≤ zz := by clear * - h7; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u15 : -1 ≤ o := by clear * - h10; omega
  have v21r : 1 ≤ 2*(o + wp - e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) u15)]
  have v21 : 1 ≤ o + wp - e2 := by clear * - v21r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 35))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_zero_leaf2 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : P = e2 + 2 * wp)
    (h5 : g1 - H ≤ chg)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : 0 ≤ m)
    (h12 : -1 ≤ o)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2)
    (h15 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 0 ≤ -P + 2*wp + e2 := by clear * - h4; omega
  have u7 : 0 ≤ -g1 + chg + H := by clear * - h5; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u12 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u16 : 0 ≤ m := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u20 : -2 ≤ -loss := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_zero_leaf3 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 0)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ m)
    (h10 : -1 ≤ o)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : -1 ≤ o := by clear * - h10; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u18 : -2 ≤ -loss := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)))))]


theorem loss_zero_leaf4 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ m)
    (h10 : -1 ≤ o)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u18 : -2 ≤ -loss := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u20 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have u11 : 1 ≤ zz := by clear * - h7; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u15 : -1 ≤ o := by clear * - h10; omega
  have v21r : 1 ≤ 2*(o + wp - e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) u15)]
  have v21 : 1 ≤ o + wp - e2 := by clear * - v21r; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have v23r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u9 u14)]
  have v23 : 1 ≤ ep := by clear * - v23r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 28))) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 6))))]


theorem loss_zero_leaf5 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 1)
    (h8 : loss = -(o + 2 * fw))
    (h9 : 0 ≤ m)
    (h10 : -1 ≤ o)
    (h11 : fw = wp + (R - g1))
    (h12 : loss ≤ 2)
    (h13 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : -1 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ o + loss + 2*fw := by clear * - h8; omega
  have u16 : 0 ≤ -g1 + wp + R - fw := by clear * - h11; omega
  have u18 : -2 ≤ -loss := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u20 : 0 ≤ o - zz - 2*e2 := by clear * - h13; omega
  have u11 : 1 ≤ zz := by clear * - h7; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u15 : -1 ≤ o := by clear * - h10; omega
  have v21r : 1 ≤ 2*(o + wp - e2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) u15)]
  have v21 : 1 ≤ o + wp - e2 := by clear * - v21r; omega
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have v23r : 1 ≤ 2*(ep) := by linarith only [(add_le_add u9 u14)]
  have v23 : 1 ≤ ep := by clear * - v23r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 28))) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 6))))]


theorem loss_zero_leaf6 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ P)
    (h3 : P = e2 + 2 * wp)
    (h4 : 0 ≤ chg)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : 0 ≤ g)
    (h8 : g1 = 0)
    (h9 : zz = 0)
    (h10 : 0 ≤ m)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : pb = 0)
    (h14 : o = 2 * e2 + zz) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ P := by clear * - h2; omega
  have u4 : 0 ≤ -P + 2*wp + e2 := by clear * - h3; omega
  have u6 : 0 ≤ chg := by clear * - h4; omega
  have u7 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ g := by clear * - h7; omega
  have u11 : 0 ≤ -g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ m := by clear * - h10; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 21)))))]


theorem loss_zero_leaf7 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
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


theorem loss_zero_leaf8 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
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


theorem loss_zero_leaf9 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th + 2)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u16 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u19 : 0 ≤ o - zz - 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u21 : 0 ≤ -o - 2*g + th := by clear * - h13; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u17 : -2 ≤ 2*m - th - loss := by clear * - h11; omega
  have u6 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u4 : 0 ≤ g + zd - wp := by clear * - h3; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u10 : 1 ≤ zz := by clear * - h6; omega
  have u13 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have v23r : 31 ≤ 82*(-2*o + zd - wp - m + zz + e2 + th - loss - 2*fw) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 75))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 54))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42)))))]
  have v23 : 1 ≤ -2*o + zd - wp - m + zz + e2 + th - loss - 2*fw := by clear * - v23r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) u9) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) u16)) (add_le_add (add_le_add u19 u20) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_zero_leaf10 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : sc = k + R - g1)
    (h4 : Vv = kr - 2 * x)
    (h5 : 0 ≤ chg)
    (h6 : wp = g1 + yd)
    (h7 : k = 2 * kr)
    (h8 : 2 * ep - 2 ≤ k)
    (h9 : 2 * ep - m = 0)
    (h10 : g1 = H)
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
  have u15 : 0 ≤ -m + 2*ep := by clear * - h9; omega
  have u17 : 0 ≤ g1 - H := by clear * - h10; omega
  have u18 : -1 ≤ -zz := by clear * - h11; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u22 : -1 ≤ o := by clear * - h13; omega
  have u23 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u29 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  have u33 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 159)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 80)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 4)) u28) (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 122)))) (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 4)))))]


theorem loss_zero_leaf11 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th + 2)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u5 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 1 ≤ zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u18 : 0 ≤ o - zz - 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  have u10 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u16 : -2 ≤ 2*m - th - loss := by clear * - h11; omega
  have u8 : -1 ≤ -zz := by clear * - h6; omega
  have u15 : 0 ≤ 2*m - th := by clear * - h10; omega
  have v23r : -3 ≤ 2*(-o + 2*m + e2 - th - loss - fw) := by linarith only [(add_le_add (add_le_add (add_le_add u10 u17) (add_le_add u16 u8)) u15)]
  have v23 : -1 ≤ -o + 2*m + e2 - th - loss - fw := by clear * - v23r; omega
  have u20 : 0 ≤ -o - 2*g + th := by clear * - h13; omega
  have v24r : -1 ≤ 2*(-o - g + m + e2) := by linarith only [(add_le_add (add_le_add u20 u17) (add_le_add u8 u15))]
  have v24 : 0 ≤ -o - g + m + e2 := by clear * - v24r; omega
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u14 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have v25r : 811 ≤ 31*(-o - g + 14*g1 + 2*m + e2 - th - 2*k - loss - 14*R - 41*x - ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 61)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 59))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 34))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 20)))))]
  have v25 : 27 ≤ -o - g + 14*g1 + 2*m + e2 - th - 2*k - loss - 14*R - 41*x - ep - 5*chg := by clear * - v25r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 61))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 27)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 68))) v25)))]


theorem loss_zero_leaf12 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ P)
    (h4 : sc = k + R - g1)
    (h5 : Vv = kr - 2 * x)
    (h6 : P = e2 + 2 * wp)
    (h7 : g1 - H ≤ chg)
    (h8 : k = 2 * kr)
    (h9 : 2 * ep - 2 ≤ k)
    (h10 : 2 * ep - m = 0)
    (h11 : 2 * H ≤ g1)
    (h12 : zz = 1)
    (h13 : loss = -(o + 2 * fw))
    (h14 : -1 ≤ o)
    (h15 : ep ≤ th - m)
    (h16 : fw = wp + (R - g1))
    (h17 : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (h18 : 16 * az ≤ 5 * H)
    (h19 : loss ≤ 2 * m - th + 2)
    (h20 : o = 2 * e2 + zz)
    (h21 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ P := by clear * - h3; omega
  have u5 : 0 ≤ -g1 + k + R - sc := by clear * - h4; omega
  have u8 : 0 ≤ -kr + 2*x + Vv := by clear * - h5; omega
  have u9 : 0 ≤ -P + 2*wp + e2 := by clear * - h6; omega
  have u11 : 0 ≤ -g1 + chg + H := by clear * - h7; omega
  have u12 : 0 ≤ -k + 2*kr := by clear * - h8; omega
  have u14 : -2 ≤ k - 2*ep := by clear * - h9; omega
  have u16 : 0 ≤ -m + 2*ep := by clear * - h10; omega
  have u17 : 0 ≤ g1 - 2*H := by clear * - h11; omega
  have u18 : -1 ≤ -zz := by clear * - h12; omega
  have u21 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u22 : -1 ≤ o := by clear * - h14; omega
  have u23 : 0 ≤ -m + th - ep := by clear * - h15; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h17; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h18; omega
  have u29 : -2 ≤ 2*m - th - loss := by clear * - h19; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h20; omega
  have u32 : 0 ≤ zd := by clear * - h21; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 244))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 82)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 85)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u28 (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 81)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 4)))))]


theorem loss_zero_leaf13 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
    (h11 : loss ≤ 2 * m - th + 2)
    (h12 : o = 2 * e2 + zz)
    (h13 : th = o + 2 * g)
    (h14 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u6 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u16 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u17 : -2 ≤ 2*m - th - loss := by clear * - h11; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_zero_leaf14 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep - 2 ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 0)
    (h8 : g - 1 - R - pb ≤ P)
    (h9 : -1 ≤ o)
    (h10 : pb = 0)
    (h11 : ep ≤ th - m)
    (h12 : th ≤ 2 * m)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : -1 ≤ -g + P + R + pb := by clear * - h8; omega
  have u14 : -1 ≤ o := by clear * - h9; omega
  have u15 : 0 ≤ -pb := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u18 : 0 ≤ 2*m - th := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_zero_leaf15 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : -1 ≤ h)
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 0)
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
  have u10 : 0 ≤ g := by clear * - h7; omega
  have u11 : 0 ≤ -g1 := by clear * - h8; omega
  have u13 : 0 ≤ -zz := by clear * - h9; omega
  have u15 : -1 ≤ h := by clear * - h10; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 1 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 42)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 15)))]


theorem loss_zero_leaf16 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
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
    (h10 : loss = -(o + 2 * fw))
    (h11 : g - 1 - R - pb ≤ P)
    (h12 : -1 ≤ o)
    (h13 : 2 * pb - (th - ep - h - 1) = 1)
    (h14 : ep ≤ th - m)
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
  have u9 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : -1 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u18 : -1 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -h + th - ep - 2*pb := by clear * - h13; omega
  have u21 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : -2 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 52)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 55))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_zero_leaf17 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : zz = 0)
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
  have u11 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ m := by clear * - h9; omega
  have u15 : 0 ≤ -m + 2*th := by clear * - h10; omega
  have u16 : -1 ≤ -g + P + R + pb := by clear * - h11; omega
  have u17 : -1 ≤ o := by clear * - h12; omega
  have u18 : 0 ≤ -pb := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 28)))]


theorem loss_zero_leaf18 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : g + zd ≤ wp)
    (h4 : 2 * ep - 2 ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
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
  have u8 : 0 ≤ -zz := by clear * - h6; omega
  have u11 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u12 : 0 ≤ m := by clear * - h8; omega
  have u13 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u16 : -2 ≤ 2*m - th - loss := by clear * - h11; omega
  have u17 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u19 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u21 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 56)))))]


theorem loss_zero_leaf19 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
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
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u6 : -2 ≤ k - 2*ep := by clear * - h4; omega
  have u8 : 1 ≤ -m + 2*ep := by clear * - h5; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u13 : 0 ≤ m := by clear * - h8; omega
  have u14 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u15 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u17 : -2 ≤ 2*m - th - loss := by clear * - h11; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 56)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 56)))))]


theorem loss_zero_leaf20 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : sc = k + R - g1)
    (h3 : Vv = kr - 2 * x)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : k = 2 * kr)
    (h7 : 2 * ep - 2 ≤ k)
    (h8 : 2 * ep - m = 1)
    (h9 : g1 = H)
    (h10 : zz = 1)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ m)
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
  have u3 : 0 ≤ -g1 + k + R - sc := by clear * - h2; omega
  have u6 : 0 ≤ -kr + 2*x + Vv := by clear * - h3; omega
  have u7 : 0 ≤ chg := by clear * - h4; omega
  have u9 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u10 : 0 ≤ -k + 2*kr := by clear * - h6; omega
  have u12 : -2 ≤ k - 2*ep := by clear * - h7; omega
  have u14 : 1 ≤ -m + 2*ep := by clear * - h8; omega
  have u16 : 0 ≤ g1 - H := by clear * - h9; omega
  have u17 : -1 ≤ -zz := by clear * - h10; omega
  have u22 : -1 ≤ o := by clear * - h13; omega
  have u24 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u27 : 0 ≤ -zd + zz - 4*x - 3*Vv + sc + 4*az := by clear * - h16; omega
  have u28 : 0 ≤ 5*H - 16*az := by clear * - h17; omega
  have u30 : 0 ≤ -o + zz + 2*e2 := by clear * - h19; omega
  have u32 : 0 ≤ yd := by clear * - h20; omega
  have u33 : 0 ≤ zd := by clear * - h21; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u29 : -2 ≤ 2*m - th - loss := by clear * - h18; omega
  have u31 : 0 ≤ o - zz - 2*e2 := by clear * - h19; omega
  have u11 : 0 ≤ k - 2*kr := by clear * - h6; omega
  have u13 : -1 ≤ m - 2*ep := by clear * - h8; omega
  have u25 : 0 ≤ g1 - wp - R + fw := by clear * - h15; omega
  have u18 : 1 ≤ zz := by clear * - h10; omega
  have u23 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u21 : 0 ≤ m := by clear * - h12; omega
  have u5 : 0 ≤ kr - 2*x - Vv := by clear * - h3; omega
  have v34r : -65 ≤ 83*(2*o - wp + m + zz - 2*e2 + k + 2*fw - 4*x - 3*Vv - ep + 4*H - 9*az) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 538))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 658)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 342)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 342)) (mul_le_mul_of_nonneg_left u31 (by decide : (0 : ℤ) ≤ 637))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 161))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 658)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 644)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 658))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 643)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 349)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 342)) (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 161)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 54)))) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18))))]
  have v34 : 0 ≤ 2*o - wp + m + zz - 2*e2 + k + 2*fw - 4*x - 3*Vv - ep + 4*H - 9*az := by clear * - v34r; omega
  have v36r : -1 ≤ 2*(m - ep) := by linarith only [(add_le_add u13 u21)]
  have v36 : 0 ≤ m - ep := by clear * - v36r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 37)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 630))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 406)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 1386)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 222)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 574))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 693)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 342))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 684)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 574))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 833)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 259)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 406))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 70)) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 371)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u32 (by decide : (0 : ℤ) ≤ 574)) (mul_le_mul_of_nonneg_left u33 (by decide : (0 : ℤ) ≤ 406))) (add_le_add (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 628)))))]


theorem loss_zero_leaf21 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+30)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep - 2 ≤ k)
    (h7 : 2 * ep - m = 1)
    (h8 : g1 = H)
    (h9 : zz = 1)
    (h10 : loss = -(o + 2 * fw))
    (h11 : -1 ≤ o)
    (h12 : ep ≤ th - m)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th + 2)
    (h15 : o = 2 * e2 + zz)
    (h16 : th = o + 2 * g)
    (h17 : 0 ≤ yd)
    (h18 : 0 ≤ zd) : False := by
  have u0 : 31 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u8 : -2 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h7; omega
  have u12 : 0 ≤ g1 - H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : -1 ≤ o := by clear * - h11; omega
  have u18 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u21 : -2 ≤ 2*m - th - loss := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ o + 2*g - th := by clear * - h16; omega
  have u26 : 0 ≤ yd := by clear * - h17; omega
  have u27 : 0 ≤ zd := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 63))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 63)))))) (add_le_add (add_le_add u24 (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 82))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 2))))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
