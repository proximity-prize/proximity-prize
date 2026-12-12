import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 6200
set_option maxHeartbeats 2800000
theorem loss_exception_leaf0 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : 2 * ep ≤ k)
    (h4 : 2 * ep - m = 0)
    (h5 : zz = 0)
    (h6 : loss = -(o + 2 * fw))
    (h7 : 0 ≤ m)
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz)
    (h12 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ k - 2*ep := by clear * - h3; omega
  have u6 : 0 ≤ -m + 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ -zz := by clear * - h5; omega
  have u10 : 0 ≤ o + loss + 2*fw := by clear * - h6; omega
  have u11 : 0 ≤ m := by clear * - h7; omega
  have u12 : 0 ≤ o := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u15 : 0 ≤ -loss := by clear * - h10; omega
  have u16 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u18 : 0 ≤ wp := by clear * - h12; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)))) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exception_leaf1 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : 2 * ep ≤ k)
    (h4 : 2 * ep - m = 0)
    (h5 : zz = 1)
    (h6 : loss = -(o + 2 * fw))
    (h7 : 0 ≤ m)
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz)
    (h12 : 0 ≤ wp) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ k - 2*ep := by clear * - h3; omega
  have u6 : 0 ≤ -m + 2*ep := by clear * - h4; omega
  have u11 : 0 ≤ m := by clear * - h7; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u18 : 0 ≤ wp := by clear * - h12; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u10 : 0 ≤ o + loss + 2*fw := by clear * - h6; omega
  have u16 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u5 : 0 ≤ m - 2*ep := by clear * - h4; omega
  have u14 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u7 : -1 ≤ -zz := by clear * - h5; omega
  have u15 : 0 ≤ -loss := by clear * - h10; omega
  have v19r : -5 ≤ 7*(g1 - wp + m + e2 - R + 2*fw - x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 14))))]
  have v19 : 0 ≤ g1 - wp + m + e2 - R + 2*fw - x - 2*ep := by clear * - v19r; omega
  have u12 : 0 ≤ o := by clear * - h8; omega
  have v20r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u16 u7) u12)]
  have v20 : 0 ≤ e2 := by clear * - v20r; omega
  have v21r : 5 ≤ 7*(14*g1 - wp + m - 2*k - 14*R + fw - 40*x - 2*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 25))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 25))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 14))))]
  have v21 : 1 ≤ 14*g1 - wp + m - 2*k - 14*R + fw - 40*x - 2*ep - 5*chg := by clear * - v21r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 53)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left v19 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 40)) v21))]


theorem loss_exception_leaf2 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : 2 * ep ≤ k)
    (h4 : 2 * ep - m = 0)
    (h5 : zz = 1)
    (h6 : loss = -(o + 2 * fw))
    (h7 : 0 ≤ m)
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz)
    (h12 : 0 ≤ wp) : False := by
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ k - 2*ep := by clear * - h3; omega
  have u6 : 0 ≤ -m + 2*ep := by clear * - h4; omega
  have u11 : 0 ≤ m := by clear * - h7; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u18 : 0 ≤ wp := by clear * - h12; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u10 : 0 ≤ o + loss + 2*fw := by clear * - h6; omega
  have u16 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u5 : 0 ≤ m - 2*ep := by clear * - h4; omega
  have u14 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u7 : -1 ≤ -zz := by clear * - h5; omega
  have u15 : 0 ≤ -loss := by clear * - h10; omega
  have v19r : -5 ≤ 7*(g1 - wp + m + e2 - R + 2*fw - x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 14))))]
  have v19 : 0 ≤ g1 - wp + m + e2 - R + 2*fw - x - 2*ep := by clear * - v19r; omega
  have u12 : 0 ≤ o := by clear * - h8; omega
  have v20r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u16 u7) u12)]
  have v20 : 0 ≤ e2 := by clear * - v20r; omega
  have v21r : 5 ≤ 7*(14*g1 - wp + m - 2*k - 14*R + fw - 40*x - 2*ep - 5*chg) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 25))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 25))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 14))))]
  have v21 : 1 ≤ 14*g1 - wp + m - 2*k - 14*R + fw - 40*x - 2*ep - 5*chg := by clear * - v21r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 53)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left v19 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 40)) v21))]


theorem loss_exception_leaf3 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : 2 * ep ≤ k)
    (h4 : 2 * ep - m = 1)
    (h5 : zz = 0)
    (h6 : loss = -(o + 2 * fw))
    (h7 : 0 ≤ m)
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz)
    (h12 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ k - 2*ep := by clear * - h3; omega
  have u6 : 1 ≤ -m + 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ -zz := by clear * - h5; omega
  have u10 : 0 ≤ o + loss + 2*fw := by clear * - h6; omega
  have u11 : 0 ≤ m := by clear * - h7; omega
  have u12 : 0 ≤ o := by clear * - h8; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u15 : 0 ≤ -loss := by clear * - h10; omega
  have u16 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u18 : 0 ≤ wp := by clear * - h12; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)))) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 28))))]


theorem loss_exception_leaf4 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : 2 * ep ≤ k)
    (h4 : 2 * ep - m = 1)
    (h5 : zz = 1)
    (h6 : loss = -(o + 2 * fw))
    (h7 : 0 ≤ m)
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz)
    (h12 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ k - 2*ep := by clear * - h3; omega
  have u6 : 1 ≤ -m + 2*ep := by clear * - h4; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u18 : 0 ≤ wp := by clear * - h12; omega
  have u10 : 0 ≤ o + loss + 2*fw := by clear * - h6; omega
  have u16 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u5 : -1 ≤ m - 2*ep := by clear * - h4; omega
  have u14 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u7 : -1 ≤ -zz := by clear * - h5; omega
  have u15 : 0 ≤ -loss := by clear * - h10; omega
  have u11 : 0 ≤ m := by clear * - h7; omega
  have v19r : -45 ≤ 28*(g1 - wp + m + e2 - R + 2*fw - x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 14))))]
  have v19 : -1 ≤ g1 - wp + m + e2 - R + 2*fw - x - 2*ep := by clear * - v19r; omega
  have u12 : 0 ≤ o := by clear * - h8; omega
  have v20r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u16 u7) u12)]
  have v20 : 0 ≤ e2 := by clear * - v20r; omega
  have v21r : -1 ≤ 2*(m - ep) := by linarith only [(add_le_add u5 u11)]
  have v21 : 0 ≤ m - ep := by clear * - v21r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left v19 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 6))))]


theorem loss_exception_leaf5 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : 2 * ep ≤ k)
    (h4 : 2 * ep - m = 1)
    (h5 : zz = 1)
    (h6 : loss = -(o + 2 * fw))
    (h7 : 0 ≤ m)
    (h8 : 0 ≤ o)
    (h9 : fw = wp + (R - g1))
    (h10 : loss ≤ 0)
    (h11 : o = 2 * e2 + zz)
    (h12 : 0 ≤ wp) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u4 : 0 ≤ k - 2*ep := by clear * - h3; omega
  have u6 : 1 ≤ -m + 2*ep := by clear * - h4; omega
  have u13 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u18 : 0 ≤ wp := by clear * - h12; omega
  have u10 : 0 ≤ o + loss + 2*fw := by clear * - h6; omega
  have u16 : 0 ≤ -o + zz + 2*e2 := by clear * - h11; omega
  have u5 : -1 ≤ m - 2*ep := by clear * - h4; omega
  have u14 : 0 ≤ g1 - wp - R + fw := by clear * - h9; omega
  have u7 : -1 ≤ -zz := by clear * - h5; omega
  have u15 : 0 ≤ -loss := by clear * - h10; omega
  have u11 : 0 ≤ m := by clear * - h7; omega
  have v19r : -45 ≤ 28*(g1 - wp + m + e2 - R + 2*fw - x - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 14))))]
  have v19 : -1 ≤ g1 - wp + m + e2 - R + 2*fw - x - 2*ep := by clear * - v19r; omega
  have u12 : 0 ≤ o := by clear * - h8; omega
  have v20r : -1 ≤ 2*(e2) := by linarith only [(add_le_add (add_le_add u16 u7) u12)]
  have v20 : 0 ≤ e2 := by clear * - v20r; omega
  have v21r : -1 ≤ 2*(m - ep) := by linarith only [(add_le_add u5 u11)]
  have v21 : 0 ≤ m - ep := by clear * - v21r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left v19 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 6))))]


theorem loss_exception_leaf6 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 1 ≤ a)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : a + h = 2 * o + yy)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : ep ≤ th - m)
    (h12 : ep ≤ a + 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : yy = 0) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 1 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u5 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : 0 ≤ -a - h + 2*o + yy := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u18 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ wp := by clear * - h16; omega
  have u25 : 0 ≤ -yy := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 116)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 29))))]


theorem loss_exception_leaf7 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep ≤ k)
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
  have u5 : 0 ≤ -g - zd + wp := by clear * - h3; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u16 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u19 : 0 ≤ o - zz - 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u11 : 0 ≤ -o - loss - 2*fw := by clear * - h7; omega
  have u21 : 0 ≤ -o - 2*g + th := by clear * - h13; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u17 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u6 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u4 : 0 ≤ g + zd - wp := by clear * - h3; omega
  have u8 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u3 : 0 ≤ chg := by clear * - h2; omega
  have u10 : 1 ≤ zz := by clear * - h6; omega
  have u13 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have v23r : 21 ≤ 82*(-2*o + zd - wp - m + zz + e2 + th - loss - 2*fw) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 75))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 54))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62)))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42)))))]
  have v23 : 1 ≤ -2*o + zd - wp - m + zz + e2 + th - loss - 2*fw := by clear * - v23r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) u9) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) u16)) (add_le_add (add_le_add u19 u20) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 2))))]


theorem loss_exception_leaf8 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 1 ≤ a)
    (h4 : 0 ≤ chg)
    (h5 : wp = g1 + yd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : g1 = H)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : ep ≤ th - m)
    (h14 : ep ≤ a + 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : 0 ≤ yd)
    (h19 : yy = 0) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 1 ≤ a := by clear * - h3; omega
  have u5 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 0 ≤ h := by clear * - h11; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u20 : 0 ≤ -m + th - ep := by clear * - h13; omega
  have u21 : 0 ≤ a + 2*R - ep := by clear * - h14; omega
  have u22 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u24 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u25 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u27 : 0 ≤ yd := by clear * - h18; omega
  have u28 : 0 ≤ -yy := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 27)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 116))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 26))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 112))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 52)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 116)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 29)))))]


theorem loss_exception_leaf9 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 1 ≤ a)
    (h4 : 0 ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : a + h = 2 * o + yy)
    (h10 : g1 = H)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : ep ≤ th - m)
    (h15 : ep ≤ a + 2 * R)
    (h16 : fw = wp + (R - g1))
    (h17 : loss ≤ 2 * m - th)
    (h18 : o = 2 * e2 + zz)
    (h19 : 0 ≤ yd)
    (h20 : yy = 0) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 1 ≤ a := by clear * - h3; omega
  have u5 : 0 ≤ chg := by clear * - h4; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u12 : 0 ≤ -a - h + 2*o + yy := by clear * - h9; omega
  have u15 : 0 ≤ g1 - H := by clear * - h10; omega
  have u16 : -1 ≤ -zz := by clear * - h11; omega
  have u18 : 0 ≤ h := by clear * - h12; omega
  have u20 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u21 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u22 : 0 ≤ a + 2*R - ep := by clear * - h15; omega
  have u23 : 0 ≤ -g1 + wp + R - fw := by clear * - h16; omega
  have u25 : 0 ≤ 2*m - th - loss := by clear * - h17; omega
  have u26 : 0 ≤ -o + zz + 2*e2 := by clear * - h18; omega
  have u28 : 0 ≤ yd := by clear * - h19; omega
  have u29 : 0 ≤ -yy := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 27)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 116))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 116)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 84)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 116)))) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 29))))]


theorem loss_exception_leaf10 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 1 ≤ a)
    (h4 : g1 - H ≤ chg)
    (h5 : wp = g + zd)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : 0 ≤ g)
    (h10 : 2 * H ≤ g1)
    (h11 : zz = 1)
    (h12 : 0 ≤ h)
    (h13 : loss = -(o + 2 * fw))
    (h14 : ep ≤ th - m)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : th = o + 2 * g)
    (h19 : yy = 0)
    (h20 : 0 ≤ zd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 1 ≤ a := by clear * - h3; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u13 : 0 ≤ g := by clear * - h9; omega
  have u14 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u15 : -1 ≤ -zz := by clear * - h11; omega
  have u17 : 0 ≤ h := by clear * - h12; omega
  have u19 : 0 ≤ o + loss + 2*fw := by clear * - h13; omega
  have u20 : 0 ≤ -m + th - ep := by clear * - h14; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u26 : 0 ≤ o + 2*g - th := by clear * - h18; omega
  have u28 : 0 ≤ -yy := by clear * - h19; omega
  have u30 : 0 ≤ zd := by clear * - h20; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 40))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 164))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 126)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 126))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 41)))) (mul_le_mul_of_nonneg_left u30 (by decide : (0 : ℤ) ≤ 168))))]


theorem loss_exception_leaf11 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 1 ≤ a)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : 0 ≤ g)
    (h9 : 0 ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : loss = -(o + 2 * fw))
    (h13 : ep ≤ a + 2 * R)
    (h14 : fw = wp + (R - g1))
    (h15 : loss ≤ 2 * m - th)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd)
    (h19 : yy = 0) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u12 : 0 ≤ g := by clear * - h8; omega
  have u13 : 0 ≤ g1 := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u18 : 0 ≤ o + loss + 2*fw := by clear * - h12; omega
  have u20 : 0 ≤ -g1 + wp + R - fw := by clear * - h14; omega
  have u23 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u27 : 0 ≤ yd := by clear * - h18; omega
  have u28 : 0 ≤ -yy := by clear * - h19; omega
  have u11 : 0 ≤ a + h - 2*o - yy := by clear * - h7; omega
  have u22 : 0 ≤ 2*m - th - loss := by clear * - h15; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u24 : 0 ≤ o - zz - 2*e2 := by clear * - h16; omega
  have u17 : 0 ≤ -o - loss - 2*fw := by clear * - h12; omega
  have u26 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u5 : 0 ≤ g1 + yd - wp := by clear * - h4; omega
  have u15 : 1 ≤ zz := by clear * - h10; omega
  have u16 : 0 ≤ h := by clear * - h11; omega
  have u29 : 0 ≤ yy := by clear * - h19; omega
  have u3 : 1 ≤ a := by clear * - h2; omega
  have v31r : 5 ≤ 4*(a + h - e2) := by linarith only [(add_le_add (add_le_add (add_le_add u11 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add u29 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3))))]
  have v31 : 2 ≤ a + h - e2 := by clear * - v31r; omega
  have u8 : 0 ≤ m - 2*ep := by clear * - h6; omega
  have u21 : 0 ≤ g1 - wp - R + fw := by clear * - h14; omega
  have v34r : 3 ≤ 5*(a + h - o - g + g1 + yd - wp + 2*m - yy - zz - e2 - loss - ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u11 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 11))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 6)))))]
  have v34 : 1 ≤ a + h - o - g + g1 + yd - wp + 2*m - yy - zz - e2 - loss - ep := by clear * - v34r; omega
  have v35r : 2 ≤ 5*(2*a + 2*h - 2*o + g1 + yd - wp + m - yy - zz - 2*e2 - loss + R - fw - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 9))) (add_le_add u28 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 9)))))]
  have v35 : 1 ≤ 2*a + 2*h - 2*o + g1 + yd - wp + m - yy - zz - 2*e2 - loss + R - fw - 2*ep := by clear * - v35r; omega
  have v45r : 3 ≤ 2*(2*a + 2*h - 3*o + g1 + yd - wp + m - loss - fw - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u29 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3))))]
  have v45 : 2 ≤ 2*a + 2*h - 3*o + g1 + yd - wp + m - loss - fw - 2*ep := by clear * - v45r; omega
  have v47r : 1 ≤ 2*(2*a + 2*h - 3*o + g1 + yd - wp + m - yy - zz - e2 - loss - fw - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 3)) u23) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) u29)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3))))]
  have v47 : 1 ≤ 2*a + 2*h - 3*o + g1 + yd - wp + m - yy - zz - e2 - loss - fw - 2*ep := by clear * - v47r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u28 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 2)))))) (add_le_add (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 4))))]


theorem loss_exception_leaf12 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 1 ≤ a)
    (h4 : g1 - H ≤ chg)
    (h5 : g + zd = g1 + yd)
    (h6 : g + zd ≤ wp)
    (h7 : 2 * ep ≤ k)
    (h8 : 2 * ep - m = 0)
    (h9 : a + h = 2 * o + yy)
    (h10 : 2 * H ≤ g1)
    (h11 : zd = 0)
    (h12 : zz = 1)
    (h13 : 0 ≤ h)
    (h14 : ep ≤ a + 2 * R)
    (h15 : th ≤ 2 * m)
    (h16 : o = 2 * e2 + zz)
    (h17 : th = o + 2 * g)
    (h18 : 0 ≤ yd)
    (h19 : yy = 0) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 1 ≤ a := by clear * - h3; omega
  have u5 : 0 ≤ -g1 + chg + H := by clear * - h4; omega
  have u7 : 0 ≤ g - g1 - yd + zd := by clear * - h5; omega
  have u8 : 0 ≤ -g - zd + wp := by clear * - h6; omega
  have u9 : 0 ≤ k - 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -m + 2*ep := by clear * - h8; omega
  have u12 : 0 ≤ -a - h + 2*o + yy := by clear * - h9; omega
  have u14 : 0 ≤ g1 - 2*H := by clear * - h10; omega
  have u15 : 0 ≤ -zd := by clear * - h11; omega
  have u17 : -1 ≤ -zz := by clear * - h12; omega
  have u19 : 0 ≤ h := by clear * - h13; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h14; omega
  have u21 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u25 : 0 ≤ -o - 2*g + th := by clear * - h17; omega
  have u26 : 0 ≤ yd := by clear * - h18; omega
  have u27 : 0 ≤ -yy := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 336))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 600)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 388))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 336)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 97))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 324)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 52)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 97))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 388)) (mul_le_mul_of_nonneg_left u27 (by decide : (0 : ℤ) ≤ 97)))))]


theorem loss_exception_leaf13 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 1 ≤ a)
    (h3 : 0 ≤ chg)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : a + h = 2 * o + yy)
    (h7 : g1 = 0)
    (h8 : zz = 0)
    (h9 : 0 ≤ h)
    (h10 : loss = -(o + 2 * fw))
    (h11 : ep ≤ th - m)
    (h12 : ep ≤ a + 2 * R)
    (h13 : fw = wp + (R - g1))
    (h14 : loss ≤ 2 * m - th)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ wp)
    (h17 : yy = 1) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 1 ≤ a := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u5 : 0 ≤ k - 2*ep := by clear * - h4; omega
  have u7 : 0 ≤ -m + 2*ep := by clear * - h5; omega
  have u8 : 0 ≤ -a - h + 2*o + yy := by clear * - h6; omega
  have u10 : 0 ≤ -g1 := by clear * - h7; omega
  have u12 : 0 ≤ -zz := by clear * - h8; omega
  have u14 : 0 ≤ h := by clear * - h9; omega
  have u16 : 0 ≤ o + loss + 2*fw := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u18 : 0 ≤ a + 2*R - ep := by clear * - h12; omega
  have u19 : 0 ≤ -g1 + wp + R - fw := by clear * - h13; omega
  have u21 : 0 ≤ 2*m - th - loss := by clear * - h14; omega
  have u22 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u24 : 0 ≤ wp := by clear * - h16; omega
  have u25 : -1 ≤ -yy := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 29))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 84)))))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 116)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 29))))]


theorem loss_exception_leaf14 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : g1 = H)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : 0 ≤ m)
    (h12 : 0 ≤ o)
    (h13 : ep ≤ a + 2 * R)
    (h14 : o = 2 * e2 + zz)
    (h15 : 0 ≤ yd)
    (h16 : yy = 1) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u13 : 0 ≤ g1 - H := by clear * - h8; omega
  have u14 : -1 ≤ -zz := by clear * - h9; omega
  have u16 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ m := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ yd := by clear * - h15; omega
  have u23 : -1 ≤ -yy := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 84)))))) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 14)))]


theorem loss_exception_leaf15 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : g1 = H)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : 0 ≤ m)
    (h13 : 0 ≤ o)
    (h14 : ep ≤ a + 2 * R)
    (h15 : o = 2 * e2 + zz)
    (h16 : 0 ≤ yd)
    (h17 : yy = 1) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u14 : 0 ≤ g1 - H := by clear * - h9; omega
  have u15 : -1 ≤ -zz := by clear * - h10; omega
  have u17 : 0 ≤ h := by clear * - h11; omega
  have u18 : 0 ≤ m := by clear * - h12; omega
  have u19 : 0 ≤ o := by clear * - h13; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h14; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h15; omega
  have u23 : 0 ≤ yd := by clear * - h16; omega
  have u24 : -1 ≤ -yy := by clear * - h17; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 13))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 42)))))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14))))]


theorem loss_exception_leaf16 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 0)
    (h6 : zz = 1)
    (h7 : loss = -(o + 2 * fw))
    (h8 : 0 ≤ m)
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
  have u15 : 0 ≤ -g1 + wp + R - fw := by clear * - h10; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  have u12 : 0 ≤ o + loss + 2*fw := by clear * - h7; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u17 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u7 : 0 ≤ m - 2*ep := by clear * - h5; omega
  have u9 : -1 ≤ -zz := by clear * - h6; omega
  have u14 : 0 ≤ -m + th - ep := by clear * - h9; omega
  have u13 : 0 ≤ m := by clear * - h8; omega
  have v23r : -1 ≤ 2*(2*m + e2 + fw - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3))))]
  have v23 : 0 ≤ 2*m + e2 + fw - 2*ep := by clear * - v23r; omega
  have u21 : 0 ≤ -o - 2*g + th := by clear * - h13; omega
  have v24r : -1 ≤ 2*(-o - g + m + e2 + th - 2*ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3))))]
  have v24 : 0 ≤ -o - g + m + e2 + th - 2*ep := by clear * - v24r; omega
  have v26r : -1 ≤ 2*(-o - g + e2 + th - ep) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u7 (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) u13))]
  have v26 : 0 ≤ -o - g + e2 + th - ep := by clear * - v26r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 22)))))]


theorem loss_exception_leaf17 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 0)
    (h7 : a + h = 2 * o + yy)
    (h8 : 2 * H ≤ g1)
    (h9 : zz = 1)
    (h10 : 0 ≤ h)
    (h11 : loss = -(o + 2 * fw))
    (h12 : 0 ≤ o)
    (h13 : ep ≤ th - m)
    (h14 : ep ≤ a + 2 * R)
    (h15 : fw = wp + (R - g1))
    (h16 : loss ≤ 2 * m - th)
    (h17 : o = 2 * e2 + zz)
    (h18 : 0 ≤ yd)
    (h19 : yy = 1) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u7 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -a - h + 2*o + yy := by clear * - h7; omega
  have u12 : 0 ≤ g1 - 2*H := by clear * - h8; omega
  have u13 : -1 ≤ -zz := by clear * - h9; omega
  have u15 : 0 ≤ h := by clear * - h10; omega
  have u17 : 0 ≤ o + loss + 2*fw := by clear * - h11; omega
  have u18 : 0 ≤ o := by clear * - h12; omega
  have u19 : 0 ≤ -m + th - ep := by clear * - h13; omega
  have u20 : 0 ≤ a + 2*R - ep := by clear * - h14; omega
  have u21 : 0 ≤ -g1 + wp + R - fw := by clear * - h15; omega
  have u23 : 0 ≤ 2*m - th - loss := by clear * - h16; omega
  have u24 : 0 ≤ -o + zz + 2*e2 := by clear * - h17; omega
  have u26 : 0 ≤ yd := by clear * - h18; omega
  have u27 : -1 ≤ -yy := by clear * - h19; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 112)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 13)) u10))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42))) (add_le_add u15 (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 13))) (add_le_add u20 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u26 (by decide : (0 : ℤ) ≤ 58)) u27)))]


theorem loss_exception_leaf18 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 16 ≤ H)
    (h3 : 0 ≤ chg)
    (h4 : g + zd = g1 + yd)
    (h5 : g + zd ≤ wp)
    (h6 : 2 * ep ≤ k)
    (h7 : 2 * ep - m = 0)
    (h8 : a + h = 2 * o + yy)
    (h9 : 2 * H ≤ g1)
    (h10 : zz = 1)
    (h11 : 0 ≤ h)
    (h12 : m ≤ 2 * th)
    (h13 : 0 ≤ o)
    (h14 : ep ≤ a + 2 * R)
    (h15 : th ≤ 2 * m)
    (h16 : o = 2 * e2 + zz)
    (h17 : 0 ≤ yd)
    (h18 : yy = 1) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 16 ≤ H := by clear * - h2; omega
  have u4 : 0 ≤ chg := by clear * - h3; omega
  have u6 : 0 ≤ g - g1 - yd + zd := by clear * - h4; omega
  have u7 : 0 ≤ -g - zd + wp := by clear * - h5; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h6; omega
  have u10 : 0 ≤ -m + 2*ep := by clear * - h7; omega
  have u11 : 0 ≤ -a - h + 2*o + yy := by clear * - h8; omega
  have u13 : 0 ≤ g1 - 2*H := by clear * - h9; omega
  have u14 : -1 ≤ -zz := by clear * - h10; omega
  have u16 : 0 ≤ h := by clear * - h11; omega
  have u17 : 0 ≤ -m + 2*th := by clear * - h12; omega
  have u18 : 0 ≤ o := by clear * - h13; omega
  have u19 : 0 ≤ a + 2*R - ep := by clear * - h14; omega
  have u20 : 0 ≤ 2*m - th := by clear * - h15; omega
  have u21 : 0 ≤ -o + zz + 2*e2 := by clear * - h16; omega
  have u23 : 0 ≤ yd := by clear * - h17; omega
  have u24 : -1 ≤ -yy := by clear * - h18; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 336)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 36)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 252)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 252))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 39))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 168))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 26)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 126)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 252))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 42))))]


theorem loss_exception_leaf19 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : 0 ≤ chg)
    (h3 : wp = g + zd)
    (h4 : 2 * ep ≤ k)
    (h5 : 2 * ep - m = 1)
    (h6 : zz = 0)
    (h7 : loss = -(o + 2 * fw))
    (h8 : ep ≤ th - m)
    (h9 : fw = wp + (R - g1))
    (h10 : th ≤ 2 * m)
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
  have u13 : 0 ≤ -m + th - ep := by clear * - h8; omega
  have u14 : 0 ≤ -g1 + wp + R - fw := by clear * - h9; omega
  have u16 : 0 ≤ 2*m - th := by clear * - h10; omega
  have u17 : 0 ≤ 2*m - th - loss := by clear * - h11; omega
  have u18 : 0 ≤ -o + zz + 2*e2 := by clear * - h12; omega
  have u20 : 0 ≤ o + 2*g - th := by clear * - h13; omega
  have u22 : 0 ≤ zd := by clear * - h14; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 28)))))]


theorem loss_exception_leaf20 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 0)
    (h8 : g - R - pb ≤ P)
    (h9 : 0 ≤ o)
    (h10 : pb = 0)
    (h11 : ep ≤ th - m)
    (h12 : th ≤ 2 * m)
    (h13 : o = 2 * e2 + zz)
    (h14 : th = o + 2 * g)
    (h15 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ -g + P + R + pb := by clear * - h8; omega
  have u14 : 0 ≤ o := by clear * - h9; omega
  have u15 : 0 ≤ -pb := by clear * - h10; omega
  have u17 : 0 ≤ -m + th - ep := by clear * - h11; omega
  have u18 : 0 ≤ 2*m - th := by clear * - h12; omega
  have u19 : 0 ≤ -o + zz + 2*e2 := by clear * - h13; omega
  have u21 : 0 ≤ o + 2*g - th := by clear * - h14; omega
  have u23 : 0 ≤ yd := by clear * - h15; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 34)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 14))))))]


theorem loss_exception_leaf21 (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb chg H az : ℤ)
    (h0 : 14*(g1-R)>3*k+42*x+6*chg+0)
    (h1 : x = e2 + wp)
    (h2 : P = e2 + 2 * wp)
    (h3 : 0 ≤ chg)
    (h4 : wp = g1 + yd)
    (h5 : 2 * ep ≤ k)
    (h6 : 2 * ep - m = 1)
    (h7 : zz = 0)
    (h8 : 0 ≤ h)
    (h9 : g - R - pb ≤ P)
    (h10 : 0 ≤ o)
    (h11 : 2 * pb - (th - ep - h) = 0)
    (h12 : ep ≤ th - m)
    (h13 : th ≤ 2 * m)
    (h14 : o = 2 * e2 + zz)
    (h15 : th = o + 2 * g)
    (h16 : 0 ≤ yd) : False := by
  have u0 : 1 ≤ 14*g1 - 3*k - 14*R - 42*x - 6*chg := by clear * - h0; omega
  have u2 : 0 ≤ -wp - e2 + x := by clear * - h1; omega
  have u3 : 0 ≤ -P + 2*wp + e2 := by clear * - h2; omega
  have u5 : 0 ≤ chg := by clear * - h3; omega
  have u7 : 0 ≤ -g1 - yd + wp := by clear * - h4; omega
  have u8 : 0 ≤ k - 2*ep := by clear * - h5; omega
  have u10 : 1 ≤ -m + 2*ep := by clear * - h6; omega
  have u11 : 0 ≤ -zz := by clear * - h7; omega
  have u13 : 0 ≤ h := by clear * - h8; omega
  have u14 : 0 ≤ -g + P + R + pb := by clear * - h9; omega
  have u15 : 0 ≤ o := by clear * - h10; omega
  have u16 : 0 ≤ -h + th - ep - 2*pb := by clear * - h11; omega
  have u18 : 0 ≤ -m + th - ep := by clear * - h12; omega
  have u19 : 0 ≤ 2*m - th := by clear * - h13; omega
  have u20 : 0 ≤ -o + zz + 2*e2 := by clear * - h14; omega
  have u22 : 0 ≤ o + 2*g - th := by clear * - h15; omega
  have u24 : 0 ≤ yd := by clear * - h16; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 7)))))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)))]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
