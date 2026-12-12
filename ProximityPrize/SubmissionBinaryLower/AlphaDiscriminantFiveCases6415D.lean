import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem discriminant_five_case_6415_30 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : -i ≤ o)
    (h1 : 0 ≤ m)
    (h2 : m ≤ 2*(o+2*g))
    (h3 : o/2 ≤ P)
    (h4 : o/2+(P-o/2)/2 ≤ C)
    (h5 : i ≤ 1)
    (h6 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h7 : c = 0)
    (h8 : loss ≤ 2*i)
    (h9 : 2*a+4*R ≤ k)
    (h10 : o+2*g-loss ≤ 2*a+4*R) : False := by
  let d0 : ℤ := (o) / 2
  let d1 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ i + o := by clear * - h0; omega
  have u8 : 0 ≤ C - d0 - d1 := by clear * - h4; omega
  have u11 : 0 ≤ -c := by clear * - h7; omega
  have u13 : 0 ≤ 2*i - loss := by clear * - h8; omega
  have u14 : 0 ≤ -2*a + k - 4*R := by clear * - h9; omega
  have u10 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h6; omega
  have u7 : -1 ≤ -P + d0 + 2*d1 := by clear * - ; omega
  have u3 : 0 ≤ o - 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ P - d0 := by clear * - h3; omega
  have u9 : -1 ≤ -i := by clear * - h5; omega
  have v16r : -7 ≤ 10*(-i + 2*c + o - a - P - 2*R - d0 + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add u5 (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14))))]
  have v16 : 0 ≤ -i + 2*c + o - a - P - 2*R - d0 + d1 := by clear * - v16r; omega
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u1 : 0 ≤ m := by clear * - h1; omega
  have v17r : -1 ≤ 2*(o + g) := by linarith only [(add_le_add (add_le_add u2 u1) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))))]
  have v17 : 0 ≤ o + g := by clear * - v17r; omega
  have v18r : -1 ≤ 2*(d1) := by linarith only [(add_le_add u7 u5)]
  have v18 : 0 ≤ d1 := by clear * - v18r; omega
  have u15 : 0 ≤ -o - 2*g + 2*a + loss + 4*R := by clear * - h10; omega
  have u4 : -1 ≤ -o + 2*d0 := by clear * - ; omega
  have v27r : -1 ≤ 2*(i - o - g + a + 2*R + d0) := by linarith only [(add_le_add (add_le_add u15 u4) u13)]
  have v27 : 0 ≤ i - o - g + a + 2*R + d0 := by clear * - v27r; omega
  have u6 : 0 ≤ P - d0 - 2*d1 := by clear * - ; omega
  have u12 : 0 ≤ c := by clear * - h7; omega
  have v23r : 4 ≤ 7*(-18*i + 24*c - 4*k - 3*P - 2*C + 4*loss - d0 - d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))))]
  have v23 : 1 ≤ -18*i + 24*c - 4*k - 3*P - 2*C + 4*loss - d0 - d1 := by clear * - v23r; omega
  have v29r : 1 ≤ 2*(-9*i + 12*c - 2*k - P - C + 2*loss - d0 - d1) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 2)) u6) u5)]
  have v29 : 1 ≤ -9*i + 12*c - 2*k - P - C + 2*loss - d0 - d1 := by clear * - v29r; omega
  have v21r : -1 ≤ 2*(2*o + 3*g) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))))]
  have v21 : 0 ≤ 2*o + 3*g := by clear * - v21r; omega
  have v24r : 1 ≤ 6*(-2*i + 4*c + 2*o + 3*g + P + loss - 2*d0 - 2*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 10))) (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 4))))]
  have v24 : 1 ≤ -2*i + 4*c + 2*o + 3*g + P + loss - 2*d0 - 2*d1 := by clear * - v24r; omega
  have v30r : 1 ≤ 3*(3*c + o + 2*g + P - d0 - 2*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 2)) u4) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) u6)) u12)]
  have v30 : 1 ≤ 3*c + o + 2*g + P - d0 - 2*d1 := by clear * - v30r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 u8) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) v16) (add_le_add v17 (mul_le_mul_of_nonneg_left v18 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 5)) v29) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2))))]


theorem discriminant_five_case_6415_31 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -i ≤ h)
    (h2 : a+h = 2*o+y)
    (h3 : y ≤ 1)
    (h4 : 0 ≤ m)
    (h5 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h6 : 0 ≤ P)
    (h7 : o/2+(P-o/2)/2 ≤ C)
    (h8 : 0 ≤ i)
    (h9 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h10 : c = 0)
    (h11 : loss ≤ 2*i)
    (h12 : 2*a+4*R ≤ k)
    (h13 : k ≤ 2*a+4*R) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u2 : 0 ≤ 2*o - a - h + y := by clear * - h2; omega
  have u5 : 0 ≤ m := by clear * - h4; omega
  have u7 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u8 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h5; omega
  have u9 : 0 ≤ P := by clear * - h6; omega
  have u11 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u13 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u14 : 0 ≤ C - d1 - d2 := by clear * - h7; omega
  have u16 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h9; omega
  have u17 : 0 ≤ -c := by clear * - h10; omega
  have u19 : 0 ≤ 2*i - loss := by clear * - h11; omega
  have u20 : 0 ≤ -2*a + k - 4*R := by clear * - h12; omega
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have u4 : -1 ≤ -y := by clear * - h3; omega
  have u15 : 0 ≤ i := by clear * - h8; omega
  have v23r : -7 ≤ 8*(i - 2*o + a + h - y + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) u1)) (add_le_add (add_le_add u4 (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u0 (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)))))]
  have v23 : 0 ≤ i - 2*o + a + h - y + d1 + d2 := by clear * - v23r; omega
  have u21 : 0 ≤ 2*a - k + 4*R := by clear * - h13; omega
  have v24r : -1 ≤ 2*(i - c - o + a + h - y + R + d0) := by linarith only [(add_le_add (add_le_add (add_le_add u21 u8) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3))))]
  have v24 : 0 ≤ i - c - o + a + h - y + R + d0 := by clear * - v24r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 67)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 67)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 64))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 98)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 70)))) (add_le_add (add_le_add u20 (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 26))) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 4)))))]


theorem discriminant_five_case_6415_32 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -i ≤ h)
    (h2 : a+h = 2*o+y)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : 0 ≤ P)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : (o+y)/2 ≤ P)
    (h7 : 0 ≤ i)
    (h8 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h9 : c = 0)
    (h10 : m ≤ o+2*g)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : (o+y)%2 = 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u7 : 0 ≤ P := by clear * - h4; omega
  have u9 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u14 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u15 : 0 ≤ P - d3 := by clear * - h6; omega
  have u16 : 0 ≤ i := by clear * - h7; omega
  have u17 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u18 : 0 ≤ -c := by clear * - h9; omega
  have u20 : 0 ≤ o + 2*g - m := by clear * - h10; omega
  have u21 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u2 : 0 ≤ 2*o - a - h + y := by clear * - h2; omega
  have u13 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have u8 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have u0 : 0 ≤ a := by clear * - h0; omega
  have v22r : -1 ≤ 2*(i + a + h + d2 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add u3 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u13 u8)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) u16)))]
  have v22 : 0 ≤ i + a + h + d2 - d3 := by clear * - v22r; omega
  have v26r : 1 ≤ 20*(-16*i + 22*c - g + a + h + y + m - 4*k - 3*P - 2*C + 4*loss - d0 + d1 - 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left v22 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)))) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12))))]
  have v26 : 1 ≤ -16*i + 22*c - g + a + h + y + m - 4*k - 3*P - 2*C + 4*loss - d0 + d1 - 2*d3 := by clear * - v26r; omega
  have v23r : -1 ≤ 2*(i + a + h - d1 + d2 - 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add u1 (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u0 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))))]
  have v23 : 0 ≤ i + a + h - d1 + d2 - 2*d3 := by clear * - v23r; omega
  have v25r : -1 ≤ 2*(i + o + y + d1 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add u2 u13) (add_le_add u9 u1)) (add_le_add u0 u16))]
  have v25 : 0 ≤ i + o + y + d1 - d3 := by clear * - v25r; omega
  have v27r : 1 ≤ 5*(i + c + o - g + y + m - d0 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v26 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) u18)))]
  have v27 : 1 ≤ i + c + o - g + y + m - d0 - d3 := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 23)))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 6)))))]


theorem discriminant_five_case_6415_33 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -i ≤ h)
    (h2 : a+h = 2*o+y)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2 ≤ P)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : (o+y)/2 ≤ P)
    (h7 : 0 ≤ i)
    (h8 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h9 : c = 0)
    (h10 : m ≤ o+2*g)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : o+2*g-loss ≤ 2*a+4*R)
    (h13 : 2*a+4*R ≤ o+2*g-loss) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u2 : 0 ≤ 2*o - a - h + y := by clear * - h2; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u15 : 0 ≤ P - d3 := by clear * - h6; omega
  have u17 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u18 : 0 ≤ -c := by clear * - h9; omega
  have u20 : 0 ≤ o + 2*g - m := by clear * - h10; omega
  have u21 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u23 : 0 ≤ o + 2*g - 2*a - loss - 4*R := by clear * - h13; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ P - d1 := by clear * - h4; omega
  have v25r : -1 ≤ 2*(d2) := by linarith only [(add_le_add u11 u9)]
  have v25 : 0 ≤ d2 := by clear * - v25r; omega
  have u8 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have v26r : -1 ≤ 2*(g - m + d0 + d1) := by linarith only [(add_le_add (add_le_add u5 u8) u20)]
  have v26 : 0 ≤ g - m + d0 + d1 := by clear * - v26r; omega
  have u10 : 0 ≤ P - d1 - 2*d2 := by clear * - ; omega
  have u16 : 0 ≤ i := by clear * - h7; omega
  have v28r : 1 ≤ 7*(c + P - 2*d1 - 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10))))) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4)))]
  have v28 : 1 ≤ c + P - 2*d1 - 2*d2 := by clear * - v28r; omega
  have v30r : 5 ≤ 11*(c - d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add u17 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)))))]
  have v30 : 1 ≤ c - d1 - d2 := by clear * - v30r; omega
  have u22 : 0 ≤ -o - 2*g + 2*a + loss + 4*R := by clear * - h12; omega
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have u14 : -1 ≤ -o - y + 2*d3 := by clear * - ; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have v32r : -1 ≤ 2*(i - 2*o - g + a + h - y + R + d0 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add u22 u21) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2))))]
  have v32 : 0 ≤ i - 2*o - g + a + h - y + R + d0 + d3 := by clear * - v32r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u5 (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u17 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4))) (add_le_add u23 (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 4)) v30) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 4)))))]


theorem discriminant_five_case_6415_34 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -i ≤ h)
    (h2 : a+h = 2*o+y)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2 ≤ P)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : (o+y)/2 ≤ P)
    (h7 : 0 ≤ i)
    (h8 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h9 : c = 0)
    (h10 : m ≤ o+2*g)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : (o+y)%2 = 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have u2 : 0 ≤ 2*o - a - h + y := by clear * - h2; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u14 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u15 : 0 ≤ P - d3 := by clear * - h6; omega
  have u17 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u18 : 0 ≤ -c := by clear * - h9; omega
  have u20 : 0 ≤ o + 2*g - m := by clear * - h10; omega
  have u21 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have u13 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have u8 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u16 : 0 ≤ i := by clear * - h7; omega
  have u9 : 0 ≤ P - d1 := by clear * - h4; omega
  have v22r : -3 ≤ 4*(i - o + a + h + P + d1 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add u3 u13) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u16 (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))))]
  have v22 : 0 ≤ i - o + a + h + P + d1 - d3 := by clear * - v22r; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have v23r : -1 ≤ 2*(d2) := by linarith only [(add_le_add u11 u9)]
  have v23 : 0 ≤ d2 := by clear * - v23r; omega
  have v24r : -1 ≤ 2*(g - m + d0 + d1) := by linarith only [(add_le_add (add_le_add u5 u8) u20)]
  have v24 : 0 ≤ g - m + d0 + d1 := by clear * - v24r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 u1) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add u17 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add v22 (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 2)))))]


theorem discriminant_five_case_6415_35 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -i ≤ h)
    (h2 : a+h = 2*o+y)
    (h3 : 0 ≤ y)
    (h4 : 0 ≤ m)
    (h5 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h6 : o/2 ≤ Q)
    (h7 : o/2+(Q-o/2)/2 ≤ C)
    (h8 : (o+y)/2 ≤ P)
    (h9 : 0 ≤ i)
    (h10 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h11 : c = 0)
    (h12 : loss ≤ 2*m-(o+2*g)+2*i)
    (h13 : k ≤ 2*a+4*R)
    (h14 : 2*a+4*R ≤ o+2*g-loss) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u2 : 0 ≤ 2*o - a - h + y := by clear * - h2; omega
  have u5 : 0 ≤ m := by clear * - h4; omega
  have u7 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u8 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h5; omega
  have u10 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u14 : 0 ≤ C - d1 - d2 := by clear * - h7; omega
  have u17 : 0 ≤ P - d3 := by clear * - h8; omega
  have u19 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h10; omega
  have u21 : 0 ≤ c := by clear * - h11; omega
  have u23 : 0 ≤ 2*a - k + 4*R := by clear * - h13; omega
  have u13 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u11 : 0 ≤ Q - d1 := by clear * - h6; omega
  have v27r : -1 ≤ 2*(d2) := by linarith only [(add_le_add u13 u11)]
  have v27 : 0 ≤ d2 := by clear * - v27r; omega
  have u24 : 0 ≤ o + 2*g - 2*a - loss - 4*R := by clear * - h14; omega
  have u22 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h12; omega
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have u16 : -1 ≤ -o - y + 2*d3 := by clear * - ; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have v84r : -1 ≤ 2*(2*i - 2*o - g + h - y + 2*m - loss - R + d3) := by linarith only [(add_le_add (add_le_add (add_le_add u24 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2))))]
  have v84 : 0 ≤ 2*i - 2*o - g + h - y + 2*m - loss - R + d3 := by clear * - v84r; omega
  have v87r : -1 ≤ 2*(i - o + g - a + h - y + m - loss - 3*R + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) u22) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2))))]
  have v87 : 0 ≤ i - o + g - a + h - y + m - loss - 3*R + d3 := by clear * - v87r; omega
  have u18 : 0 ≤ i := by clear * - h9; omega
  have v25r : -1 ≤ 2*(2*i - o - g + 2*m - loss - R + d1) := by linarith only [(add_le_add (add_le_add (add_le_add u24 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))))]
  have v25 : 0 ≤ 2*i - o - g + 2*m - loss - R + d1 := by clear * - v25r; omega
  have v28r : -1 ≤ 2*(i + g - a + m - loss - 3*R + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) u22) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))))]
  have v28 : 0 ≤ i + g - a + m - loss - 3*R + d1 := by clear * - v28r; omega
  have u4 : 0 ≤ y := by clear * - h3; omega
  have u9 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have v33r : -1 ≤ 2*(-d1 + d3) := by linarith only [(add_le_add (add_le_add u16 u4) u9)]
  have v33 : 0 ≤ -d1 + d3 := by clear * - v33r; omega
  have v29r : -1 ≤ 2*(i + o + y + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) u4)) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) u18))]
  have v29 : 0 ≤ i + o + y + d1 := by clear * - v29r; omega
  have v47r : -5 ≤ 6*(3*i - 2*o + h - y + 2*m - loss - 2*R + d1 + 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))))) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 2)))]
  have v47 : 0 ≤ 3*i - 2*o + h - y + 2*m - loss - 2*R + d1 + 2*d3 := by clear * - v47r; omega
  have v58r : 1 ≤ 2*(-9*i + 13*c + a + m - 3*k - 2*P - C + 2*loss + 2*R + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u8 (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) u5) (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) u7))]
  have v58 : 1 ≤ -9*i + 13*c + a + m - 3*k - 2*P - C + 2*loss + 2*R + d3 := by clear * - v58r; omega
  have v52r : -2 ≤ 3*(i + 2*d3) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u18 (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 2))))]
  have v52 : 0 ≤ i + 2*d3 := by clear * - v52r; omega
  have u20 : 0 ≤ -c := by clear * - h11; omega
  have v60r : 3 ≤ 4*(-4*i + 9*c - o - g + 3*a + h + 2*m - 3*k - P + loss + 5*R + d0 - d1 + 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v58 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) u8)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v52 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5))))))]
  have v60 : 1 ≤ -4*i + 9*c - o - g + 3*a + h + 2*m - 3*k - P + loss + 5*R + d0 - d1 + 2*d3 := by clear * - v60r; omega
  have v59r : 1 ≤ 4*(i - c - 2*o - g + 2*a + h + m + R - d0 - d1 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v58 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v52 (by decide : (0 : ℤ) ≤ 2)) u23) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) u5)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))))))]
  have v59 : 1 ≤ i - c - 2*o - g + 2*a + h + m + R - d0 - d1 + d3 := by clear * - v59r; omega
  have v70r : 1 ≤ 2*(-i + 4*c - 2*o - g + 3*a + h + 2*m - 2*k + 4*R + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v60 (by decide : (0 : ℤ) ≤ 2)) u24) (add_le_add (mul_le_mul_of_nonneg_left v59 (by decide : (0 : ℤ) ≤ 2)) u22)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))))]
  have v70 : 1 ≤ -i + 4*c - 2*o - g + 3*a + h + 2*m - 2*k + 4*R + d3 := by clear * - v70r; omega
  have v63r : -1 ≤ 2*(2*i - c - o + 2*m - loss - R + 2*d1) := by linarith only [(add_le_add (add_le_add (add_le_add u23 (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u8 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3))) u7))]
  have v63 : 0 ≤ 2*i - c - o + 2*m - loss - R + 2*d1 := by clear * - v63r; omega
  have v91r : -1 ≤ 2*(i + 2*c - 3*o + a + h - y + 3*m - k - loss + 2*d1 + 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add v70 u16) (add_le_add u10 v87)) (add_le_add (add_le_add v63 u21) u5))]
  have v91 : 0 ≤ i + 2*c - 3*o + a + h - y + 3*m - k - loss + 2*d1 + 2*d3 := by clear * - v91r; omega
  have v109r : -1 ≤ 2*(2*i + c - o + 3*m - k - 2*loss - R + 2*d1 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v91 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2))))]
  have v109 : 0 ≤ 2*i + c - o + 3*m - k - 2*loss - R + 2*d1 + d3 := by clear * - v109r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 12))) (add_le_add u5 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v84 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v87 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left v109 (by decide : (0 : ℤ) ≤ 4)))))]


theorem discriminant_five_case_6415_36 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : y ≤ 1)
    (h1 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h2 : 0 ≤ P)
    (h3 : o/2+(P-o/2)/2 ≤ C)
    (h4 : 0 ≤ i)
    (h5 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h6 : c = 0)
    (h7 : m ≤ o+2*g)
    (h8 : loss ≤ 2*m-(o+2*g)+2*i)
    (h9 : 2*P = o+y-1) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u2 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u3 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h1; omega
  have u4 : 0 ≤ P := by clear * - h2; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u10 : 0 ≤ i := by clear * - h4; omega
  have u12 : 0 ≤ -c := by clear * - h6; omega
  have u14 : 0 ≤ o + 2*g - m := by clear * - h7; omega
  have u15 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h8; omega
  have u16 : 1 ≤ o + y - 2*P := by clear * - h9; omega
  have u8 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u17 : -1 ≤ -o - y + 2*P := by clear * - h9; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u0 : -1 ≤ -y := by clear * - h0; omega
  have v20r : -7 ≤ 4*(-o - y + P + d1 + d2) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u6 u0))]
  have v20 : -1 ≤ -o - y + P + d1 + d2 := by clear * - v20r; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h5; omega
  have v22r : -1 ≤ 2*(-17*i + 21*c - o - y - 4*k - P - 2*C + 4*loss) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 9)) u6)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) u0) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6))))) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)))]
  have v22 : 0 ≤ -17*i + 21*c - o - y - 4*k - P - 2*C + 4*loss := by clear * - v22r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u10 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 2))) v22))]


theorem discriminant_five_case_6415_37 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h1 : c = 1)
    (h2 : m+4 ≤ 2*(o+2*g))
    (h3 : o+2*g<m)
    (h4 : o+2*g-m-i-a = 2*R)
    (h5 : o+2*g-loss ≤ 2*a+4*R)
    (h6 : k ≤ o+2*g-loss) : False := by
  let d0 : ℤ := (m + 1) / 2
  have u1 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u2 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h0; omega
  have u4 : 1 ≤ c := by clear * - h1; omega
  have u5 : 4 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u6 : 1 ≤ -o - 2*g + m := by clear * - h3; omega
  have u8 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h4; omega
  have u9 : 0 ≤ -o - 2*g + 2*a + loss + 4*R := by clear * - h5; omega
  have u10 : 0 ≤ o + 2*g - k - loss := by clear * - h6; omega
  linarith only [(add_le_add (add_le_add (add_le_add u1 u2) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) u5)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u9 u10)))]


theorem discriminant_five_case_6415_38 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ g)
    (h1 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h2 : o/2+(Q-o/2)/2 ≤ C)
    (h3 : 0 ≤ i)
    (h4 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h5 : c = 1)
    (h6 : a = 1)
    (h7 : m+4 ≤ 2*(o+2*g))
    (h8 : o+2*g-m-i-a = 2*R)
    (h9 : 2*a+4*R ≤ o+2*g-loss)
    (h10 : g-i-R ≤ P)
    (h11 : o+g-a-R ≤ Q) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ g := by clear * - h0; omega
  have u2 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u3 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h1; omega
  have u5 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u7 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u8 : 0 ≤ C - d1 - d2 := by clear * - h2; omega
  have u9 : 0 ≤ i := by clear * - h3; omega
  have u10 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h4; omega
  have u11 : -1 ≤ -c := by clear * - h5; omega
  have u14 : 1 ≤ a := by clear * - h6; omega
  have u15 : 4 ≤ 2*o + 4*g - m := by clear * - h7; omega
  have u16 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h8; omega
  have u18 : 0 ≤ o + 2*g - 2*a - loss - 4*R := by clear * - h9; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h10; omega
  have u20 : 0 ≤ -o - g + a + Q + R := by clear * - h11; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 16))) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)))))]


theorem discriminant_five_case_6415_39 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ g)
    (h1 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h2 : o/2+(Q-o/2)/2 ≤ C)
    (h3 : 0 ≤ i)
    (h4 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h5 : c = 1)
    (h6 : a = 1)
    (h7 : m+4 ≤ 2*(o+2*g))
    (h8 : o+2*g-m-i-a = 2*R)
    (h9 : 2*a+4*R ≤ o+2*g-loss)
    (h10 : g-i-R ≤ P)
    (h11 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ g := by clear * - h0; omega
  have u2 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u3 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h1; omega
  have u5 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u7 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u8 : 0 ≤ C - d1 - d2 := by clear * - h2; omega
  have u9 : 0 ≤ i := by clear * - h3; omega
  have u10 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h4; omega
  have u11 : -1 ≤ -c := by clear * - h5; omega
  have u14 : 1 ≤ a := by clear * - h6; omega
  have u15 : 4 ≤ 2*o + 4*g - m := by clear * - h7; omega
  have u16 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h8; omega
  have u18 : 0 ≤ o + 2*g - 2*a - loss - 4*R := by clear * - h9; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h10; omega
  have u20 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h11; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 43))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 58)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 32))) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)))))]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
