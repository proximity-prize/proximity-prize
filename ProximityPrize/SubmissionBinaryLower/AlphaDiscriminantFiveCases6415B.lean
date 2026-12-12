import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem discriminant_five_case_6415_10 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -i ≤ h)
    (h2 : a+h = 2*o+y)
    (h3 : 0 ≤ y)
    (h4 : m ≤ 2*(o+2*g))
    (h5 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h6 : o/2+(Q-o/2)/2 ≤ C)
    (h7 : 0 ≤ i)
    (h8 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h9 : c = 0)
    (h10 : o+2*g<m)
    (h11 : o+2*g-m-i-a = 2*R)
    (h12 : (o+y)%2 = 0)
    (h13 : loss ≤ 2*m-(o+2*g)+2*i)
    (h14 : 2*(g-i-R-P) ≤ o+2*g-(m+1)/2-h-i+1)
    (h15 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u2 : 0 ≤ 2*o - a - h + y := by clear * - h2; omega
  have u7 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u8 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h5; omega
  have u12 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u13 : 0 ≤ C - d1 - d2 := by clear * - h6; omega
  have u15 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u16 : 0 ≤ -c := by clear * - h9; omega
  have u18 : 1 ≤ -o - 2*g + m := by clear * - h10; omega
  have u20 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h11; omega
  have u21 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have u23 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h13; omega
  have u25 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h15; omega
  have u19 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h11; omega
  have u14 : 0 ≤ i := by clear * - h7; omega
  have v28r : 1 ≤ 2*(i - o - 2*g + a + m + R) := by linarith only [(add_le_add (add_le_add u19 u0) (add_le_add u14 u18))]
  have v28 : 1 ≤ i - o - 2*g + a + m + R := by clear * - v28r; omega
  have u5 : 0 ≤ 2*o + 4*g - m := by clear * - h4; omega
  have u24 : -1 ≤ i + o - h + 2*P + 2*R - d0 := by clear * - h14; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have v44r : -1 ≤ 2*(i + o + g - m + P + R + d0) := by linarith only [(add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))))]
  have v44 : 0 ≤ i + o + g - m + P + R + d0 := by clear * - v44r; omega
  have u22 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have v74r : -1 ≤ 2*(i - o + a - y + P + 2*R + d3) := by linarith only [(add_le_add (add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) u7))]
  have v74 : 0 ≤ i - o + a - y + P + 2*R + d3 := by clear * - v74r; omega
  have u9 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have v32r : -5 ≤ 4*(2*o + 5*g - 2*m + Q + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 6))))]
  have v32 : -1 ≤ 2*o + 5*g - 2*m + Q + d2 := by clear * - v32r; omega
  have u11 : 0 ≤ Q - d1 - 2*d2 := by clear * - ; omega
  have v31r : -3 ≤ 4*(o + g - m + d0 - d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))]
  have v31 : 0 ≤ o + g - m + d0 - d1 + d2 := by clear * - v31r; omega
  have u10 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u4 : 0 ≤ y := by clear * - h3; omega
  have v30r : -1 ≤ 2*(i + y + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) u2) (add_le_add u1 (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add u0 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))]
  have v30 : 0 ≤ i + y + d1 := by clear * - v30r; omega
  have v27r : -1 ≤ 2*(i + o + y + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) u4)) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) u14))]
  have v27 : 0 ≤ i + o + y + d1 := by clear * - v27r; omega
  have v33r : -15 ≤ 19*(2*i + 2*o + 3*g + 2*a + 2*y - m + 2*Q + 3*R) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u15 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 154))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 135)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 147)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 119))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 73)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 85)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 122))) (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 149)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))))) v28)]
  have v33 : 0 ≤ 2*i + 2*o + 3*g + 2*a + 2*y - m + 2*Q + 3*R := by clear * - v33r; omega
  have v36r : 53 ≤ 44*(-16*i + 22*c + 2*o + a - h + 2*y + m - 4*k - 3*P + Q - 2*C + 4*loss + 2*R - 2*d0 - d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 307)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 171))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 273)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 152)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 303))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 303)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 156))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 161))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 305)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 32)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 81)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 301)))))) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 307)))]
  have v36 : 2 ≤ -16*i + 22*c + 2*o + a - h + 2*y + m - 4*k - 3*P + Q - 2*C + 4*loss + 2*R - 2*d0 - d1 := by clear * - v36r; omega
  have u17 : 0 ≤ c := by clear * - h9; omega
  have v38r : 331 ≤ 269*(-10*i + 18*c + 6*o + 6*g + 2*a - h + 4*y - 3*k - 2*P + 2*Q - C + 3*loss + 3*R - 4*d0 - d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 268)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 171))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 250)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 133)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 265)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 72))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 265)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 132))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 123)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 267))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 254)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 50)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 255)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 62)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6))))))]
  have v38 : 2 ≤ -10*i + 18*c + 6*o + 6*g + 2*a - h + 4*y - 3*k - 2*P + 2*Q - C + 3*loss + 3*R - 4*d0 - d1 := by clear * - v38r; omega
  have v39r : -23 ≤ 32*(2*i + c + 2*o + 4*g + a + y - 2*m + P + 2*Q + 2*R + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v38 (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add u13 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 5))) (add_le_add v31 (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add v30 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 2)))))) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 26)))]
  have v39 : 0 ≤ 2*i + c + 2*o + 4*g + a + y - 2*m + P + 2*Q + 2*R + d3 := by clear * - v39r; omega
  have v26r : 1 ≤ 2*(i + o - g + y + d0) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) u4)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) u14) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))))]
  have v26 : 1 ≤ i + o - g + y + d0 := by clear * - v26r; omega
  have v47r : 1 ≤ 2*(i - g + y + d0 + d1) := by linarith only [(add_le_add (add_le_add (add_le_add u10 (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u7 u18)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)))]
  have v47 : 1 ≤ i - g + y + d0 + d1 := by clear * - v47r; omega
  have v45r : 1 ≤ 2*(-g + y + d0 - d3) := by linarith only [(add_le_add (add_le_add u21 u4) (add_le_add u7 u18))]
  have v45 : 1 ≤ -g + y + d0 - d3 := by clear * - v45r; omega
  have v51r : 11 ≤ 34*(3*i + c + 3*o + 3*g + 2*a + 3*y - 2*m + P + Q + 2*R + d0 + d1 + 2*d2 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 59))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 54)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 21)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 66)) (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 15)))))) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 17)))]
  have v51 : 1 ≤ 3*i + c + 3*o + 3*g + 2*a + 3*y - 2*m + P + Q + 2*R + d0 + d1 + 2*d2 - d3 := by clear * - v51r; omega
  have v52r : 5 ≤ 4*(-i + 7*c + 4*o + 5*g + 3*a + 4*y - m - k + 2*Q + loss + 3*R - 2*d0 + d2 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)) v44) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7))) v28)))]
  have v52 : 2 ≤ -i + 7*c + 4*o + 5*g + 3*a + 4*y - m - k + 2*Q + loss + 3*R - 2*d0 + d2 - d3 := by clear * - v52r; omega
  have v49r : -1 ≤ 2*(i + 2*o + 3*g - m + P + R) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) u7))]
  have v49 : 0 ≤ i + 2*o + 3*g - m + P + R := by clear * - v49r; omega
  have v58r : 1 ≤ 2*(4*i + 2*c + 5*o + 7*g + 3*a + 4*y - 2*m + P + 3*Q + 4*R - 2*d0 + d1 + 2*d2 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add v32 v51) (add_le_add u25 v52)) (add_le_add (add_le_add u23 v49) (add_le_add u8 v27)))]
  have v58 : 1 ≤ 4*i + 2*c + 5*o + 7*g + 3*a + 4*y - 2*m + P + 3*Q + 4*R - 2*d0 + d1 + 2*d2 - d3 := by clear * - v58r; omega
  have v53r : 1 ≤ 2*(2*i + o + g + a + y - m + P + R + d0 + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v39 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) v45) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)) u16))) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 3)))]
  have v53 : 1 ≤ 2*i + o + g + a + y - m + P + R + d0 + d1 + d2 := by clear * - v53r; omega
  have v66r : 47 ≤ 74*(7*i + 2*c + 3*o + 5*g + 4*a + 4*y - 3*m + 2*P + 4*Q + 7*R + d0 + 3*d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u15 (mul_le_mul_of_nonneg_left v58 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 39))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 60))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 69)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v53 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 53))) (add_le_add (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 72)))))) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 21)))]
  have v66 : 1 ≤ 7*i + 2*c + 3*o + 5*g + 4*a + 4*y - 3*m + 2*P + 4*Q + 7*R + d0 + 3*d1 + 2*d2 := by clear * - v66r; omega
  have v67r : 101 ≤ 74*(-15*i + 24*c - o - 2*g + 2*a + 2*y + m - 4*k - 3*P - 2*C + 4*loss + 3*R + 2*d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 73)) (mul_le_mul_of_nonneg_left v58 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 70)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 35))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v53 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 68)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))))) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 53)))]
  have v67 : 2 ≤ -15*i + 24*c - o - 2*g + 2*a + 2*y + m - 4*k - 3*P - 2*C + 4*loss + 3*R + 2*d1 + 2*d2 := by clear * - v67r; omega
  have v46r : 1 ≤ 2*(-o + h - R) := by linarith only [(add_le_add (add_le_add (add_le_add u3 u20) (add_le_add u1 u4)) u18)]
  have v46 : 1 ≤ -o + h - R := by clear * - v46r; omega
  have v61r : 49 ≤ 15*(-12*i + 23*c + 3*o + 3*g + 5*a + h + 4*y - m - 4*k - 2*P + 3*Q - 2*C + 4*loss + 5*R - d0 + 2*d2 - 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left v58 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left v53 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left v46 (by decide : (0 : ℤ) ≤ 11)))))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 29)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 22))))]
  have v61 : 4 ≤ -12*i + 23*c + 3*o + 3*g + 5*a + h + 4*y - m - 4*k - 2*P + 3*Q - 2*C + 4*loss + 5*R - d0 + 2*d2 - 2*d3 := by clear * - v61r; omega
  have v63r : 3 ≤ 2*(7*c + 2*o + 2*g + 4*a + h + 3*y - m - k + 2*Q + loss + 4*R + d2 - 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add v58 (mul_le_mul_of_nonneg_left v61 (by decide : (0 : ℤ) ≤ 2))) (add_le_add v51 (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3)) u25) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u14 (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 4)))))) u17)]
  have v63 : 2 ≤ 7*c + 2*o + 2*g + 4*a + h + 3*y - m - k + 2*Q + loss + 4*R + d2 - 2*d3 := by clear * - v63r; omega
  have v69r : 219 ≤ 62*(-14*i + 29*c + g + 6*a + h + 3*y - 5*k - 2*P + 2*Q - 3*C + 5*loss + 8*R + 3*d1 + 2*d2 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left v66 (by decide : (0 : ℤ) ≤ 52))) (add_le_add (mul_le_mul_of_nonneg_left v67 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left v63 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 106))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 106))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left v49 (by decide : (0 : ℤ) ≤ 90)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v53 (by decide : (0 : ℤ) ≤ 118)))))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 94))))]
  have v69 : 4 ≤ -14*i + 29*c + g + 6*a + h + 3*y - 5*k - 2*P + 2*Q - 3*C + 5*loss + 8*R + 3*d1 + 2*d2 - d3 := by clear * - v69r; omega
  have v78r : 134 ≤ 41*(-14*i + 29*c + 4*o + 3*g + 5*a + 5*y - m - 5*k - 2*P + Q - 2*C + 5*loss + 8*R + d0 + 3*d1 + 3*d2 - 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v69 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left v63 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 81)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 65)) (mul_le_mul_of_nonneg_left v74 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 13)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 53))) (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left v67 (by decide : (0 : ℤ) ≤ 42)))))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 80))))]
  have v78 : 4 ≤ -14*i + 29*c + 4*o + 3*g + 5*a + 5*y - m - 5*k - 2*P + Q - 2*C + 5*loss + 8*R + d0 + 3*d1 + 3*d2 - 2*d3 := by clear * - v78r; omega
  have v80r : 160 ≤ 49*(-5*i + 17*c + o - g + 6*a + h + 4*y - 3*k - P + Q - C + 3*loss + 8*R + 2*d0 + 2*d1 + 2*d2 - 3*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v78 (by decide : (0 : ℤ) ≤ 98))) (add_le_add (mul_le_mul_of_nonneg_left v67 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left v63 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v74 (by decide : (0 : ℤ) ≤ 38)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 22))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 155)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 105))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 155)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 82))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 104)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 159)))))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 176))))]
  have v80 : 4 ≤ -5*i + 17*c + o - g + 6*a + h + 4*y - 3*k - P + Q - C + 3*loss + 8*R + 2*d0 + 2*d1 + 2*d2 - 3*d3 := by clear * - v80r; omega
  have v82r : 47 ≤ 22*(-i + 13*c - 4*o - 5*g + 8*a + 2*h + 2*y + 3*m - 2*k - P + Q - C + 2*loss + 9*R - d0 + 3*d1 + 3*d2 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v80 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left v67 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 26)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 43))) (add_le_add (mul_le_mul_of_nonneg_left v74 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 19)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 40)))))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))))]
  have v82 : 3 ≤ -i + 13*c - 4*o - 5*g + 8*a + 2*h + 2*y + 3*m - 2*k - P + Q - C + 2*loss + 9*R - d0 + 3*d1 + 3*d2 - d3 := by clear * - v82r; omega
  have v77r : -1 ≤ 2*(i + 2*g + a - y - m + P + 2*R + d0 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))))]
  have v77 : 0 ≤ i + 2*g + a - y - m + P + 2*R + d0 + d3 := by clear * - v77r; omega
  have v90r : 3 ≤ 8*(-9*i + 16*c - 2*o + g + 4*a + h - y - 3*k - P + Q - C + 3*loss + 6*R + d1 + 2*d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)) u5) (add_le_add (mul_le_mul_of_nonneg_left v82 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8))) (add_le_add u3 (mul_le_mul_of_nonneg_left v77 (by decide : (0 : ℤ) ≤ 10))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v49 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 12)))))]
  have v90 : 1 ≤ -9*i + 16*c - 2*o + g + 4*a + h - y - 3*k - P + Q - C + 3*loss + 6*R + d1 + 2*d3 := by clear * - v90r; omega
  have v93r : -1 ≤ 2*(i - o - g + a + R + d0 + d1) := by linarith only [(add_le_add (add_le_add (add_le_add u10 u19) (add_le_add u7 u14)) u0)]
  have v93 : 0 ≤ i - o - g + a + R + d0 + d1 := by clear * - v93r; omega
  have v85r : 27 ≤ 11*(-18*i + 35*c - 4*o - 2*g + 8*a + 3*h + y + m - 6*k - 4*P + Q - 3*C + 6*loss + 9*R + d0 + 3*d1 + 3*d2 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left v82 (by decide : (0 : ℤ) ≤ 36))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v77 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 38)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 43))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 12)))))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24))))]
  have v85 : 3 ≤ -18*i + 35*c - 4*o - 2*g + 8*a + 3*h + y + m - 6*k - 4*P + Q - 3*C + 6*loss + 9*R + d0 + 3*d1 + 3*d2 - d3 := by clear * - v85r; omega
  have v86r : 51 ≤ 16*(-25*i + 45*c - 5*o - 3*g + 10*a + 3*h + y + 2*m - 8*k - 5*P + Q - 4*C + 8*loss + 12*R + 4*d1 + 4*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v85 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))) (add_le_add u5 (mul_le_mul_of_nonneg_left v82 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add u3 (mul_le_mul_of_nonneg_left v77 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v49 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28))))))]
  have v86 : 4 ≤ -25*i + 45*c - 5*o - 3*g + 10*a + 3*h + y + 2*m - 8*k - 5*P + Q - 4*C + 8*loss + 12*R + 4*d1 + 4*d2 := by clear * - v86r; omega
  have v94r : 7 ≤ 3*(-28*i + 51*c - 7*o - 5*g + 12*a + 3*h + y + 3*m - 9*k - 6*P + 2*Q - 4*C + 9*loss + 15*R - d0 + 5*d1 + 5*d2 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v86 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 160)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 67)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 37))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 72)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 48))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 156)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left v74 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 142)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 71))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 52)))))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 100)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 60))))]
  have v94 : 3 ≤ -28*i + 51*c - 7*o - 5*g + 12*a + 3*h + y + 3*m - 9*k - 6*P + 2*Q - 4*C + 9*loss + 15*R - d0 + 5*d1 + 5*d2 + d3 := by clear * - v94r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 74)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 39))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 105))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 71))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 74)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left v74 (by decide : (0 : ℤ) ≤ 19)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v90 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left v93 (by decide : (0 : ℤ) ≤ 12))) v94))]


theorem discriminant_five_case_6415_11 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : m ≤ 2*(o+2*g))
    (h1 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h2 : 0 ≤ c)
    (h3 : o+2*g<m)
    (h4 : o+2*g-m-i-a = 2*R)
    (h5 : k ≤ 2*a+4*R) : False := by
  let d0 : ℤ := (m + 1) / 2
  have u0 : 0 ≤ 2*o + 4*g - m := by clear * - h0; omega
  have u2 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u3 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h1; omega
  have u4 : 0 ≤ c := by clear * - h2; omega
  have u5 : 1 ≤ -o - 2*g + m := by clear * - h3; omega
  have u7 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h4; omega
  have u8 : 0 ≤ 2*a - k + 4*R := by clear * - h5; omega
  linarith only [(add_le_add (add_le_add (add_le_add u0 u2) (add_le_add u3 (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) u8))]


theorem discriminant_five_case_6415_12 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : m ≤ 2*(o+2*g))
    (h1 : o+2*g<m)
    (h2 : o+2*g-m-i-a = 2*R)
    (h3 : o+2*g-loss ≤ 2*a+4*R)
    (h4 : loss ≤ 2*i) : False := by
  have u0 : 0 ≤ 2*o + 4*g - m := by clear * - h0; omega
  have u1 : 1 ≤ -o - 2*g + m := by clear * - h1; omega
  have u3 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h2; omega
  have u4 : 0 ≤ -o - 2*g + 2*a + loss + 4*R := by clear * - h3; omega
  have u5 : 0 ≤ 2*i - loss := by clear * - h4; omega
  linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) u4)) u5)]


theorem discriminant_five_case_6415_13 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ g)
    (h1 : m ≤ 2*(o+2*g))
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2+(P-o/2)/2 ≤ C)
    (h4 : 0 ≤ i)
    (h5 : node ≤ 1)
    (h6 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h7 : c = 0)
    (h8 : o+2*g<m)
    (h9 : o+2*g-m-i-a = 2*R)
    (h10 : 2*Q = o+node-1)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : g-i-R ≤ P)
    (h13 : o+g-a-R ≤ Q) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ g := by clear * - h0; omega
  have u1 : 0 ≤ 2*o + 4*g - m := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u8 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u10 : 0 ≤ i := by clear * - h4; omega
  have u11 : -1 ≤ -node := by clear * - h5; omega
  have u12 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h6; omega
  have u13 : 0 ≤ -c := by clear * - h7; omega
  have u15 : 1 ≤ -o - 2*g + m := by clear * - h8; omega
  have u17 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h9; omega
  have u18 : 1 ≤ node + o - 2*Q := by clear * - h10; omega
  have u20 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u21 : 0 ≤ i - g + P + R := by clear * - h12; omega
  have u22 : 0 ≤ -o - g + a + Q + R := by clear * - h13; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 22)))))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 22)))]


theorem discriminant_five_case_6415_14 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : m ≤ 2*(o+2*g))
    (h1 : 0 ≤ i)
    (h2 : node ≤ 1)
    (h3 : o+2*g<m)
    (h4 : o+2*g-m-i-a = 2*R)
    (h5 : 2*Q = o+node-1)
    (h6 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1) : False := by
  let d0 : ℤ := (m + 1) / 2
  have u0 : 0 ≤ 2*o + 4*g - m := by clear * - h0; omega
  have u1 : 0 ≤ i := by clear * - h1; omega
  have u2 : -1 ≤ -node := by clear * - h2; omega
  have u3 : 1 ≤ -o - 2*g + m := by clear * - h3; omega
  have u5 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h4; omega
  have u6 : 1 ≤ node + o - 2*Q := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u10 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h6; omega
  linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u9 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)))))]


theorem discriminant_five_case_6415_15 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : -i ≤ h)
    (h1 : a+h = 2*o+y)
    (h2 : 0 ≤ y)
    (h3 : m ≤ 2*(o+2*g))
    (h4 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : 0 ≤ i)
    (h7 : node ≤ 1)
    (h8 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h9 : c = 0)
    (h10 : o+2*g<m)
    (h11 : o+2*g-m-i-a = 2*R)
    (h12 : 2*Q = o+node-1)
    (h13 : loss ≤ 2*m-(o+2*g)+2*i)
    (h14 : 2*(g-i-R-P) ≤ o+2*g-(m+1)/2-h-i+1)
    (h15 : o+g-a-R ≤ Q) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u2 : 0 ≤ -2*o + a + h - y := by clear * - h1; omega
  have u4 : 0 ≤ 2*o + 4*g - m := by clear * - h3; omega
  have u6 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u7 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h4; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u13 : 0 ≤ i := by clear * - h6; omega
  have u15 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u16 : 0 ≤ -c := by clear * - h9; omega
  have u18 : 1 ≤ -o - 2*g + m := by clear * - h10; omega
  have u20 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h11; omega
  have u21 : 1 ≤ node + o - 2*Q := by clear * - h12; omega
  have u23 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h13; omega
  have u24 : -1 ≤ i + o - h + 2*P + 2*R - d0 := by clear * - h14; omega
  have u25 : 0 ≤ -o - g + a + Q + R := by clear * - h15; omega
  have u22 : -1 ≤ -node - o + 2*Q := by clear * - h12; omega
  have u9 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u0 : 0 ≤ i + h := by clear * - h0; omega
  have u14 : -1 ≤ -node := by clear * - h7; omega
  have v26r : -5 ≤ 2*(-node + i - o - m + P + 2*Q + R + d0 + 2*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u4 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 7))) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 4))))]
  have v26 : -2 ≤ -node + i - o - m + P + 2*Q + R + d0 + 2*d1 + d2 := by clear * - v26r; omega
  have v27r : -1 ≤ 2*(-node - o - g + Q + d0) := by linarith only [(add_le_add (add_le_add u22 u14) (add_le_add u6 u18))]
  have v27 : 0 ≤ -node - o - g + Q + d0 := by clear * - v27r; omega
  have u1 : 0 ≤ 2*o - a - h + y := by clear * - h1; omega
  have u3 : 0 ≤ y := by clear * - h2; omega
  have v28r : 1 ≤ 2*(o - a + y - R) := by linarith only [(add_le_add (add_le_add (add_le_add u1 u20) (add_le_add u0 u3)) u18)]
  have v28 : 1 ≤ o - a + y - R := by clear * - v28r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add u11 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) u15))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)) u18) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 3)) v26)))) (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 2))))]


theorem discriminant_five_case_6415_16 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : m ≤ 2*(o+2*g))
    (h1 : 0 ≤ i)
    (h2 : node ≤ 1)
    (h3 : o+2*g<m)
    (h4 : o+2*g-m-i-a = 2*R)
    (h5 : 2*Q = o+node-1)
    (h6 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1) : False := by
  let d0 : ℤ := (m + 1) / 2
  have u0 : 0 ≤ 2*o + 4*g - m := by clear * - h0; omega
  have u1 : 0 ≤ i := by clear * - h1; omega
  have u2 : -1 ≤ -node := by clear * - h2; omega
  have u3 : 1 ≤ -o - 2*g + m := by clear * - h3; omega
  have u5 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h4; omega
  have u6 : 1 ≤ node + o - 2*Q := by clear * - h5; omega
  have u9 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u10 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h6; omega
  linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u9 (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)))))]


theorem discriminant_five_case_6415_17 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : m ≤ 2*(o+2*g))
    (h1 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h2 : 0 ≤ c)
    (h3 : o+2*g<m)
    (h4 : o+2*g-m-i-a = 2*R)
    (h5 : k ≤ 2*a+4*R) : False := by
  let d0 : ℤ := (m + 1) / 2
  have u0 : 0 ≤ 2*o + 4*g - m := by clear * - h0; omega
  have u2 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u3 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h1; omega
  have u4 : 0 ≤ c := by clear * - h2; omega
  have u5 : 1 ≤ -o - 2*g + m := by clear * - h3; omega
  have u7 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h4; omega
  have u8 : 0 ≤ 2*a - k + 4*R := by clear * - h5; omega
  linarith only [(add_le_add (add_le_add (add_le_add u0 u2) (add_le_add u3 (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) u8))]


theorem discriminant_five_case_6415_18 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : m ≤ 2*(o+2*g))
    (h1 : o+2*g<m)
    (h2 : o+2*g-m-i-a = 2*R)
    (h3 : o+2*g-loss ≤ 2*a+4*R)
    (h4 : loss ≤ 2*i) : False := by
  have u0 : 0 ≤ 2*o + 4*g - m := by clear * - h0; omega
  have u1 : 1 ≤ -o - 2*g + m := by clear * - h1; omega
  have u3 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h2; omega
  have u4 : 0 ≤ -o - 2*g + 2*a + loss + 4*R := by clear * - h3; omega
  have u5 : 0 ≤ 2*i - loss := by clear * - h4; omega
  linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) u4)) u5)]


theorem discriminant_five_case_6415_19 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ g)
    (h1 : 0 ≤ a)
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2+(Q-o/2)/2 ≤ C)
    (h4 : i ≤ 1)
    (h5 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h6 : c = 0)
    (h7 : o+2*g-m-i-a = 2*R)
    (h8 : 2*P = o+y-1)
    (h9 : loss ≤ 2*m-(o+2*g)+2*i)
    (h10 : g-i-R ≤ P)
    (h11 : o+g-a-R ≤ Q)
    (h12 : y ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ g := by clear * - h0; omega
  have u1 : 0 ≤ a := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h5; omega
  have u12 : 0 ≤ -c := by clear * - h6; omega
  have u15 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h7; omega
  have u16 : 1 ≤ o + y - 2*P := by clear * - h8; omega
  have u18 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h9; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h10; omega
  have u8 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u17 : -1 ≤ -o - y + 2*P := by clear * - h8; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u20 : 0 ≤ -o - g + a + Q + R := by clear * - h11; omega
  have u21 : 0 ≤ -y := by clear * - h12; omega
  have u10 : -1 ≤ -i := by clear * - h4; omega
  have v25r : -3 ≤ 2*(-o - g + a - y + P + R + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)) u17) (add_le_add u6 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)))))]
  have v25 : -1 ≤ -o - g + a - y + P + R + d1 + d2 := by clear * - v25r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 3)) u11) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 3)))))]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
