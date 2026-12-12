import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem discriminant_five_case_6415_20 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ g)
    (h1 : 0 ≤ a)
    (h2 : m ≤ 2*(o+2*g))
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2+(Q-o/2)/2 ≤ C)
    (h5 : 0 ≤ i)
    (h6 : 0 ≤ node)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 0)
    (h9 : o+2*g-m-i-a = 2*R)
    (h10 : loss ≤ 2*m-(o+2*g)+2*i)
    (h11 : g-i-R ≤ P)
    (h12 : o+g-a-R ≤ Q)
    (h13 : (o+node)%2 = 0)
    (h14 : node ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + node) / 2
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u4 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u9 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u10 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u11 : 0 ≤ i := by clear * - h5; omega
  have u12 : 0 ≤ node := by clear * - h6; omega
  have u14 : 0 ≤ -c := by clear * - h8; omega
  have u17 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h9; omega
  have u18 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h10; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h11; omega
  have u20 : 0 ≤ -o - g + a + Q + R := by clear * - h12; omega
  have u22 : 0 ≤ -node - o + 2*d3 := by clear * - h13; omega
  have u13 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u1 : 0 ≤ a := by clear * - h1; omega
  have u0 : 0 ≤ g := by clear * - h0; omega
  have v24r : 1 ≤ 3*(-5*i + 6*c - k - P - C + loss - R) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u13 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u19 (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2)) u0))) u14)]
  have v24 : 1 ≤ -5*i + 6*c - k - P - C + loss - R := by clear * - v24r; omega
  have u21 : 0 ≤ node + o - 2*d3 := by clear * - ; omega
  have u7 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u23 : 0 ≤ -node := by clear * - h14; omega
  have v25r : -1 ≤ 2*(d1 - d3) := by linarith only [(add_le_add (add_le_add u21 u7) u23)]
  have v25 : 0 ≤ d1 - d3 := by clear * - v25r; omega
  have v27r : 2 ≤ 3*(-13*i + 16*c - 3*k - 2*P - 2*C + 3*loss) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) u5) (add_le_add u17 u18)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) u1) (add_le_add u4 (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2))))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))]
  have v27 : 1 ≤ -13*i + 16*c - 3*k - 2*P - 2*C + 3*loss := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4)) u11) (add_le_add u12 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u22 (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2)) v27))))]


theorem discriminant_five_case_6415_21 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : y ≤ 1)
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
    (h12 : 1 ≤ g) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u1 : -1 ≤ -y := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u8 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u10 : -1 ≤ -i := by clear * - h4; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h5; omega
  have u12 : 0 ≤ -c := by clear * - h6; omega
  have u15 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h7; omega
  have u16 : 1 ≤ o + y - 2*P := by clear * - h8; omega
  have u18 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h9; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h10; omega
  have u20 : 0 ≤ -o - g + a + Q + R := by clear * - h11; omega
  have u21 : 1 ≤ g := by clear * - h12; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 9)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 40))))))]


theorem discriminant_five_case_6415_22 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ g)
    (h1 : y ≤ 1)
    (h2 : node ≤ 1)
    (h3 : o+2*g<m)
    (h4 : o+2*g-m-i-a = 2*R)
    (h5 : 2*P = o+y-1)
    (h6 : g-i-R ≤ P)
    (h7 : o+g-a-R ≤ Q)
    (h8 : 2*Q = o+node-1) : False := by
  have u0 : 0 ≤ g := by clear * - h0; omega
  have u1 : -1 ≤ -y := by clear * - h1; omega
  have u2 : -1 ≤ -node := by clear * - h2; omega
  have u3 : 1 ≤ -o - 2*g + m := by clear * - h3; omega
  have u5 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h4; omega
  have u6 : 1 ≤ o + y - 2*P := by clear * - h5; omega
  have u8 : 0 ≤ i - g + P + R := by clear * - h6; omega
  have u9 : 0 ≤ -o - g + a + Q + R := by clear * - h7; omega
  have u10 : 1 ≤ node + o - 2*Q := by clear * - h8; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) u1) (add_le_add u2 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) u6) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))))) u10)]


theorem discriminant_five_case_6415_23 (node i c o g a h y m k P Q C loss R : ℤ)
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
    (h11 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1)
    (h12 : y ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ g := by clear * - h0; omega
  have u1 : 0 ≤ a := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u8 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h5; omega
  have u12 : 0 ≤ -c := by clear * - h6; omega
  have u15 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h7; omega
  have u16 : 1 ≤ o + y - 2*P := by clear * - h8; omega
  have u18 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h9; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h10; omega
  have u21 : 0 ≤ -y := by clear * - h12; omega
  have u17 : -1 ≤ -o - y + 2*P := by clear * - h8; omega
  have u20 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h11; omega
  have u10 : -1 ≤ -i := by clear * - h4; omega
  have v25r : -3 ≤ 2*(-o + a - y - m + 2*P + Q + R + d0) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) u21) (add_le_add u10 u15)))]
  have v25 : -1 ≤ -o + a - y - m + 2*P + Q + R + d0 := by clear * - v25r; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u14 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h7; omega
  have u13 : 0 ≤ c := by clear * - h6; omega
  have v23r : -31 ≤ 43*(-18*i + 23*c - 2*o - 2*g + a + 2*m - 4*k - 4*P - 2*C + 4*loss + R - 2*d0 + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 76))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 76))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 63)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 46)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 30))) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)))))]
  have v23 : 0 ≤ -18*i + 23*c - 2*o - 2*g + a + 2*m - 4*k - 4*P - 2*C + 4*loss + R - 2*d0 + d1 := by clear * - v23r; omega
  have v27r : -3 ≤ 2*(-14*i + 19*c - 3*o - 4*g + 2*a - y + 2*m - 3*k - 3*P - C + 3*loss + 2*R - d0 + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14)) u14) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 29)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 23))) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)))))]
  have v27 : -1 ≤ -14*i + 19*c - 3*o - 4*g + 2*a - y + 2*m - 3*k - 3*P - C + 3*loss + 2*R - d0 + d1 := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add u11 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 25)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 3)))))]


theorem discriminant_five_case_6415_24 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : m ≤ 2*(o+2*g))
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2 ≤ P)
    (h4 : o/2+(Q-o/2)/2 ≤ C)
    (h5 : 0 ≤ i)
    (h6 : 0 ≤ node)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 0)
    (h9 : o+2*g-m-i-a = 2*R)
    (h10 : loss ≤ 2*m-(o+2*g)+2*i)
    (h11 : g-i-R ≤ P)
    (h12 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1)
    (h13 : (o+node)%2 = 0)
    (h14 : node ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + node) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u1 : 0 ≤ 2*o + 4*g - m := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u9 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u10 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u12 : 0 ≤ node := by clear * - h6; omega
  have u14 : 0 ≤ -c := by clear * - h8; omega
  have u17 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h9; omega
  have u18 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h10; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h11; omega
  have u20 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h12; omega
  have u22 : 0 ≤ -node - o + 2*d3 := by clear * - h13; omega
  have u21 : 0 ≤ node + o - 2*d3 := by clear * - ; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u23 : 0 ≤ -node := by clear * - h14; omega
  have v26r : -1 ≤ 2*(d1 - d3) := by linarith only [(add_le_add (add_le_add u21 u6) u23)]
  have v26 : 0 ≤ d1 - d3 := by clear * - v26r; omega
  have u13 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u8 : 0 ≤ Q - d1 - 2*d2 := by clear * - ; omega
  have u7 : 0 ≤ P - d1 := by clear * - h3; omega
  have u11 : 0 ≤ i := by clear * - h5; omega
  have u15 : 0 ≤ c := by clear * - h8; omega
  have v27r : 3 ≤ 172*(-17*i + 23*c - o - g + m - 4*k - 2*P + Q - 2*C + 4*loss - 2*d0 - d1 - 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 168)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 92)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 152)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 152))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 125)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 119))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 158)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 160))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 79)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 170)))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 125)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 28)))))]
  have v27 : 1 ≤ -17*i + 23*c - o - g + m - 4*k - 2*P + Q - 2*C + 4*loss - 2*d0 - d1 - 2*d2 := by clear * - v27r; omega
  have u5 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have v25r : -1 ≤ 4*(o + 2*g - m + P - R) := by linarith only [(add_le_add (add_le_add (add_le_add u1 u6) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) u11))]
  have v25 : 0 ≤ o + 2*g - m + P - R := by clear * - v25r; omega
  have v31r : 5 ≤ 8*(-12*i + 18*c - 3*k - P + Q - C + 3*loss - d0 - 2*d1 - 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 12)) u1) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 10))) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12))))]
  have v31 : 1 ≤ -12*i + 18*c - 3*k - P + Q - C + 3*loss - d0 - 2*d1 - 2*d2 := by clear * - v31r; omega
  have v28r : -3 ≤ 4*(i + o + 3*g - m + P + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u17 (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))]
  have v28 : 0 ≤ i + o + 3*g - m + P + d1 := by clear * - v28r; omega
  have v30r : -1 ≤ 2*(i + o + 2*g - 2*m + 2*P + Q + d0 - d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u1 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8))))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 10)))]
  have v30 : 0 ≤ i + o + 2*g - 2*m + 2*P + Q + d0 - d1 := by clear * - v30r; omega
  have v34r : 4 ≤ 3*(-21*i + 29*c - 5*k - 2*P + Q - 3*C + 5*loss - d0 - 2*d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 12)) u17)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 9)) u0))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 3)))))]
  have v34 : 2 ≤ -21*i + 29*c - 5*k - 2*P + Q - 3*C + 5*loss - d0 - 2*d1 - d2 := by clear * - v34r; omega
  have v33r : 2 ≤ 3*(-7*i + 13*c + 2*o + 4*g - 3*m - 2*k + 2*P + Q - C + 2*loss - R + d0 - d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 17))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 15)))))]
  have v33 : 1 ≤ -7*i + 13*c + 2*o + 4*g - 3*m - 2*k + 2*P + Q - C + 2*loss - R + d0 - d1 - d2 := by clear * - v33r; omega
  have v32r : -1 ≤ 2*(3*o + 5*g - 2*m + P + Q - 2*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4))))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)))]
  have v32 : 0 ≤ 3*o + 5*g - 2*m + P + Q - 2*d1 := by clear * - v32r; omega
  have v37r : 3 ≤ 2*(-21*i + 31*c + 3*o + 5*g - 2*m - 5*k + Q - 3*C + 5*loss - 2*R - 2*d0 - 3*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 26))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 26)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 55)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 50)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 42))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 11))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3)))))]
  have v37 : 2 ≤ -21*i + 31*c + 3*o + 5*g - 2*m - 5*k + Q - 3*C + 5*loss - 2*R - 2*d0 - 3*d1 := by clear * - v37r; omega
  have v38r : -1 ≤ 2*(i + 4*o + 6*g - 2*m + P - 2*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 4)) u17) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 7)))]
  have v38 : 0 ≤ i + 4*o + 6*g - 2*m + P - 2*d1 + d2 := by clear * - v38r; omega
  have v36r : -1 ≤ 2*(3*o + 4*g - 2*m + 2*P - R - 2*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) u1)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6))))) u11)]
  have v36 : 0 ≤ 3*o + 4*g - 2*m + 2*P - R - 2*d1 + d2 := by clear * - v36r; omega
  have u16 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h9; omega
  have v40r : 64 ≤ 31*(-23*i + 37*c + 5*o + 7*g + a - 4*m - 6*k + 2*P + 2*Q - 3*C + 6*loss - d0 - 6*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 32))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 112))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 82)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 59))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 115)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 73)))))]
  have v40 : 3 ≤ -23*i + 37*c + 5*o + 7*g + a - 4*m - 6*k + 2*P + 2*Q - 3*C + 6*loss - d0 - 6*d1 := by clear * - v40r; omega
  have v29r : -5 ≤ 8*(-4*i + 6*c + 3*o + 6*g - 3*m - k + P + 2*Q + loss - 2*d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4))))]
  have v29 : 0 ≤ -4*i + 6*c + 3*o + 6*g - 3*m - k + P + 2*Q + loss - 2*d1 - d2 := by clear * - v29r; omega
  have v42r : 63 ≤ 25*(-22*i + 37*c + 6*o + 8*g + a - 5*m - 6*k + 3*P + 3*Q - 2*C + 6*loss + R - d0 - 8*d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 240)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 98)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 37)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 17))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 244)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 61)))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 101)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 234)))))]
  have v42 : 3 ≤ -22*i + 37*c + 6*o + 8*g + a - 5*m - 6*k + 3*P + 3*Q - 2*C + 6*loss + R - d0 - 8*d1 - d2 := by clear * - v42r; omega
  have v41r : 12 ≤ 25*(-21*i + 29*c + 6*o + 10*g + a - 4*m - 5*k - 2*P + 3*Q - 3*C + 5*loss - d0 - 5*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 242))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 219)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 152)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 213)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 233))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 233))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 160)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 248))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 189)))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 149)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 16)))))]
  have v41 : 1 ≤ -21*i + 29*c + 6*o + 10*g + a - 4*m - 5*k - 2*P + 3*Q - 3*C + 5*loss - d0 - 5*d1 := by clear * - v41r; omega
  have v44r : 31 ≤ 10*(-21*i + 39*c + 12*o + 16*g + 2*a - 7*m - 6*k + 4*P + 4*Q - 2*C + 6*loss + 2*R - 2*d0 - 13*d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v42 (by decide : (0 : ℤ) ≤ 58)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left v41 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 48)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 32))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 51)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 38)))))]
  have v44 : 4 ≤ -21*i + 39*c + 12*o + 16*g + 2*a - 7*m - 6*k + 4*P + 4*Q - 2*C + 6*loss + 2*R - 2*d0 - 13*d1 - d2 := by clear * - v44r; omega
  have v45r : 15 ≤ 32*(-8*i + 11*c + 2*o + 2*g - m - 2*k - P - C + 2*loss - R - 2*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v44 (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 17)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 24)))))]
  have v45 : 1 ≤ -8*i + 11*c + 2*o + 2*g - m - 2*k - P - C + 2*loss - R - 2*d1 := by clear * - v45r; omega
  have v46r : 113 ≤ 32*(-29*i + 50*c + 15*o + 19*g + 2*a - 8*m - 8*k + 3*P + 3*Q - 3*C + 8*loss + 2*R - 2*d0 - 15*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v44 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 15)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)))))]
  have v46 : 4 ≤ -29*i + 50*c + 15*o + 19*g + 2*a - 8*m - 8*k + 3*P + 3*Q - 3*C + 8*loss + 2*R - 2*d0 - 15*d1 + d2 := by clear * - v46r; omega
  have v48r : 102 ≤ 29*(-25*i + 46*c + 19*o + 23*g + 2*a - 10*m - 7*k + 6*P + 4*Q - 2*C + 7*loss + R - 3*d0 - 20*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v46 (by decide : (0 : ℤ) ≤ 57)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 50)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 50))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 51)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 52))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 55))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 18)))))]
  have v48 : 4 ≤ -25*i + 46*c + 19*o + 23*g + 2*a - 10*m - 7*k + 6*P + 4*Q - 2*C + 7*loss + R - 3*d0 - 20*d1 + d2 := by clear * - v48r; omega
  have v47r : -44 ≤ 29*(c + 2*o + 4*g + a - 2*m + P + Q + R - d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v46 (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 39))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 56)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 27)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 40)))))]
  have v47 : -1 ≤ c + 2*o + 4*g + a - 2*m + P + Q + R - d1 + 2*d2 := by clear * - v47r; omega
  have v49r : -11 ≤ 41*(-21*i + 29*c + 3*o + 4*g + 2*a - m - 5*k - 3*P - 3*C + 5*loss + 2*R - d0 - 2*d1 + 3*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v48 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 447))) (add_le_add (mul_le_mul_of_nonneg_left v47 (by decide : (0 : ℤ) ≤ 348)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 261)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 313)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 313))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 300)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 392))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 166)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 138))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 271)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 104)))) (add_le_add (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 128)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 149)))))]
  have v49 : 0 ≤ -21*i + 29*c + 3*o + 4*g + 2*a - m - 5*k - 3*P - 3*C + 5*loss + 2*R - d0 - 2*d1 + 3*d2 := by clear * - v49r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 83)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 76)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 132))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 76))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 44)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 80))) (add_le_add (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v49 (by decide : (0 : ℤ) ≤ 12))))))]


theorem discriminant_five_case_6415_25 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : y ≤ 1)
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2+(Q-o/2)/2 ≤ C)
    (h4 : i ≤ 1)
    (h5 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h6 : c = 0)
    (h7 : o+2*g-m-i-a = 2*R)
    (h8 : 2*P = o+y-1)
    (h9 : loss ≤ 2*m-(o+2*g)+2*i)
    (h10 : g-i-R ≤ P)
    (h11 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1)
    (h12 : 1 ≤ g) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u1 : -1 ≤ -y := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u8 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u10 : -1 ≤ -i := by clear * - h4; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h5; omega
  have u12 : 0 ≤ -c := by clear * - h6; omega
  have u15 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h7; omega
  have u16 : 1 ≤ o + y - 2*P := by clear * - h8; omega
  have u18 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h9; omega
  have u19 : 0 ≤ i - g + P + R := by clear * - h10; omega
  have u20 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h11; omega
  have u21 : 1 ≤ g := by clear * - h12; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 43)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 40)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 56))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 37)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 15)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 62))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 68))))))]


theorem discriminant_five_case_6415_26 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : m ≤ 2*(o+2*g))
    (h1 : 0 ≤ i)
    (h2 : node ≤ 1)
    (h3 : o+2*g<m)
    (h4 : o+2*g-m-i-a = 2*R)
    (h5 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1)
    (h6 : 2*Q = o+node-1) : False := by
  let d0 : ℤ := (m + 1) / 2
  have u0 : 0 ≤ 2*o + 4*g - m := by clear * - h0; omega
  have u1 : 0 ≤ i := by clear * - h1; omega
  have u2 : -1 ≤ -node := by clear * - h2; omega
  have u3 : 1 ≤ -o - 2*g + m := by clear * - h3; omega
  have u5 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h4; omega
  have u7 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u8 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h5; omega
  have u9 : 1 ≤ node + o - 2*Q := by clear * - h6; omega
  linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)) u7) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))))]


theorem discriminant_five_case_6415_27 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : m ≤ 2*(o+2*g))
    (h2 : o+2*g<m)
    (h3 : o+2*g-m-i-a = 2*R)
    (h4 : 2*P = o+y-1)
    (h5 : 2*(g-i-R-P) ≤ o+2*g-(m+1)/2-h-i+1) : False := by
  let d0 : ℤ := (m + 1) / 2
  have u1 : 0 ≤ -2*o + a + h - y := by clear * - h0; omega
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h1; omega
  have u3 : 1 ≤ -o - 2*g + m := by clear * - h2; omega
  have u5 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h3; omega
  have u6 : 1 ≤ o + y - 2*P := by clear * - h4; omega
  have u9 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u10 : -1 ≤ i + o - h + 2*P + 2*R - d0 := by clear * - h5; omega
  linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) u2) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2)) u9) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))))]


theorem discriminant_five_case_6415_28 (node i c o g a h y m k P Q C loss R : ℤ)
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


theorem discriminant_five_case_6415_29 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : -i ≤ o)
    (h1 : 0 ≤ m)
    (h2 : m ≤ 2*(o+2*g))
    (h3 : o/2 ≤ P)
    (h4 : o/2+(P-o/2)/2 ≤ C)
    (h5 : i ≤ 1)
    (h6 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h7 : c = 0)
    (h8 : loss ≤ 2*i)
    (h9 : o+2*g-loss ≤ k) : False := by
  let d0 : ℤ := (o) / 2
  let d1 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ i + o := by clear * - h0; omega
  have u8 : 0 ≤ C - d0 - d1 := by clear * - h4; omega
  have u10 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h6; omega
  have u11 : 0 ≤ -c := by clear * - h7; omega
  have u13 : 0 ≤ 2*i - loss := by clear * - h8; omega
  have u14 : 0 ≤ -o - 2*g + k + loss := by clear * - h9; omega
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u1 : 0 ≤ m := by clear * - h1; omega
  have u9 : -1 ≤ -i := by clear * - h5; omega
  have v15r : -1 ≤ 2*(o + g) := by linarith only [(add_le_add (add_le_add u2 u1) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))))]
  have v15 : 0 ≤ o + g := by clear * - v15r; omega
  have u7 : -1 ≤ -P + d0 + 2*d1 := by clear * - ; omega
  have u5 : 0 ≤ P - d0 := by clear * - h3; omega
  have v16r : -1 ≤ 2*(d1) := by linarith only [(add_le_add u7 u5)]
  have v16 : 0 ≤ d1 := by clear * - v16r; omega
  have u6 : 0 ≤ P - d0 - 2*d1 := by clear * - ; omega
  have u12 : 0 ≤ c := by clear * - h7; omega
  have v20r : 4 ≤ 7*(-18*i + 24*c - 4*k - 3*P - 2*C + 4*loss - d0 - d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 12))))]
  have v20 : 1 ≤ -18*i + 24*c - 4*k - 3*P - 2*C + 4*loss - d0 - d1 := by clear * - v20r; omega
  have v23r : 1 ≤ 6*(-2*i + 4*c - g + P + loss - 2*d0 - 2*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left v15 (by decide : (0 : ℤ) ≤ 4)))))]
  have v23 : 1 ≤ -2*i + 4*c - g + P + loss - 2*d0 - 2*d1 := by clear * - v23r; omega
  have u4 : -1 ≤ -o + 2*d0 := by clear * - ; omega
  have v27r : -1 ≤ 2*(g + d0) := by linarith only [(add_le_add (add_le_add u2 (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 2))) u1)]
  have v27 : 0 ≤ g + d0 := by clear * - v27r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u10 (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 43)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left v15 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v16 (by decide : (0 : ℤ) ≤ 11))))) (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 11))))]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
