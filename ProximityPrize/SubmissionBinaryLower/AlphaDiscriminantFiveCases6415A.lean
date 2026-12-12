import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem discriminant_five_case_6415_0 (node i c o g a h y m k P Q C loss R : ℤ)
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


theorem discriminant_five_case_6415_1 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : 0 ≤ y)
    (h2 : m ≤ 2*(o+2*g))
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2 ≤ P)
    (h5 : o/2+(Q-o/2)/2 ≤ C)
    (h6 : 0 ≤ i)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 0)
    (h9 : o+2*g-m-i-a = 2*R)
    (h10 : (o+y)%2 = 0)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : g-i-R ≤ P)
    (h13 : o+g-a-R ≤ Q)
    (h14 : y ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u1 : 0 ≤ y := by clear * - h1; omega
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u4 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u11 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u14 : 0 ≤ -c := by clear * - h8; omega
  have u17 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h9; omega
  have u19 : 0 ≤ -o - y + 2*d3 := by clear * - h10; omega
  have u20 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u21 : 0 ≤ i - g + P + R := by clear * - h12; omega
  have u18 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have u7 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u23 : 0 ≤ -y := by clear * - h14; omega
  have v26r : -1 ≤ 2*(d1 - d3) := by linarith only [(add_le_add (add_le_add u18 u7) u23)]
  have v26 : 0 ≤ d1 - d3 := by clear * - v26r; omega
  have u13 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u10 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u22 : 0 ≤ -o - g + a + Q + R := by clear * - h13; omega
  have u8 : 0 ≤ P - d1 := by clear * - h4; omega
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u12 : 0 ≤ i := by clear * - h6; omega
  have u15 : 0 ≤ c := by clear * - h8; omega
  have v27r : 2 ≤ 5*(-17*i + 23*c - o - 2*g + a + m - 4*k - 2*P - 2*C + 4*loss + R - d0 - d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14)))))]
  have v27 : 1 ≤ -17*i + 23*c - o - 2*g + a + m - 4*k - 2*P - 2*C + 4*loss + R - d0 - d1 := by clear * - v27r; omega
  have u16 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h9; omega
  have u6 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have v29r : -1 ≤ 2*(i + c + o + a + P + 2*R - 2*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 23))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12)) u0)) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 18)))))]
  have v29 : 0 ≤ i + c + o + a + P + 2*R - 2*d1 + d2 := by clear * - v29r; omega
  have v34r : 1 ≤ 2*(-16*i + 23*c + o - g + a - 4*k - 2*P - 2*C + 4*loss + 2*R - 3*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5)) u0) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 4)))) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))))]
  have v34 : 1 ≤ -16*i + 23*c + o - g + a - 4*k - 2*P - 2*C + 4*loss + 2*R - 3*d1 + d2 := by clear * - v34r; omega
  have v35r : -1 ≤ 2*(2*o + 3*g + a - m - d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u17 (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) u12) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3))))]
  have v35 : 0 ≤ 2*o + 3*g + a - m - d1 + d2 := by clear * - v35r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) u2) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 6)) v34)) v35))]


theorem discriminant_five_case_6415_2 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : 0 ≤ y)
    (h2 : m ≤ 2*(o+2*g))
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2+(Q-o/2)/2 ≤ C)
    (h5 : (o+y)/2 ≤ P)
    (h6 : 0 ≤ i)
    (h7 : 0 ≤ node)
    (h8 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h9 : c = 0)
    (h10 : o+2*g-m-i-a = 2*R)
    (h11 : (o+node)%2 = 0)
    (h12 : loss ≤ 2*m-(o+2*g)+2*i)
    (h13 : g-i-R ≤ P)
    (h14 : o+g-a-R ≤ Q)
    (h15 : node ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  let d4 : ℤ := (o + node) / 2
  have u1 : 0 ≤ y := by clear * - h1; omega
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u4 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u9 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u10 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u12 : -1 ≤ -o - y + 2*d3 := by clear * - ; omega
  have u13 : 0 ≤ P - d3 := by clear * - h5; omega
  have u15 : 0 ≤ node := by clear * - h7; omega
  have u16 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u17 : 0 ≤ -c := by clear * - h9; omega
  have u20 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h10; omega
  have u21 : 0 ≤ node + o - 2*d4 := by clear * - ; omega
  have u23 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h12; omega
  have u24 : 0 ≤ i - g + P + R := by clear * - h13; omega
  have u25 : 0 ≤ -o - g + a + Q + R := by clear * - h14; omega
  have u22 : 0 ≤ -node - o + 2*d4 := by clear * - h11; omega
  have u7 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u26 : 0 ≤ -node := by clear * - h15; omega
  have v28r : -1 ≤ 2*(-node - o + d1 + d4) := by linarith only [(add_le_add (add_le_add u22 u7) u26)]
  have v28 : 0 ≤ -node - o + d1 + d4 := by clear * - v28r; omega
  have u6 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u14 : 0 ≤ i := by clear * - h6; omega
  have v32r : -1 ≤ 2*(o + 2*g - m - R + d2) := by linarith only [(add_le_add (add_le_add (add_le_add u2 (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) u6)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) u0) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))]
  have v32 : 0 ≤ o + 2*g - m - R + d2 := by clear * - v32r; omega
  have v33r : -1 ≤ 2*(2*o + 3*g + a - m - d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u20 (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3))) u14))]
  have v33 : 0 ≤ 2*o + 3*g + a - m - d1 + d2 := by clear * - v33r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u1 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12))) (add_le_add u12 (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 4))) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 4))))]


theorem discriminant_five_case_6415_3 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : m ≤ 2*(o+2*g))
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2+(Q-o/2)/2 ≤ C)
    (h4 : 0 ≤ i)
    (h5 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h6 : c = 0)
    (h7 : o+2*g-m-i-a = 2*R)
    (h8 : loss ≤ 2*m-(o+2*g)+2*i)
    (h9 : g-i-R ≤ P)
    (h10 : o+g-a-R ≤ Q)
    (h11 : 1 ≤ g) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u1 : 0 ≤ 2*o + 4*g - m := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u8 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u12 : 0 ≤ -c := by clear * - h6; omega
  have u15 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h7; omega
  have u16 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h8; omega
  have u17 : 0 ≤ i - g + P + R := by clear * - h9; omega
  have u18 : 0 ≤ -o - g + a + Q + R := by clear * - h10; omega
  have u14 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h7; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u10 : 0 ≤ i := by clear * - h4; omega
  have v21r : -5 ≤ 4*(i - o + a + R + 2*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add u1 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u14 (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) u0) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))))]
  have v21 : -1 ≤ i - o + a + R + 2*d1 + d2 := by clear * - v21r; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h5; omega
  have u19 : 1 ≤ g := by clear * - h11; omega
  have u13 : 0 ≤ c := by clear * - h6; omega
  have v22r : 51 ≤ 40*(-17*i + 23*c - o - g + a + m - 4*k - 3*P - 2*C + 4*loss + R - d0) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 36)) u1) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add u14 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 28)))))]
  have v22 : 2 ≤ -17*i + 23*c - o - g + a + m - 4*k - 3*P - 2*C + 4*loss + R - d0 := by clear * - v22r; omega
  have v23r : -3 ≤ 4*(i + g + 2*a + 2*R + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3)) u6)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3))) u10))]
  have v23 : 0 ≤ i + g + 2*a + 2*R + d1 + d2 := by clear * - v23r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 8)) u8)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 6)) u18) (add_le_add v21 (mul_le_mul_of_nonneg_left v22 (by decide : (0 : ℤ) ≤ 2)))) v23))]


theorem discriminant_five_case_6415_4 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : 0 ≤ y)
    (h2 : m ≤ 2*(o+2*g))
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2 ≤ P)
    (h5 : o/2+(Q-o/2)/2 ≤ C)
    (h6 : 0 ≤ i)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 0)
    (h9 : o+2*g-m-i-a = 2*R)
    (h10 : (o+y)%2 = 0)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : g-i-R ≤ P)
    (h13 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1)
    (h14 : y ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u1 : 0 ≤ y := by clear * - h1; omega
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u4 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u10 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u11 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u12 : 0 ≤ i := by clear * - h6; omega
  have u14 : 0 ≤ -c := by clear * - h8; omega
  have u17 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h9; omega
  have u19 : 0 ≤ -o - y + 2*d3 := by clear * - h10; omega
  have u20 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u21 : 0 ≤ i - g + P + R := by clear * - h12; omega
  have u13 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u22 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h13; omega
  have u7 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u8 : 0 ≤ P - d1 := by clear * - h4; omega
  have v24r : -267 ≤ 172*(o + 4*g + a - m + Q + R - d0 + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 159))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 132)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 92)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 53))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 93)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 28)))))]
  have v24 : -1 ≤ o + 4*g + a - m + Q + R - d0 + d1 + d2 := by clear * - v24r; omega
  have u18 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have u23 : 0 ≤ -y := by clear * - h14; omega
  have v26r : -1 ≤ 2*(d1 - d3) := by linarith only [(add_le_add (add_le_add u18 u7) u23)]
  have v26 : 0 ≤ d1 - d3 := by clear * - v26r; omega
  have u16 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h9; omega
  have v28r : -3 ≤ 4*(i + o + 3*g - m + P + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u17 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3))))]
  have v28 : 0 ≤ i + o + 3*g - m + P + d1 := by clear * - v28r; omega
  have v30r : 4 ≤ 11*(-17*i + 22*c + g + a + m - 4*k - 3*P - 2*C + 4*loss + R - 2*d0) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 96)) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 90))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 41))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 13)))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 78))))]
  have v30 : 1 ≤ -17*i + 22*c + g + a + m - 4*k - 3*P - 2*C + 4*loss + R - 2*d0 := by clear * - v30r; omega
  have v29r : -15 ≤ 11*(2*i + 2*o + 5*g + 2*a - m + 2*P + 3*R - d0 + d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 69))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 71)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 69)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 77)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 58))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 84)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 86)))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 21))))]
  have v29 : -1 ≤ 2*i + 2*o + 5*g + 2*a - m + 2*P + 3*R - d0 + d1 + 2*d2 := by clear * - v29r; omega
  have u6 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u15 : 0 ≤ c := by clear * - h8; omega
  have v31r : -163 ≤ 152*(4*i + c + o + 2*g + 3*a + 3*P + 5*R - d0 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v30 (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 131))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 122)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 11))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 100)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 97)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 125)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 146)))))]
  have v31 : -1 ≤ 4*i + c + o + 2*g + 3*a + 3*P + 5*R - d0 + 2*d2 := by clear * - v31r; omega
  have v32r : -141 ≤ 152*(-12*i + 18*c - o - g + 3*a + 3*m - 3*k - 2*P + Q - C + 3*loss + 4*R - 5*d0 - 2*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 151)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 148)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 130)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 148))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 125)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 141))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 52)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 150))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 55)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 92)))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 27)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 6)))))]
  have v32 : 0 ≤ -12*i + 18*c - o - g + 3*a + 3*m - 3*k - 2*P + Q - C + 3*loss + 4*R - 5*d0 - 2*d1 + d2 := by clear * - v32r; omega
  have v25r : -1 ≤ 4*(o + 2*g - m + P - R) := by linarith only [(add_le_add (add_le_add (add_le_add u2 u7) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) u12))]
  have v25 : 0 ≤ o + 2*g - m + P - R := by clear * - v25r; omega
  have v34r : 1 ≤ 2*(-15*i + 23*c + o + 3*g + 3*a + m - 4*k - P - 2*C + 4*loss + 3*R - 3*d0 - d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 310)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 120))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 97)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 94))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 110))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 94)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 164)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 216)))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 142)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 81)))))]
  have v34 : 1 ≤ -15*i + 23*c + o + 3*g + 3*a + m - 4*k - P - 2*C + 4*loss + 3*R - 3*d0 - d1 + d2 := by clear * - v34r; omega
  have v33r : -3 ≤ 2*(-5*i + 14*c + 2*o + 3*g + 5*a + 2*m - 2*k + P + 2*loss + 6*R - 5*d0 - 4*d1 + 3*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 192))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 278)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 215)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 278)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 218))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 296)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 202))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 218)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 282))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 148)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 96)))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 170)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 231)))))]
  have v33 : -1 ≤ -5*i + 14*c + 2*o + 3*g + 5*a + 2*m - 2*k + P + 2*loss + 6*R - 5*d0 - 4*d1 + 3*d2 := by clear * - v33r; omega
  have v35r : -8 ≤ 13*(-2*i + 8*c + 4*o + 6*g + 3*a + m - k + P + loss + 3*R - 5*d0 - 4*d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v33 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 23)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 18))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9)) u4)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 18))))]
  have v35 : 0 ≤ -2*i + 8*c + 4*o + 6*g + 3*a + m - k + P + loss + 3*R - 5*d0 - 4*d1 + 2*d2 := by clear * - v35r; omega
  have v37r : 1 ≤ 6*(-2*i + 7*c + 4*o + 6*g + 3*a - k + P + loss + 3*R - 3*d0 - 3*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add v30 (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5))))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4))))]
  have v37 : 1 ≤ -2*i + 7*c + 4*o + 6*g + 3*a - k + P + loss + 3*R - 3*d0 - 3*d1 + d2 := by clear * - v37r; omega
  have v40r : 27 ≤ 26*(-21*i + 29*c + o + 2*a + 2*m - 5*k - 4*P - 3*C + 5*loss + 2*R - 3*d0 - 3*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left v37 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left v32 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)) u21))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 25)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 10)))))]
  have v40 : 2 ≤ -21*i + 29*c + o + 2*a + 2*m - 5*k - 4*P - 3*C + 5*loss + 2*R - 3*d0 - 3*d1 + d2 := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 41)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 30)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 30)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 28)) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 6))))))]


theorem discriminant_five_case_6415_5 (node i c o g a h y m k P Q C loss R : ℤ)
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
    (h10 : (o+node)%2 = 0)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : g-i-R ≤ P)
    (h13 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1)
    (h14 : node ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + node) / 2
  have u1 : 0 ≤ 2*o + 4*g - m := by clear * - h1; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u9 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u10 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u12 : 0 ≤ node := by clear * - h6; omega
  have u14 : 0 ≤ -c := by clear * - h8; omega
  have u17 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h9; omega
  have u19 : 0 ≤ -node - o + 2*d3 := by clear * - h10; omega
  have u20 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u21 : 0 ≤ i - g + P + R := by clear * - h12; omega
  have u18 : 0 ≤ node + o - 2*d3 := by clear * - ; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u23 : 0 ≤ -node := by clear * - h14; omega
  have v26r : -1 ≤ 2*(d1 - d3) := by linarith only [(add_le_add (add_le_add u18 u6) u23)]
  have v26 : 0 ≤ d1 - d3 := by clear * - v26r; omega
  have u13 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u22 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h13; omega
  have u5 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u16 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h9; omega
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u7 : 0 ≤ P - d1 := by clear * - h3; omega
  have u11 : 0 ≤ i := by clear * - h5; omega
  have v25r : -1 ≤ 4*(o + 2*g - m + P - R) := by linarith only [(add_le_add (add_le_add (add_le_add u1 u6) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) u11))]
  have v25 : 0 ≤ o + 2*g - m + P - R := by clear * - v25r; omega
  have v32r : -1 ≤ 2*(i + 2*o + 3*g + a - m + P + Q + 2*R - 2*d1) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 4))))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)))]
  have v32 : 0 ≤ i + 2*o + 3*g + a - m + P + Q + 2*R - 2*d1 := by clear * - v32r; omega
  have v28r : -3 ≤ 4*(i + o + 3*g - m + P + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u17 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))]
  have v28 : 0 ≤ i + o + 3*g - m + P + d1 := by clear * - v28r; omega
  have v36r : -1 ≤ 2*(i + 2*o + 3*g + a - m + P + R - d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add v32 u9) (add_le_add v28 u0)) u5)]
  have v36 : 0 ≤ i + 2*o + 3*g + a - m + P + R - d1 + d2 := by clear * - v36r; omega
  have v38r : -13 ≤ 10*(i - o - g + a + Q + 2*R + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u13 v36) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9))) (add_le_add u5 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)) u0) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 5)))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7))))]
  have v38 : -1 ≤ i - o - g + a + Q + 2*R + d2 := by clear * - v38r; omega
  have v39r : 3 ≤ 10*(-16*i + 22*c + 2*o + g + 2*a - 4*k - 2*P - 2*C + 4*loss + 2*R - d0 - 3*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 4)) u3) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 5)))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))]
  have v39 : 1 ≤ -16*i + 22*c + 2*o + g + 2*a - 4*k - 2*P - 2*C + 4*loss + 2*R - d0 - 3*d1 + d2 := by clear * - v39r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 27))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 6)))))]


theorem discriminant_five_case_6415_6 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : m ≤ 2*(o+2*g))
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2+(Q-o/2)/2 ≤ C)
    (h4 : 0 ≤ i)
    (h5 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h6 : c = 0)
    (h7 : o+2*g-m-i-a = 2*R)
    (h8 : loss ≤ 2*m-(o+2*g)+2*i)
    (h9 : g-i-R ≤ P)
    (h10 : 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1)
    (h11 : 1 ≤ g) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u3 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u4 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u8 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u12 : 0 ≤ -c := by clear * - h6; omega
  have u15 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h7; omega
  have u16 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h8; omega
  have u17 : 0 ≤ i - g + P + R := by clear * - h9; omega
  have u18 : -1 ≤ -o + a + 2*Q + 2*R - d0 := by clear * - h10; omega
  have u1 : 0 ≤ 2*o + 4*g - m := by clear * - h1; omega
  have u6 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u14 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h7; omega
  have u10 : 0 ≤ i := by clear * - h4; omega
  have v21r : -1 ≤ 2*(i + g + a + R + d1) := by linarith only [(add_le_add (add_le_add (add_le_add u1 u6) (add_le_add u14 u0)) u10)]
  have v21 : 0 ≤ i + g + a + R + d1 := by clear * - v21r; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h5; omega
  have u19 : 1 ≤ g := by clear * - h11; omega
  have u13 : 0 ≤ c := by clear * - h6; omega
  have v20r : -131 ≤ 86*(i + c + 2*g + 2*a + Q + 3*R - d0 + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 79))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 66)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 46)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 23)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 59))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 47)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 23)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 72)))))]
  have v20 : -1 ≤ i + c + 2*g + 2*a + Q + 3*R - d0 + d1 + d2 := by clear * - v20r; omega
  have v25r : -4 ≤ 3*(i + c + 2*o + 6*g + 2*a - m + 2*R - d0 + 2*d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 34))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 41)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 18))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3))))]
  have v25 : -1 ≤ i + c + 2*o + 6*g + 2*a - m + 2*R - d0 + 2*d1 + 2*d2 := by clear * - v25r; omega
  have v26r : 4 ≤ 3*(-17*i + 23*c + g + a - 4*k - 3*P - 2*C + 4*loss + R) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 46)) (mul_le_mul_of_nonneg_left v20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 38)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 24))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 30))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 42)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 46)))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 45))))]
  have v26 : 2 ≤ -17*i + 23*c + g + a - 4*k - 3*P - 2*C + 4*loss + R := by clear * - v26r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 38))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 20))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 15)) u18) (add_le_add (mul_le_mul_of_nonneg_left v21 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 5))))]


theorem discriminant_five_case_6415_7 (node i c o g a h y m k P Q C loss R : ℤ)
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
    (h15 : o+g-a-R ≤ Q) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have u7 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u8 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h5; omega
  have u10 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u12 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u13 : 0 ≤ C - d1 - d2 := by clear * - h6; omega
  have u15 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u16 : 0 ≤ -c := by clear * - h9; omega
  have u18 : 1 ≤ -o - 2*g + m := by clear * - h10; omega
  have u20 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h11; omega
  have u23 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h13; omega
  have u24 : -1 ≤ i + o - h + 2*P + 2*R - d0 := by clear * - h14; omega
  have u25 : 0 ≤ -o - g + a + Q + R := by clear * - h15; omega
  have u22 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u4 : 0 ≤ y := by clear * - h3; omega
  have v28r : -1 ≤ 2*(-o + d1 + d3) := by linarith only [(add_le_add (add_le_add u22 u10) u4)]
  have v28 : 0 ≤ -o + d1 + d3 := by clear * - v28r; omega
  have u5 : 0 ≤ 2*o + 4*g - m := by clear * - h4; omega
  have u9 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u14 : 0 ≤ i := by clear * - h7; omega
  have v38r : -1 ≤ 2*(o + 2*g - m - R + d2) := by linarith only [(add_le_add (add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u9 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) u0) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))]
  have v38 : 0 ≤ o + 2*g - m - R + d2 := by clear * - v38r; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have v45r : -1 ≤ 2*(i + o + g - m + P + R + d0) := by linarith only [(add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))))]
  have v45 : 0 ≤ i + o + g - m + P + R + d0 := by clear * - v45r; omega
  have u21 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have v46r : 1 ≤ 2*(-g + y + d0 - d3) := by linarith only [(add_le_add (add_le_add u21 u4) (add_le_add u7 u18))]
  have v46 : 1 ≤ -g + y + d0 - d3 := by clear * - v46r; omega
  have v51r : -2 ≤ 3*(g + a - m + d0 + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 2))))]
  have v51 : 0 ≤ g + a - m + d0 + d1 + d2 := by clear * - v51r; omega
  have v52r : -4 ≤ 3*(o + 4*g + a - 2*m + d0 + 2*d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 4))))]
  have v52 : -1 ≤ o + 4*g + a - 2*m + d0 + 2*d1 + 2*d2 := by clear * - v52r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v46 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v51 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left v52 (by decide : (0 : ℤ) ≤ 4))))]


theorem discriminant_five_case_6415_8 (node i c o g a h y m k P Q C loss R : ℤ)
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
    (h15 : o+g-a-R ≤ Q) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u3 : 0 ≤ -2*o + a + h - y := by clear * - h2; omega
  have u7 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u8 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h5; omega
  have u10 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u12 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u13 : 0 ≤ C - d1 - d2 := by clear * - h6; omega
  have u15 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h8; omega
  have u16 : 0 ≤ -c := by clear * - h9; omega
  have u18 : 1 ≤ -o - 2*g + m := by clear * - h10; omega
  have u20 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h11; omega
  have u23 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h13; omega
  have u24 : -1 ≤ i + o - h + 2*P + 2*R - d0 := by clear * - h14; omega
  have u25 : 0 ≤ -o - g + a + Q + R := by clear * - h15; omega
  have u22 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u4 : 0 ≤ y := by clear * - h3; omega
  have v28r : -1 ≤ 2*(-o + d1 + d3) := by linarith only [(add_le_add (add_le_add u22 u10) u4)]
  have v28 : 0 ≤ -o + d1 + d3 := by clear * - v28r; omega
  have u5 : 0 ≤ 2*o + 4*g - m := by clear * - h4; omega
  have u9 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u14 : 0 ≤ i := by clear * - h7; omega
  have v38r : -1 ≤ 2*(o + 2*g - m - R + d2) := by linarith only [(add_le_add (add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u9 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) u0) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))]
  have v38 : 0 ≤ o + 2*g - m - R + d2 := by clear * - v38r; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have v45r : -1 ≤ 2*(i + o + g - m + P + R + d0) := by linarith only [(add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))))]
  have v45 : 0 ≤ i + o + g - m + P + R + d0 := by clear * - v45r; omega
  have u21 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have v46r : 1 ≤ 2*(-g + y + d0 - d3) := by linarith only [(add_le_add (add_le_add u21 u4) (add_le_add u7 u18))]
  have v46 : 1 ≤ -g + y + d0 - d3 := by clear * - v46r; omega
  have v51r : -2 ≤ 3*(g + a - m + d0 + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add u5 (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 2))))]
  have v51 : 0 ≤ g + a - m + d0 + d1 + d2 := by clear * - v51r; omega
  have v52r : -4 ≤ 3*(o + 4*g + a - 2*m + d0 + 2*d1 + 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 4))))]
  have v52 : -1 ≤ o + 4*g + a - 2*m + d0 + 2*d1 + 2*d2 := by clear * - v52r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 21))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 24))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 56))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v28 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left v45 (by decide : (0 : ℤ) ≤ 28)))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v46 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v51 (by decide : (0 : ℤ) ≤ 6))) (mul_le_mul_of_nonneg_left v52 (by decide : (0 : ℤ) ≤ 4))))]


theorem discriminant_five_case_6415_9 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -i ≤ h)
    (h2 : m ≤ 2*(o+2*g))
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2+(Q-o/2)/2 ≤ C)
    (h5 : 0 ≤ i)
    (h6 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h7 : c = 0)
    (h8 : o+2*g-m-i-a = 2*R)
    (h9 : loss ≤ 2*m-(o+2*g)+2*i)
    (h10 : 2*(g-i-R-P) ≤ o+2*g-(m+1)/2-h-i+1)
    (h11 : o+g-a-R ≤ Q)
    (h12 : 1 ≤ g) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u0 : 0 ≤ a := by clear * - h0; omega
  have u4 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u9 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u10 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u13 : 0 ≤ -c := by clear * - h7; omega
  have u16 : 0 ≤ -i + o + 2*g - a - m - 2*R := by clear * - h8; omega
  have u17 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h9; omega
  have u19 : 0 ≤ -o - g + a + Q + R := by clear * - h11; omega
  have u2 : 0 ≤ 2*o + 4*g - m := by clear * - h2; omega
  have u8 : 0 ≤ Q - d1 - 2*d2 := by clear * - ; omega
  have u7 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u11 : 0 ≤ i := by clear * - h5; omega
  have v22r : -3 ≤ 4*(2*g - m + Q - R + d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add u2 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) u0) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 3))))]
  have v22 : 0 ≤ 2*g - m + Q - R + d1 - d2 := by clear * - v22r; omega
  have u12 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h6; omega
  have u18 : -1 ≤ i + o - h + 2*P + 2*R - d0 := by clear * - h10; omega
  have u1 : 0 ≤ i + h := by clear * - h1; omega
  have u20 : 1 ≤ g := by clear * - h12; omega
  have v23r : 33 ≤ 32*(-17*i + 22*c - o + a + m - 4*k - 3*P + Q - 2*C + 4*loss + R - 2*d0 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 92)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 19))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 76)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 76))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 37))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 84))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 90)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 43)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 45)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 92))) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 68)))))]
  have v23 : 2 ≤ -17*i + 22*c - o + a + m - 4*k - 3*P + Q - 2*C + 4*loss + R - 2*d0 - d2 := by clear * - v23r; omega
  have u15 : 0 ≤ i - o - 2*g + a + m + 2*R := by clear * - h8; omega
  have v25r : 1 ≤ 10*(i + c + g + 2*a + m + Q + 2*R - 2*d0 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 17))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 16)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left v22 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 4))))]
  have v25 : 1 ≤ i + c + g + 2*a + m + Q + 2*R - 2*d0 - d2 := by clear * - v25r; omega
  have v26r : -1 ≤ 2*(i + o + g - m + P + R + d0) := by linarith only [(add_le_add (add_le_add u2 (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))))]
  have v26 : 0 ≤ i + o + g - m + P + R + d0 := by clear * - v26r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 7)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 25))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (add_le_add u19 v22) (add_le_add (mul_le_mul_of_nonneg_left v23 (by decide : (0 : ℤ) ≤ 4)) v25)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 12))))]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
