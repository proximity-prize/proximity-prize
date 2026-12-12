import Mathlib.Tactic
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem discriminant_five_case_6415_50 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : -i ≤ h)
    (h1 : a+h = 2*o+y)
    (h2 : 0 ≤ y)
    (h3 : 0 ≤ m)
    (h4 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : (o+y)/2 ≤ P)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 1)
    (h9 : i = 0)
    (h10 : a = 1)
    (h11 : loss ≤ 2*i)
    (h12 : (o+y)%2 = 0)
    (h13 : y ≤ 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u4 : 0 ≤ m := by clear * - h3; omega
  have u6 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u13 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have u16 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u7 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h4; omega
  have u14 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u23 : 0 ≤ 2*i - loss := by clear * - h11; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u8 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u15 : 0 ≤ P - d3 := by clear * - h6; omega
  have u24 : 0 ≤ -y := by clear * - h13; omega
  have v29r : -1 ≤ 2*(-y + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) u14) (add_le_add u8 (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3)))]
  have v29 : 0 ≤ -y + d2 := by clear * - v29r; omega
  have u1 : 0 ≤ 2*o - a - h + y := by clear * - h1; omega
  have u0 : 0 ≤ i + h := by clear * - h0; omega
  have u21 : -1 ≤ -a := by clear * - h10; omega
  have u20 : 0 ≤ i := by clear * - h9; omega
  have v25r : -3 ≤ 4*(i + o - a - d1) := by linarith only [(add_le_add (add_le_add (add_le_add u1 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u0 (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add u24 (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3))))]
  have v25 : 0 ≤ i + o - a - d1 := by clear * - v25r; omega
  have u22 : 1 ≤ a := by clear * - h10; omega
  have u19 : 0 ≤ -i := by clear * - h9; omega
  have u17 : -1 ≤ -c := by clear * - h8; omega
  have v30r : 1 ≤ 10*(-y - d0 - d1 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u16 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 7))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 5))) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 7))))]
  have v30 : 1 ≤ -y - d0 - d1 + d3 := by clear * - v30r; omega
  have u9 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u3 : 0 ≤ y := by clear * - h2; omega
  have v31r : -1 ≤ 2*(-o + d1 + d3) := by linarith only [(add_le_add (add_le_add u14 u9) u3)]
  have v31 : 0 ≤ -o + d1 + d3 := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add u4 u6) (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 2)))]


theorem discriminant_five_case_6415_51 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : 0 ≤ y)
    (h2 : 0 ≤ m)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2+(P-o/2)/2 ≤ C)
    (h5 : (o+y)/2 ≤ P)
    (h6 : 0 ≤ i)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 1)
    (h9 : a = 1)
    (h10 : 2 ≤ h)
    (h11 : loss ≤ 2*i)
    (h12 : (o+y)%2 = 0)
    (h13 : o+2*g-loss ≤ 2*a+4*R)
    (h14 : 2*a+4*R ≤ o+2*g-loss) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u3 : 0 ≤ m := by clear * - h2; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u11 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u13 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u14 : 0 ≤ P - d3 := by clear * - h5; omega
  have u15 : 0 ≤ i := by clear * - h6; omega
  have u16 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u17 : -1 ≤ -c := by clear * - h8; omega
  have u20 : 1 ≤ a := by clear * - h9; omega
  have u21 : 2 ≤ h := by clear * - h10; omega
  have u22 : 0 ≤ 2*i - loss := by clear * - h11; omega
  have u23 : 0 ≤ -o - 2*g + 2*a + loss + 4*R := by clear * - h13; omega
  have u24 : 0 ≤ o + 2*g - 2*a - loss - 4*R := by clear * - h14; omega
  have u8 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have v25r : -1 ≤ 2*(i + g - a - loss - 2*R + d1) := by linarith only [(add_le_add (add_le_add u24 u22) u8)]
  have v25 : 0 ≤ i + g - a - loss - 2*R + d1 := by clear * - v25r; omega
  have u7 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u1 : 0 ≤ -2*o + a + h - y := by clear * - h0; omega
  have u2 : 0 ≤ y := by clear * - h1; omega
  have u19 : -1 ≤ -a := by clear * - h9; omega
  have v29r : -3 ≤ 4*(-2*o + h + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u21 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)))]
  have v29 : 0 ≤ -2*o + h + d1 := by clear * - v29r; omega
  have v36r : 4 ≤ 3*(i - o - g + a + h + 2*R) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)) u7) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4)))]
  have v36 : 2 ≤ i - o - g + a + h + 2*R := by clear * - v36r; omega
  have u10 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have v27r : -3 ≤ 4*(-o + d1 + d2 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u8 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)))]
  have v27 : 0 ≤ -o + d1 + d2 + d3 := by clear * - v27r; omega
  have v40r : 11 ≤ 9*(i - g + a + 2*R + 2*d2 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 14))))) (add_le_add (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 8))))]
  have v40 : 2 ≤ i - g + a + 2*R + 2*d2 + d3 := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 5))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 8))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 5)) u21)) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 9)) u23) (add_le_add (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left v36 (by decide : (0 : ℤ) ≤ 4)))))) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 6)))]


theorem discriminant_five_case_6415_52 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : y ≤ 1)
    (h2 : o/2+(P-o/2)/2 ≤ C)
    (h3 : (o+y)/2 ≤ P)
    (h4 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h5 : c = 1)
    (h6 : i = 0)
    (h7 : a = 1)
    (h8 : 2 ≤ h)
    (h9 : loss ≤ 2*i)
    (h10 : (o+y)%2 = 0)
    (h11 : 2*a+4*R ≤ k)
    (h12 : o+2*g-loss ≤ 2*a+4*R)
    (h13 : 1 ≤ g) : False := by
  let d0 : ℤ := (o) / 2
  let d1 : ℤ := (P - o / 2) / 2
  let d2 : ℤ := (o + y) / 2
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u4 : -1 ≤ -o + 2*d0 := by clear * - ; omega
  have u6 : -1 ≤ -P + d0 + 2*d1 := by clear * - ; omega
  have u7 : 0 ≤ C - d0 - d1 := by clear * - h2; omega
  have u9 : 0 ≤ -o - y + 2*d2 := by clear * - h10; omega
  have u10 : 0 ≤ P - d2 := by clear * - h3; omega
  have u11 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h4; omega
  have u12 : -1 ≤ -c := by clear * - h5; omega
  have u15 : 0 ≤ i := by clear * - h6; omega
  have u17 : 1 ≤ a := by clear * - h7; omega
  have u18 : 2 ≤ h := by clear * - h8; omega
  have u19 : 0 ≤ 2*i - loss := by clear * - h9; omega
  have u20 : 0 ≤ -2*a + k - 4*R := by clear * - h11; omega
  have u21 : 0 ≤ -o - 2*g + 2*a + loss + 4*R := by clear * - h12; omega
  have u22 : 1 ≤ g := by clear * - h13; omega
  have u3 : 0 ≤ o - 2*d0 := by clear * - ; omega
  have u2 : -1 ≤ -y := by clear * - h1; omega
  have u16 : -1 ≤ -a := by clear * - h7; omega
  have u14 : 0 ≤ -i := by clear * - h6; omega
  have v29r : 1 ≤ 4*(i - g + a + 3*R - d0) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 6)) u0) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 4)) u18) (add_le_add u2 (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 3))))) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4)))]
  have v29 : 1 ≤ i - g + a + 3*R - d0 := by clear * - v29r; omega
  have v30r : 1 ≤ 2*(2*o - a - d0) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)))) u16)]
  have v30 : 1 ≤ 2*o - a - d0 := by clear * - v30r; omega
  have v39r : 1 ≤ 3*(R + d0) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add u17 (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 3))))]
  have v39 : 1 ≤ R + d0 := by clear * - v39r; omega
  have v43r : 1 ≤ 2*(R) := by linarith only [(add_le_add (add_le_add (add_le_add v29 v39) (add_le_add u22 u16)) u14)]
  have v43 : 1 ≤ R := by clear * - v43r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 12)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 22))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 108))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 35))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 28)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 16)) (mul_le_mul_of_nonneg_left v43 (by decide : (0 : ℤ) ≤ 48))))))]


theorem discriminant_five_case_6415_53 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : 0 ≤ y)
    (h2 : 0 ≤ m)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2+(P-o/2)/2 ≤ C)
    (h5 : (o+y)/2 ≤ P)
    (h6 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h7 : c = 1)
    (h8 : i = 0)
    (h9 : a = 1)
    (h10 : 2 ≤ h)
    (h11 : loss ≤ 2*i)
    (h12 : 2*a+4*R ≤ k)
    (h13 : k ≤ 2*a+4*R) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u10 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u11 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u13 : -1 ≤ -o - y + 2*d3 := by clear * - ; omega
  have u14 : 0 ≤ P - d3 := by clear * - h5; omega
  have u15 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h6; omega
  have u16 : -1 ≤ -c := by clear * - h7; omega
  have u18 : 0 ≤ -i := by clear * - h8; omega
  have u21 : 1 ≤ a := by clear * - h9; omega
  have u22 : 2 ≤ h := by clear * - h10; omega
  have u23 : 0 ≤ 2*i - loss := by clear * - h11; omega
  have u25 : 0 ≤ 2*a - k + 4*R := by clear * - h13; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u24 : 0 ≤ -2*a + k - 4*R := by clear * - h12; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u3 : 0 ≤ m := by clear * - h2; omega
  have u20 : -1 ≤ -a := by clear * - h9; omega
  have u19 : 0 ≤ i := by clear * - h8; omega
  have v26r : -1 ≤ 2*(i - c - 2*a + k - 3*R + d0) := by linarith only [(add_le_add (add_le_add (add_le_add u6 (mul_le_mul_of_nonneg_left u24 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 3)))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))))]
  have v26 : 0 ≤ i - c - 2*a + k - 3*R + d0 := by clear * - v26r; omega
  have v29r : -1 ≤ 2*(2*i - 3*c - a + k - R - d0) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 3)) u24) (add_le_add u5 u3)) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2))))]
  have v29 : 0 ≤ 2*i - 3*c - a + k - R - d0 := by clear * - v29r; omega
  have u1 : 0 ≤ -2*o + a + h - y := by clear * - h0; omega
  have u8 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u2 : 0 ≤ y := by clear * - h1; omega
  have v30r : -3 ≤ 4*(-2*o + h + d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u22 (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)))) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)))]
  have v30 : 0 ≤ -2*o + h + d1 := by clear * - v30r; omega
  have v31r : -3 ≤ 2*(-o + 2*d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 2)) u13) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) u2)]
  have v31 : -1 ≤ -o + 2*d1 + d2 := by clear * - v31r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 19)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 21)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 19)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 38)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 49)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 21))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 54)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left u25 (by decide : (0 : ℤ) ≤ 35)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 35)) (mul_le_mul_of_nonneg_left v29 (by decide : (0 : ℤ) ≤ 35))) (add_le_add (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 9)) v31))))]


theorem discriminant_five_case_6415_54 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : y ≤ 1)
    (h2 : 0 ≤ m)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2 ≤ P)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : 0 ≤ i)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 1)
    (h9 : a = 1)
    (h10 : 2 ≤ h)
    (h11 : loss ≤ 2*i)
    (h12 : 2*P = o+y-1) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u8 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u9 : 0 ≤ P - d1 := by clear * - h4; omega
  have u15 : -1 ≤ -c := by clear * - h8; omega
  have u18 : 1 ≤ a := by clear * - h9; omega
  have u21 : 1 ≤ o + y - 2*P := by clear * - h12; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u22 : -1 ≤ -o - y + 2*P := by clear * - h12; omega
  have u2 : -1 ≤ -y := by clear * - h1; omega
  have v24r : -7 ≤ 4*(-o - y + P + d1 + d2) := by linarith only [(add_le_add (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 3))) (add_le_add u8 u2))]
  have v24 : -1 ≤ -o - y + P + d1 + d2 := by clear * - v24r; omega
  have u10 : 0 ≤ P - d1 - 2*d2 := by clear * - ; omega
  have u1 : 0 ≤ -2*o + a + h - y := by clear * - h0; omega
  have u7 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u19 : 2 ≤ h := by clear * - h10; omega
  have v31r : 1 ≤ 2*(-o + a + h - y - d1) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u19 u2)) u18)]
  have v31 : 1 ≤ -o + a + h - y - d1 := by clear * - v31r; omega
  have u17 : -1 ≤ -a := by clear * - h9; omega
  have v25r : -3 ≤ 2*(-o - y + P + d1) := by linarith only [(add_le_add (add_le_add u22 u8) u2)]
  have v25 : -1 ≤ -o - y + P + d1 := by clear * - v25r; omega
  have v37r : 4 ≤ 3*(h - P - d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 2)) v25))]
  have v37 : 2 ≤ h - P - d1 - d2 := by clear * - v37r; omega
  have u14 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u20 : 0 ≤ 2*i - loss := by clear * - h11; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u13 : 0 ≤ i := by clear * - h6; omega
  have v26r : -71 ≤ 40*(-17*i + 22*c - o - a - y - 4*k - 2*P - 2*C + 4*loss - d0) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 20)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 39)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 7))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 37)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 32)))) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 12))))]
  have v26 : -1 ≤ -17*i + 22*c - o - a - y - 4*k - 2*P - 2*C + 4*loss - d0 := by clear * - v26r; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u3 : 0 ≤ m := by clear * - h2; omega
  have v38r : -5 ≤ 6*(c - a + P - 2*d1 - 2*d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 10))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2))) (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 9))))]
  have v38 : 0 ≤ c - a + P - 2*d1 - 2*d2 := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add u0 u8) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 4))) (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 5)) v37))) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 2)))]


theorem discriminant_five_case_6415_55 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : 0 ≤ y)
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2+(P-o/2)/2 ≤ C)
    (h4 : (o+y)/2 ≤ P)
    (h5 : 0 ≤ i)
    (h6 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h7 : c = 1)
    (h8 : a = 1)
    (h9 : 2 ≤ h)
    (h10 : m ≤ o+2*g)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : (o+y)%2 = 0) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  let d3 : ℤ := (o + y) / 2
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u4 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u10 : 0 ≤ C - d1 - d2 := by clear * - h3; omega
  have u12 : 0 ≤ -o - y + 2*d3 := by clear * - h12; omega
  have u13 : 0 ≤ P - d3 := by clear * - h4; omega
  have u14 : 0 ≤ i := by clear * - h5; omega
  have u15 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h6; omega
  have u16 : -1 ≤ -c := by clear * - h7; omega
  have u19 : 1 ≤ a := by clear * - h8; omega
  have u21 : 0 ≤ o + 2*g - m := by clear * - h10; omega
  have u22 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u8 : 0 ≤ P - d1 - 2*d2 := by clear * - ; omega
  have u7 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u18 : -1 ≤ -a := by clear * - h8; omega
  have u2 : 0 ≤ y := by clear * - h1; omega
  have u20 : 2 ≤ h := by clear * - h9; omega
  have u17 : 1 ≤ c := by clear * - h7; omega
  have v27r : 2 ≤ 5*(-17*i + 23*c - o - g - a + m - 4*k - 3*P - 2*C + 4*loss - d0 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 36)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20))) (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 28))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 37)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 18)))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 28)))))]
  have v27 : 1 ≤ -17*i + 23*c - o - g - a + m - 4*k - 3*P - 2*C + 4*loss - d0 - d2 := by clear * - v27r; omega
  have u1 : 0 ≤ -2*o + a + h - y := by clear * - h0; omega
  have u6 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have v24r : -3 ≤ 4*(-a + y + d1) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 2))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3)))) u20)]
  have v24 : 0 ≤ -a + y + d1 := by clear * - v24r; omega
  have v30r : 1 ≤ 18*(c - 2*o - g + h - y + m - d0 - 2*d1 - d2 + d3) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 4))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 8)) u20) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 7)) (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 2)))) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 4))))]
  have v30 : 1 ≤ c - 2*o - g + h - y + m - d0 - 2*d1 - d2 + d3 := by clear * - v30r; omega
  have u9 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have v31r : 13 ≤ 12*(-a + h + P - d1 - d2) := by linarith only [(add_le_add (add_le_add (add_le_add u1 (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 5)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 6))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 9)))))]
  have v31 : 2 ≤ -a + h + P - d1 - d2 := by clear * - v31r; omega
  have v34r : -2 ≤ 3*(c - 3*o - g + h - y + m - d0 + d1 + d2) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left v27 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 93)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 44)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 69)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 48))) (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left v31 (by decide : (0 : ℤ) ≤ 6))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 22)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 96))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left v24 (by decide : (0 : ℤ) ≤ 42)))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 34)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 22)))))]
  have v34 : 0 ≤ c - 3*o - g + h - y + m - d0 + d1 + d2 := by clear * - v34r; omega
  have u11 : 0 ≤ o + y - 2*d3 := by clear * - ; omega
  have v38r : 3 ≤ 2*(2*o + g + y - m + d0 - d3) := by linarith only [(add_le_add (add_le_add (add_le_add u11 u0) (add_le_add u21 u4)) (add_le_add u20 u19))]
  have v38 : 2 ≤ 2*o + g + y - m + d0 - d3 := by clear * - v38r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 11)) (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 15))) (add_le_add (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 14)) (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 8)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 11))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 5)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 2))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 32)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 15)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 14)))) (add_le_add (add_le_add v27 v30) (add_le_add (mul_le_mul_of_nonneg_left v34 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left v38 (by decide : (0 : ℤ) ≤ 10))))))]


theorem discriminant_five_case_6415_56 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : 0 ≤ g)
    (h1 : a+h = 2*o+y)
    (h2 : 0 ≤ y)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : o/2+(P-o/2)/2 ≤ C)
    (h5 : 0 ≤ i)
    (h6 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h7 : c = 1)
    (h8 : a = 1)
    (h9 : 2 ≤ h)
    (h10 : loss ≤ 2*m-(o+2*g)+2*i)
    (h11 : 2*P = o+y-1)
    (h12 : k ≤ o+2*g-loss) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ g := by clear * - h0; omega
  have u1 : 0 ≤ 2*o - a - h + y := by clear * - h1; omega
  have u3 : 0 ≤ y := by clear * - h2; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u8 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u10 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u11 : 0 ≤ C - d1 - d2 := by clear * - h4; omega
  have u12 : 0 ≤ i := by clear * - h5; omega
  have u13 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h6; omega
  have u14 : -1 ≤ -c := by clear * - h7; omega
  have u17 : 1 ≤ a := by clear * - h8; omega
  have u18 : 2 ≤ h := by clear * - h9; omega
  have u19 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h10; omega
  have u21 : -1 ≤ -o - y + 2*P := by clear * - h11; omega
  have u22 : 0 ≤ o + 2*g - k - loss := by clear * - h12; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 40)) (mul_le_mul_of_nonneg_left u1 (by decide : (0 : ℤ) ≤ 31))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 80)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 80)) (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 9))) (add_le_add (mul_le_mul_of_nonneg_left u10 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 36))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 12))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 4)) (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 31)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 31)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 40))) (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 33)) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20))))))]


theorem discriminant_five_case_6415_57 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : y ≤ 1)
    (h2 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h3 : o/2 ≤ P)
    (h4 : o/2 ≤ Q)
    (h5 : o/2+(Q-o/2)/2 ≤ C)
    (h6 : 0 ≤ i)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 1)
    (h9 : a = 1)
    (h10 : 2 ≤ h)
    (h11 : m ≤ o+2*g)
    (h12 : loss ≤ 2*m-(o+2*g)+2*i)
    (h13 : 2*P = o+y-1) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (Q - o / 2) / 2
  have u4 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u5 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h2; omega
  have u8 : 0 ≤ P - d1 := by clear * - h3; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u13 : 0 ≤ i := by clear * - h6; omega
  have u15 : -1 ≤ -c := by clear * - h8; omega
  have u18 : 1 ≤ a := by clear * - h9; omega
  have u20 : 0 ≤ o + 2*g - m := by clear * - h11; omega
  have u21 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h12; omega
  have u23 : -1 ≤ -o - y + 2*P := by clear * - h13; omega
  have u11 : -1 ≤ -Q + d1 + 2*d2 := by clear * - ; omega
  have u9 : 0 ≤ Q - d1 := by clear * - h4; omega
  have v26r : -1 ≤ 2*(d2) := by linarith only [(add_le_add u11 u9)]
  have v26 : 0 ≤ d2 := by clear * - v26r; omega
  have u22 : 1 ≤ o + y - 2*P := by clear * - h13; omega
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u19 : 2 ≤ h := by clear * - h10; omega
  have u6 : 0 ≤ o - 2*d1 := by clear * - ; omega
  have u2 : -1 ≤ -y := by clear * - h1; omega
  have v25r : 1 ≤ 2*(o - d1) := by linarith only [(add_le_add (add_le_add (add_le_add u0 (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 2))) (add_le_add u18 u2)) u19)]
  have v25 : 1 ≤ o - d1 := by clear * - v25r; omega
  have u17 : -1 ≤ -a := by clear * - h9; omega
  have u7 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have v30r : -1 ≤ 2*(-P + d1) := by linarith only [(add_le_add (add_le_add u22 u7) u2)]
  have v30 : 0 ≤ -P + d1 := by clear * - v30r; omega
  have v35r : 4 ≤ 3*(2*o - a + y - 2*P) := by linarith only [(add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 2)) u0) (add_le_add u19 (mul_le_mul_of_nonneg_left v25 (by decide : (0 : ℤ) ≤ 2)))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left v30 (by decide : (0 : ℤ) ≤ 2))))]
  have v35 : 2 ≤ 2*o - a + y - 2*P := by clear * - v35r; omega
  have v39r : 1 ≤ 2*(o - a + y - 2*P + d1) := by linarith only [(add_le_add (add_le_add v35 u7) (add_le_add u17 u22))]
  have v39 : 1 ≤ o - a + y - 2*P + d1 := by clear * - v39r; omega
  have u14 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u16 : 1 ≤ c := by clear * - h8; omega
  have v40r : 5 ≤ 4*(-17*i + 23*c - g - a + y + m - 4*k - 5*P - 2*C + 4*loss - d0) := by linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 18)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 10))) (add_le_add (mul_le_mul_of_nonneg_left v35 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 10)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u17 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 17)) (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 12)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 14)))))]
  have v40 : 2 ≤ -17*i + 23*c - g - a + y + m - 4*k - 5*P - 2*C + 4*loss - d0 := by clear * - v40r; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u4 (by decide : (0 : ℤ) ≤ 9)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 8))) (add_le_add (mul_le_mul_of_nonneg_left u8 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 4)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 2)) (mul_le_mul_of_nonneg_left u15 (by decide : (0 : ℤ) ≤ 14))) (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 13)) (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 9))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u23 (by decide : (0 : ℤ) ≤ 13))) (add_le_add (mul_le_mul_of_nonneg_left v26 (by decide : (0 : ℤ) ≤ 4)) v35)) (add_le_add (mul_le_mul_of_nonneg_left v39 (by decide : (0 : ℤ) ≤ 10)) (mul_le_mul_of_nonneg_left v40 (by decide : (0 : ℤ) ≤ 2)))))]


theorem discriminant_five_case_6415_58 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : y ≤ 1)
    (h2 : 0 ≤ m)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : 0 ≤ P)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : 0 ≤ i)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 1)
    (h9 : a = 1)
    (h10 : 2 ≤ h)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : k ≤ o+2*g-loss) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u2 : -1 ≤ -y := by clear * - h1; omega
  have u3 : 0 ≤ m := by clear * - h2; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u7 : 0 ≤ P := by clear * - h4; omega
  have u9 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u13 : 0 ≤ i := by clear * - h6; omega
  have u14 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u16 : 1 ≤ c := by clear * - h8; omega
  have u18 : 1 ≤ a := by clear * - h9; omega
  have u19 : 2 ≤ h := by clear * - h10; omega
  have u20 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u21 : 0 ≤ o + 2*g - k - loss := by clear * - h12; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20))))))]


theorem discriminant_five_case_6415_59 (node i c o g a h y m k P Q C loss R : ℤ)
    (h0 : a+h = 2*o+y)
    (h1 : y ≤ 1)
    (h2 : 0 ≤ m)
    (h3 : 2*((m+1)/2)-2*i+4*c ≤ k)
    (h4 : 0 ≤ P)
    (h5 : o/2+(P-o/2)/2 ≤ C)
    (h6 : 0 ≤ i)
    (h7 : 5*loss > 5*k+4*P+3*C+22*i-27*c)
    (h8 : c = 1)
    (h9 : a = 1)
    (h10 : 2 ≤ h)
    (h11 : loss ≤ 2*m-(o+2*g)+2*i)
    (h12 : k ≤ 2*a+4*R)
    (h13 : 2*a+4*R ≤ o+2*g-loss) : False := by
  let d0 : ℤ := (m + 1) / 2
  let d1 : ℤ := (o) / 2
  let d2 : ℤ := (P - o / 2) / 2
  have u0 : 0 ≤ 2*o - a - h + y := by clear * - h0; omega
  have u2 : -1 ≤ -y := by clear * - h1; omega
  have u3 : 0 ≤ m := by clear * - h2; omega
  have u5 : 0 ≤ -m + 2*d0 := by clear * - ; omega
  have u6 : 0 ≤ 2*i - 4*c + k - 2*d0 := by clear * - h3; omega
  have u7 : 0 ≤ P := by clear * - h4; omega
  have u9 : -1 ≤ -o + 2*d1 := by clear * - ; omega
  have u11 : -1 ≤ -P + d1 + 2*d2 := by clear * - ; omega
  have u12 : 0 ≤ C - d1 - d2 := by clear * - h5; omega
  have u13 : 0 ≤ i := by clear * - h6; omega
  have u14 : 1 ≤ -22*i + 27*c - 5*k - 4*P - 3*C + 5*loss := by clear * - h7; omega
  have u16 : 1 ≤ c := by clear * - h8; omega
  have u18 : 1 ≤ a := by clear * - h9; omega
  have u19 : 2 ≤ h := by clear * - h10; omega
  have u20 : 0 ≤ 2*i - o - 2*g + 2*m - loss := by clear * - h11; omega
  have u21 : 0 ≤ 2*a - k + 4*R := by clear * - h12; omega
  have u22 : 0 ≤ o + 2*g - 2*a - loss - 4*R := by clear * - h13; omega
  linarith only [(add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u0 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u2 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u3 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u5 (by decide : (0 : ℤ) ≤ 60)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u6 (by decide : (0 : ℤ) ≤ 60)) (mul_le_mul_of_nonneg_left u7 (by decide : (0 : ℤ) ≤ 44))) (add_le_add (mul_le_mul_of_nonneg_left u9 (by decide : (0 : ℤ) ≤ 6)) (mul_le_mul_of_nonneg_left u11 (by decide : (0 : ℤ) ≤ 12))))) (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u12 (by decide : (0 : ℤ) ≤ 24)) (mul_le_mul_of_nonneg_left u13 (by decide : (0 : ℤ) ≤ 16))) (add_le_add (mul_le_mul_of_nonneg_left u14 (by decide : (0 : ℤ) ≤ 8)) (mul_le_mul_of_nonneg_left u16 (by decide : (0 : ℤ) ≤ 24)))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left u18 (by decide : (0 : ℤ) ≤ 3)) (mul_le_mul_of_nonneg_left u19 (by decide : (0 : ℤ) ≤ 3))) (add_le_add (mul_le_mul_of_nonneg_left u20 (by decide : (0 : ℤ) ≤ 20)) (mul_le_mul_of_nonneg_left u21 (by decide : (0 : ℤ) ≤ 20)))))) (mul_le_mul_of_nonneg_left u22 (by decide : (0 : ℤ) ≤ 20)))]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
