import ProximityPrize.SubmissionLower.RayTailA
import ProximityPrize.SubmissionLower.RayTailB
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
private theorem rf_dvd3 (a : ℕ) : 6 ∣ a * (a + 1) * (a + 2) := by
  have h : 6 ∣ a.ascFactorial 3 := Nat.factorial_dvd_ascFactorial a 3
  rwa [show a.ascFactorial 3 = a * (a + 1) * (a + 2) by simp [Nat.ascFactorial]; ring] at h

private theorem rf_dvd4 (a : ℕ) : 24 ∣ a * (a + 1) * (a + 2) * (a + 3) := by
  have h : 24 ∣ a.ascFactorial 4 := Nat.factorial_dvd_ascFactorial a 4
  rwa [show a.ascFactorial 4 = a * (a + 1) * (a + 2) * (a + 3) by simp [Nat.ascFactorial]; ring] at h

private theorem rf_dvd5 (a : ℕ) : 120 ∣ a * (a + 1) * (a + 2) * (a + 3) * (a + 4) := by
  have h : 120 ∣ a.ascFactorial 5 := Nat.factorial_dvd_ascFactorial a 5
  rwa [show a.ascFactorial 5 = a * (a + 1) * (a + 2) * (a + 3) * (a + 4) by simp [Nat.ascFactorial]; ring] at h

private theorem rf_step {D a c rest : ℕ} (h : D ∣ a) :
    D * (a / D * c + rest) = a * c + D * rest := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' h]

private theorem rf_finish {g rD num rhs : ℕ} (hg : 0 < g) (hr : 0 < rD)
    (h : g * rD * rhs = g * num) : Nat.div num rD = rhs := by
  have h1 : rD * rhs = num := Nat.eq_of_mul_eq_mul_left hg (by rwa [← Nat.mul_assoc])
  change num / rD = rhs
  rw [← h1, Nat.mul_div_cancel_left _ hr]

private theorem rf_finish1 {g num rhs : ℕ} (hg : 0 < g)
    (h : g * rhs = g * num) : num = rhs :=
  (Nat.eq_of_mul_eq_mul_left hg h).symm

private theorem rf_ble_B (q : ℕ) : Nat.ble 6 (q + 6) = true :=
  Nat.ble_eq.mpr (by omega)

private theorem rf_sub_B (q : ℕ) : Nat.sub (q + 6) 6 = q := by
  change (q + 6) - 6 = q; omega

private theorem rf_add_def (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem rf_mul_def (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem rf_sub_def (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem rf_div_def (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem rf_mod_def (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem rf_s3_2 (q c rest : ℕ) : 6 * ((q + 2) * (q + 3) * (q + 4) / 6 * c + rest) = (q + 2) * (q + 3) * (q + 4) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 2))
private theorem rf_s3_3 (q c rest : ℕ) : 6 * ((q + 3) * (q + 4) * (q + 5) / 6 * c + rest) = (q + 3) * (q + 4) * (q + 5) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 3))
private theorem rf_s3_4 (q c rest : ℕ) : 6 * ((q + 4) * (q + 5) * (q + 6) / 6 * c + rest) = (q + 4) * (q + 5) * (q + 6) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 4))
private theorem rf_s3_5 (q c rest : ℕ) : 6 * ((q + 5) * (q + 6) * (q + 7) / 6 * c + rest) = (q + 5) * (q + 6) * (q + 7) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 5))
private theorem rf_s3_6 (q c rest : ℕ) : 6 * ((q + 6) * (q + 7) * (q + 8) / 6 * c + rest) = (q + 6) * (q + 7) * (q + 8) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 6))
private theorem rf_s3_7 (q c rest : ℕ) : 6 * ((q + 7) * (q + 8) * (q + 9) / 6 * c + rest) = (q + 7) * (q + 8) * (q + 9) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 7))
private theorem rf_u3 (c0 c1 c2 c3 c4 c5 g rD a0 a1 a2 a3 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 6)
    (h0 : 504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5 = g * a0)
    (h1 : 191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5 = g * a1)
    (h2 : 24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5 = g * a2)
    (h3 : c0 + c1 + c2 + c3 + c4 + c5 = g * a3)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (a3) q)) q)) q)) rD = (chooseFast 3 (q + 6) * c0 + (chooseFast 3 (q + 5) * c1 + (chooseFast 3 (q + 4) * c2 + (chooseFast 3 (q + 3) * c3 + (chooseFast 3 (q + 2) * c4 + (chooseFast 3 (q + 1) * c5 + 0)))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s3_2, rf_s3_3, rf_s3_4, rf_s3_5, rf_s3_6, rf_s3_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5) + (191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5) * q + (24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5) * q ^ 2 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 3 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 := by rw [h0, h1, h2, h3]
       _ = _ := by ring

private theorem rf_u3_1 (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 q : ℕ)
    (h0 : 504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5 = 6 * a0)
    (h1 : 191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5 = 6 * a1)
    (h2 : 24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5 = 6 * a2)
    (h3 : c0 + c1 + c2 + c3 + c4 + c5 = 6 * a3)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (a3) q)) q)) q) = (chooseFast 3 (q + 6) * c0 + (chooseFast 3 (q + 5) * c1 + (chooseFast 3 (q + 4) * c2 + (chooseFast 3 (q + 3) * c3 + (chooseFast 3 (q + 2) * c4 + (chooseFast 3 (q + 1) * c5 + 0)))))) := by
  apply rf_finish1 (g := 6) (Nat.succ_pos 5)
  dsimp only [chooseFast]
  simp only [rf_s3_2, rf_s3_3, rf_s3_4, rf_s3_5, rf_s3_6, rf_s3_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5) + (191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5) * q + (24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5) * q ^ 2 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 3 := by ring
       _ = (6 * a0) + (6 * a1) * q + (6 * a2) * q ^ 2 + (6 * a3) * q ^ 3 := by rw [h0, h1, h2, h3]
       _ = _ := by ring

private theorem rf_s4_2 (q c rest : ℕ) : 24 * ((q + 2) * (q + 3) * (q + 4) * (q + 5) / 24 * c + rest) = (q + 2) * (q + 3) * (q + 4) * (q + 5) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 2))
private theorem rf_s4_3 (q c rest : ℕ) : 24 * ((q + 3) * (q + 4) * (q + 5) * (q + 6) / 24 * c + rest) = (q + 3) * (q + 4) * (q + 5) * (q + 6) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 3))
private theorem rf_s4_4 (q c rest : ℕ) : 24 * ((q + 4) * (q + 5) * (q + 6) * (q + 7) / 24 * c + rest) = (q + 4) * (q + 5) * (q + 6) * (q + 7) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 4))
private theorem rf_s4_5 (q c rest : ℕ) : 24 * ((q + 5) * (q + 6) * (q + 7) * (q + 8) / 24 * c + rest) = (q + 5) * (q + 6) * (q + 7) * (q + 8) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 5))
private theorem rf_s4_6 (q c rest : ℕ) : 24 * ((q + 6) * (q + 7) * (q + 8) * (q + 9) / 24 * c + rest) = (q + 6) * (q + 7) * (q + 8) * (q + 9) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 6))
private theorem rf_s4_7 (q c rest : ℕ) : 24 * ((q + 7) * (q + 8) * (q + 9) * (q + 10) / 24 * c + rest) = (q + 7) * (q + 8) * (q + 9) * (q + 10) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 7))
private theorem rf_u4 (c0 c1 c2 c3 c4 c5 g rD a0 a1 a2 a3 a4 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 24)
    (h0 : 5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5 = g * a0)
    (h1 : 2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5 = g * a1)
    (h2 : 431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5 = g * a2)
    (h3 : 34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5 = g * a3)
    (h4 : c0 + c1 + c2 + c3 + c4 + c5 = g * a4)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (a4) q)) q)) q)) q)) rD = (chooseFast 4 (q + 6) * c0 + (chooseFast 4 (q + 5) * c1 + (chooseFast 4 (q + 4) * c2 + (chooseFast 4 (q + 3) * c3 + (chooseFast 4 (q + 2) * c4 + (chooseFast 4 (q + 1) * c5 + 0)))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s4_2, rf_s4_3, rf_s4_4, rf_s4_5, rf_s4_6, rf_s4_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5) + (2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5) * q + (431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5) * q ^ 2 + (34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5) * q ^ 3 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 4 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 + (g * a4) * q ^ 4 := by rw [h0, h1, h2, h3, h4]
       _ = _ := by ring

private theorem rf_u4_1 (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 q : ℕ)
    (h0 : 5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5 = 24 * a0)
    (h1 : 2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5 = 24 * a1)
    (h2 : 431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5 = 24 * a2)
    (h3 : 34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5 = 24 * a3)
    (h4 : c0 + c1 + c2 + c3 + c4 + c5 = 24 * a4)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (a4) q)) q)) q)) q) = (chooseFast 4 (q + 6) * c0 + (chooseFast 4 (q + 5) * c1 + (chooseFast 4 (q + 4) * c2 + (chooseFast 4 (q + 3) * c3 + (chooseFast 4 (q + 2) * c4 + (chooseFast 4 (q + 1) * c5 + 0)))))) := by
  apply rf_finish1 (g := 24) (Nat.succ_pos 23)
  dsimp only [chooseFast]
  simp only [rf_s4_2, rf_s4_3, rf_s4_4, rf_s4_5, rf_s4_6, rf_s4_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5) + (2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5) * q + (431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5) * q ^ 2 + (34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5) * q ^ 3 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 4 := by ring
       _ = (24 * a0) + (24 * a1) * q + (24 * a2) * q ^ 2 + (24 * a3) * q ^ 3 + (24 * a4) * q ^ 4 := by rw [h0, h1, h2, h3, h4]
       _ = _ := by ring

private theorem rf_s5_2 (q c rest : ℕ) : 120 * ((q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) / 120 * c + rest) = (q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 2))
private theorem rf_s5_3 (q c rest : ℕ) : 120 * ((q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) / 120 * c + rest) = (q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 3))
private theorem rf_s5_4 (q c rest : ℕ) : 120 * ((q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8) / 120 * c + rest) = (q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 4))
private theorem rf_s5_5 (q c rest : ℕ) : 120 * ((q + 5) * (q + 6) * (q + 7) * (q + 8) * (q + 9) / 120 * c + rest) = (q + 5) * (q + 6) * (q + 7) * (q + 8) * (q + 9) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 5))
private theorem rf_s5_6 (q c rest : ℕ) : 120 * ((q + 6) * (q + 7) * (q + 8) * (q + 9) * (q + 10) / 120 * c + rest) = (q + 6) * (q + 7) * (q + 8) * (q + 9) * (q + 10) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 6))
private theorem rf_s5_7 (q c rest : ℕ) : 120 * ((q + 7) * (q + 8) * (q + 9) * (q + 10) * (q + 11) / 120 * c + rest) = (q + 7) * (q + 8) * (q + 9) * (q + 10) * (q + 11) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 7))
private theorem rf_u5 (c0 c1 c2 c3 c4 c5 g rD a0 a1 a2 a3 a4 a5 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 120)
    (h0 : 55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5 = g * a0)
    (h1 : 31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5 = g * a1)
    (h2 : 7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5 = g * a2)
    (h3 : 805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5 = g * a3)
    (h4 : 45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5 = g * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 = g * a5)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q)) rD = (chooseFast 5 (q + 6) * c0 + (chooseFast 5 (q + 5) * c1 + (chooseFast 5 (q + 4) * c2 + (chooseFast 5 (q + 3) * c3 + (chooseFast 5 (q + 2) * c4 + (chooseFast 5 (q + 1) * c5 + 0)))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5) + (31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5) * q + (7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5) * q ^ 2 + (805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5) * q ^ 3 + (45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 5 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 + (g * a4) * q ^ 4 + (g * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring

private theorem rf_u5_1 (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 q : ℕ)
    (h0 : 55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5 = 120 * a0)
    (h1 : 31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5 = 120 * a1)
    (h2 : 7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5 = 120 * a2)
    (h3 : 805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5 = 120 * a3)
    (h4 : 45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5 = 120 * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 = 120 * a5)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q) = (chooseFast 5 (q + 6) * c0 + (chooseFast 5 (q + 5) * c1 + (chooseFast 5 (q + 4) * c2 + (chooseFast 5 (q + 3) * c3 + (chooseFast 5 (q + 2) * c4 + (chooseFast 5 (q + 1) * c5 + 0)))))) := by
  apply rf_finish1 (g := 120) (Nat.succ_pos 119)
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5) + (31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5) * q + (7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5) * q ^ 2 + (805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5) * q ^ 3 + (45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 5 := by ring
       _ = (120 * a0) + (120 * a1) * q + (120 * a2) * q ^ 2 + (120 * a3) * q ^ 3 + (120 * a4) * q ^ 4 + (120 * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring


private def tabMain0x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain0x0F_eq (n i : ℕ) : (tabMain0x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain0x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain0x1F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 3, Nat.div (Nat.add 453768 (Nat.mul (Nat.add 263729 (Nat.mul (Nat.add 57332 (Nat.mul (Nat.add 5524 (Nat.mul (199) q)) q)) q)) q)) 3)
    | 1 => (Nat.div (Nat.add 10920 (Nat.mul (Nat.add 8294 (Nat.mul (Nat.add 2327 (Nat.mul (Nat.add 286 (Nat.mul (13) q)) q)) q)) q)) 12, Nat.div (Nat.add 2004240 (Nat.mul (Nat.add 1138682 (Nat.mul (Nat.add 242075 (Nat.mul (Nat.add 22822 (Nat.mul (805) q)) q)) q)) q)) 12)
    | 2 => (Nat.div (Nat.add 4200 (Nat.mul (Nat.add 3190 (Nat.mul (Nat.add 895 (Nat.mul (Nat.add 110 (Nat.mul (5) q)) q)) q)) q)) 4, Nat.div (Nat.add 733712 (Nat.mul (Nat.add 407258 (Nat.mul (Nat.add 84611 (Nat.mul (Nat.add 7798 (Nat.mul (269) q)) q)) q)) q)) 4)
    | 3 => (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q), Nat.add 200648 (Nat.mul (Nat.add 108793 (Nat.mul (Nat.add 22080 (Nat.mul (Nat.add 1988 (Nat.mul (67) q)) q)) q)) q))
    | 4 => (Nat.div (Nat.add 1680 (Nat.mul (Nat.add 1276 (Nat.mul (Nat.add 358 (Nat.mul (Nat.add 44 (Nat.mul (2) q)) q)) q)) q)) 3, Nat.div (Nat.add 657048 (Nat.mul (Nat.add 348139 (Nat.mul (Nat.add 69043 (Nat.mul (Nat.add 6074 (Nat.mul (200) q)) q)) q)) q)) 3)
    | 5 => (Nat.div (Nat.add 4200 (Nat.mul (Nat.add 3190 (Nat.mul (Nat.add 895 (Nat.mul (Nat.add 110 (Nat.mul (5) q)) q)) q)) q)) 12, Nat.div (Nat.add 2864400 (Nat.mul (Nat.add 1484218 (Nat.mul (Nat.add 287827 (Nat.mul (Nat.add 24758 (Nat.mul (797) q)) q)) q)) q)) 12)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 22) | 1 => (0, 766) | 2 => (0, 4524) | 3 => (8, 15180) | 4 => (40, 38210) | 5 => (120, 80682) | _ => (0, 0)
    | 1 => match n with | 0 => (0, 48) | 1 => (0, 1090) | 2 => (0, 5682) | 3 => (26, 17990) | 4 => (130, 43790) | 5 => (390, 90468) | _ => (0, 0)
    | 2 => match n with | 0 => (0, 104) | 1 => (0, 1518) | 2 => (0, 7062) | 3 => (30, 21170) | 4 => (150, 49890) | 5 => (450, 100884) | _ => (0, 0)
    | 3 => match n with | 0 => (0, 194) | 1 => (0, 2058) | 2 => (0, 8676) | 3 => (24, 24740) | 4 => (120, 56550) | 5 => (360, 112014) | _ => (0, 0)
    | 4 => match n with | 0 => (0, 326) | 1 => (0, 2726) | 2 => (0, 10548) | 3 => (16, 28740) | 4 => (80, 63850) | 5 => (240, 124026) | _ => (0, 0)
    | 5 => match n with | 0 => (0, 504) | 1 => (0, 3530) | 2 => (0, 12690) | 3 => (10, 33190) | 4 => (50, 71830) | 5 => (150, 137004) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain0x1F_eq (n i : ℕ) : tabMain0x1F n i = toneAt 4 n [[(0, 22), (0, 656), (0, 914), (8, 0)], [(0, 48), (0, 850), (0, 712), (26, 0)], [(0, 104), (0, 998), (0, 512), (30, 0)], [(0, 194), (0, 1088), (0, 326), (24, 0)], [(0, 326), (0, 1096), (0, 178), (16, 0)], [(0, 504), (0, 1010), (0, 80), (10, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain0x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u4 0 0 0 8 0 0 8 3 840 638 179 22 1 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 22 656 914 0 0 0 8 3 453768 263729 57332 5524 199 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 26 0 0 2 12 10920 8294 2327 286 13 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 48 850 712 0 0 0 2 12 2004240 1138682 242075 22822 805 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 30 0 0 6 4 4200 3190 895 110 5 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl) (rf_u4 104 998 512 0 0 0 6 4 733712 407258 84611 7798 269 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4_1 0 0 0 24 0 0 840 638 179 22 1 q rfl rfl rfl rfl rfl) (rf_u4_1 194 1088 326 0 0 0 200648 108793 22080 1988 67 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 16 0 0 8 3 1680 1276 358 44 2 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 326 1096 178 0 0 0 8 3 657048 348139 69043 6074 200 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 10 0 0 2 12 4200 3190 895 110 5 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 504 1010 80 0 0 0 2 12 2864400 1484218 287827 24758 797 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain0x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 33547920 (Nat.mul (Nat.add 24914998 (Nat.mul (Nat.add 7397355 (Nat.mul (Nat.add 1097540 (Nat.mul (Nat.add 81375 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 37906260 (Nat.mul (Nat.add 27472418 (Nat.mul (Nat.add 7959705 (Nat.mul (Nat.add 1152460 (Nat.mul (Nat.add 83385 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 42713580 (Nat.mul (Nat.add 30223828 (Nat.mul (Nat.add 8549985 (Nat.mul (Nat.add 1208720 (Nat.mul (Nat.add 85395 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 47993400 (Nat.mul (Nat.add 33175948 (Nat.mul (Nat.add 9168675 (Nat.mul (Nat.add 1266320 (Nat.mul (Nat.add 87405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 53785620 (Nat.mul (Nat.add 36339938 (Nat.mul (Nat.add 9816555 (Nat.mul (Nat.add 1325260 (Nat.mul (Nat.add 89415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 60115440 (Nat.mul (Nat.add 39722758 (Nat.mul (Nat.add 10494105 (Nat.mul (Nat.add 1385540 (Nat.mul (Nat.add 91425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 6 | 1 => 603 | 2 => 6086 | 3 => 29180 | 4 => 95864 | 5 => 250195 | _ => 0
    | 1 => match n with | 0 => 17 | 1 => 957 | 2 => 8185 | 3 => 36300 | 4 => 113959 | 5 => 288701 | _ => 0
    | 2 => match n with | 0 => 46 | 1 => 1474 | 2 => 10853 | 3 => 44790 | 4 => 134754 | 5 => 331900 | _ => 0
    | 3 => match n with | 0 => 101 | 1 => 2186 | 2 => 14162 | 3 => 54778 | 4 => 158449 | 5 => 380080 | _ => 0
    | 4 => match n with | 0 => 199 | 1 => 3153 | 2 => 18241 | 3 => 66488 | 4 => 185389 | 5 => 433733 | _ => 0
    | 5 => match n with | 0 => 352 | 1 => 4415 | 2 => 23174 | 3 => 80064 | 4 => 215794 | 5 => 493171 | _ => 0
    | _ => 0

private theorem tabMain0x2F_eq (n i : ℕ) : (tabMain0x2F n i, 0) = toneAt 5 n [[(6, 0), (567, 0), (2558, 0), (1589, 0), (104, 0)], [(17, 0), (855, 0), (2698, 0), (1205, 0), (49, 0)], [(46, 0), (1198, 0), (2699, 0), (862, 0), (19, 0)], [(101, 0), (1580, 0), (2561, 0), (576, 0), (6, 0)], [(199, 0), (1959, 0), (2308, 0), (357, 0), (1, 0)], [(352, 0), (2303, 0), (1964, 0), (205, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain0x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 6 567 2558 1589 104 0 2 60 33547920 24914998 7397355 1097540 81375 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 17 855 2698 1205 49 0 2 60 37906260 27472418 7959705 1152460 83385 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 46 1198 2699 862 19 0 2 60 42713580 30223828 8549985 1208720 85395 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 101 1580 2561 576 6 0 2 60 47993400 33175948 9168675 1266320 87405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 199 1959 2308 357 1 0 2 60 53785620 36339938 9816555 1325260 89415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 352 2303 1964 205 0 0 2 60 60115440 39722758 10494105 1385540 91425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain0x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 5880 (Nat.mul (Nat.add 3542 (Nat.mul (Nat.add 799 (Nat.mul (Nat.add 80 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 7154 (Nat.mul (Nat.add 4102 (Nat.mul (Nat.add 881 (Nat.mul (Nat.add 84 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 8624 (Nat.mul (Nat.add 4718 (Nat.mul (Nat.add 967 (Nat.mul (Nat.add 88 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 20 | 2 => 144 | 3 => 528 | 4 => 1400 | 5 => 3060 | _ => 0
    | 1 => match n with | 0 => 2 | 1 => 44 | 2 => 234 | 3 => 752 | 4 => 1850 | 5 => 3852 | _ => 0
    | 2 => match n with | 0 => 8 | 1 => 84 | 2 => 360 | 3 => 1040 | 4 => 2400 | 5 => 4788 | _ => 0
    | _ => 0

private theorem tabMain0x3F_eq (n i : ℕ) : (0, tabMain0x3F n i) = toneAt 4 n [[(0, 0), (0, 20), (0, 44), (0, 8)], [(0, 2), (0, 34), (0, 34), (0, 2)], [(0, 8), (0, 44), (0, 20)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain0x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 20 44 8 0 0 5880 3542 799 80 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 2 34 34 2 0 0 7154 4102 881 84 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 8 44 20 0 0 0 8624 4718 967 88 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain0x4F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (Nat.div (Nat.add 30240 (Nat.mul (Nat.add 19524 (Nat.mul (Nat.add 5000 (Nat.mul (Nat.add 635 (Nat.mul (Nat.add 40 (Nat.mul (1) q)) q)) q)) q)) q)) 30, Nat.div (Nat.add 460740 (Nat.mul (Nat.add 369998 (Nat.mul (Nat.add 118270 (Nat.mul (Nat.add 18815 (Nat.mul (Nat.add 1490 (Nat.mul (47) q)) q)) q)) q)) q)) 60)
    | 1 => (Nat.div (Nat.add 55440 (Nat.mul (Nat.add 31594 (Nat.mul (Nat.add 7155 (Nat.mul (Nat.add 805 (Nat.mul (Nat.add 45 (Nat.mul (1) q)) q)) q)) q)) q)) 120, Nat.div (Nat.add 1101240 (Nat.mul (Nat.add 849774 (Nat.mul (Nat.add 260685 (Nat.mul (Nat.add 39755 (Nat.mul (Nat.add 3015 (Nat.mul (91) q)) q)) q)) q)) q)) 120)
    | 2 => (Nat.div (Nat.add 55440 (Nat.mul (Nat.add 31594 (Nat.mul (Nat.add 7155 (Nat.mul (Nat.add 805 (Nat.mul (Nat.add 45 (Nat.mul (1) q)) q)) q)) q)) q)) 40, Nat.div (Nat.add 1513680 (Nat.mul (Nat.add 1095202 (Nat.mul (Nat.add 315945 (Nat.mul (Nat.add 45425 (Nat.mul (Nat.add 3255 (Nat.mul (93) q)) q)) q)) q)) q)) 120)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 0) | 1 => (4, 0) | 2 => (24, 37) | 3 => (84, 274) | 4 => (224, 1094) | 5 => (504, 3194) | _ => (0, 0)
    | 1 => match n with | 0 => (1, 0) | 1 => (6, 1) | 2 => (21, 62) | 3 => (56, 390) | 4 => (126, 1431) | 5 => (252, 3961) | _ => (0, 0)
    | 2 => match n with | 0 => (3, 0) | 1 => (18, 16) | 2 => (63, 157) | 3 => (168, 718) | 4 => (378, 2273) | 5 => (756, 5768) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain0x4F_eq (n i : ℕ) : tabMain0x4F n i = toneAt 5 n [[(0, 0), (4, 0), (0, 37), (0, 52), (0, 5)], [(1, 0), (0, 1), (0, 56), (0, 33), (0, 1)], [(3, 0), (0, 16), (0, 61), (0, 16)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain0x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext (rf_u5 0 4 0 0 0 0 4 30 30240 19524 5000 635 40 1 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) (rf_u5 0 0 37 52 5 0 2 60 460740 369998 118270 18815 1490 47 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u5 1 0 0 0 0 0 1 120 55440 31594 7155 805 45 1 q (Nat.succ_pos 0) (Nat.succ_pos 119) rfl rfl rfl rfl rfl rfl rfl) (rf_u5 0 1 56 33 1 0 1 120 1101240 849774 260685 39755 3015 91 q (Nat.succ_pos 0) (Nat.succ_pos 119) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u5 3 0 0 0 0 0 3 40 55440 31594 7155 805 45 1 q (Nat.succ_pos 2) (Nat.succ_pos 39) rfl rfl rfl rfl rfl rfl rfl) (rf_u5 0 16 61 16 0 0 1 120 1513680 1095202 315945 45425 3255 93 q (Nat.succ_pos 0) (Nat.succ_pos 119) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain0x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 55440 (Nat.mul (Nat.add 41226 (Nat.mul (Nat.add 12255 (Nat.mul (Nat.add 1820 (Nat.mul (Nat.add 135 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 78960 (Nat.mul (Nat.add 54806 (Nat.mul (Nat.add 15185 (Nat.mul (Nat.add 2100 (Nat.mul (Nat.add 145 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 1 | 2 => 10 | 3 => 48 | 4 => 158 | 5 => 413 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 3 | 2 => 22 | 3 => 88 | 4 => 258 | 5 => 623 | _ => 0
    | _ => 0

private theorem tabMain0x5F_eq (n i : ℕ) : (0, tabMain0x5F n i) = toneAt 5 n [[(0, 0), (0, 1), (0, 4), (0, 3)], [(0, 0), (0, 3), (0, 4), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · dsimp only [tabMain0x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|i
    · exact Prod.ext rfl (rf_u5 0 1 4 3 0 0 2 60 55440 41226 12255 1820 135 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 3 4 1 0 0 2 60 78960 54806 15185 2100 145 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain0 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain0x0F q6 r6)
  let v2 := tabMain0x2F q6 r6
  let t1 := tabMain0x1F q6 r6
  let pA := Nat.add (Nat.add v0 (Nat.mul c1 t1.1)) v2
  let nA := Nat.mul c1 t1.2
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain0x3F q3 r3)
    let t4 := tabMain0x4F q3 r3
    let pB := Nat.add pA t4.1
    let nB := Nat.add (Nat.add nA n3) t4.2
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain0x5F (Nat.div d4 2) (Nat.mod d4 2)
      (pB, Nat.add nB n5)

theorem evalMain0_eq (n m : ℕ) : evalMain0 n m = applyChannels n m mainLane0 := by
  have h0 := tabMain0x0F_eq (m / 6) (m % 6)
  have h1 := tabMain0x1F_eq (m / 6) (m % 6)
  have h2 := tabMain0x2F_eq (m / 6) (m % 6)
  have h3 := tabMain0x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain0x4F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h5 := tabMain0x5F_eq ((m - 4 * n) / 2) ((m - 4 * n) % 2)
  dsimp only [evalMain0, applyChannels, mainLane0, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

private def tabMain1x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain1x0F_eq (n i : ℕ) : (tabMain1x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain1x1F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (0, Nat.add 144144 (Nat.mul (Nat.add 84579 (Nat.mul (Nat.add 18577 (Nat.mul (Nat.add 1810 (Nat.mul (66) q)) q)) q)) q))
    | 1 => (0, Nat.add 158746 (Nat.mul (Nat.add 90921 (Nat.mul (Nat.add 19493 (Nat.mul (Nat.add 1854 (Nat.mul (66) q)) q)) q)) q))
    | 2 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 12, Nat.div (Nat.add 2094288 (Nat.mul (Nat.add 1171538 (Nat.mul (Nat.add 245351 (Nat.mul (Nat.add 22798 (Nat.mul (793) q)) q)) q)) q)) 12)
    | 3 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 3, Nat.div (Nat.add 574728 (Nat.mul (Nat.add 314273 (Nat.mul (Nat.add 64352 (Nat.mul (Nat.add 5848 (Nat.mul (199) q)) q)) q)) q)) 3)
    | 4 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 3, Nat.div (Nat.add 628824 (Nat.mul (Nat.add 336155 (Nat.mul (Nat.add 67298 (Nat.mul (Nat.add 5980 (Nat.mul (199) q)) q)) q)) q)) 3)
    | 5 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 4, Nat.div (Nat.add 915152 (Nat.mul (Nat.add 478482 (Nat.mul (Nat.add 93687 (Nat.mul (Nat.add 8142 (Nat.mul (265) q)) q)) q)) q)) 4)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 18) | 1 => (0, 674) | 2 => (0, 4116) | 3 => (0, 14076) | 4 => (0, 35870) | 5 => (0, 76398) | _ => (0, 0)
    | 1 => match n with | 0 => (0, 40) | 1 => (0, 966) | 2 => (0, 5190) | 3 => (0, 16708) | 4 => (0, 41100) | 5 => (0, 85530) | _ => (0, 0)
    | 2 => match n with | 0 => (0, 88) | 1 => (0, 1354) | 2 => (0, 6474) | 3 => (2, 19710) | 4 => (10, 46910) | 5 => (30, 95508) | _ => (0, 0)
    | 3 => match n with | 0 => (0, 166) | 1 => (0, 1846) | 2 => (0, 7980) | 3 => (8, 23100) | 4 => (40, 53330) | 5 => (120, 106386) | _ => (0, 0)
    | 4 => match n with | 0 => (0, 282) | 1 => (0, 2458) | 2 => (0, 9732) | 3 => (8, 26900) | 4 => (40, 60350) | 5 => (120, 118062) | _ => (0, 0)
    | 5 => match n with | 0 => (0, 440) | 1 => (0, 3198) | 2 => (0, 11742) | 3 => (6, 31130) | 4 => (30, 68010) | 5 => (90, 130620) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain1x1F_eq (n i : ℕ) : tabMain1x1F n i = toneAt 4 n [[(0, 18), (0, 584), (0, 926), (0, 56)], [(0, 40), (0, 766), (0, 760), (0, 18)], [(0, 88), (0, 914), (0, 584), (2, 0)], [(0, 166), (0, 1016), (0, 410), (8, 0)], [(0, 282), (0, 1048), (0, 262), (8, 0)], [(0, 440), (0, 998), (0, 152), (6, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rfl) (rf_u4_1 18 584 926 56 0 0 144144 84579 18577 1810 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 40 766 760 18 0 0 158746 90921 19493 1854 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 2 0 0 2 12 840 638 179 22 1 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 88 914 584 0 0 0 2 12 2094288 1171538 245351 22798 793 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 8 0 0 8 3 840 638 179 22 1 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 166 1016 410 0 0 0 8 3 574728 314273 64352 5848 199 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 8 0 0 8 3 840 638 179 22 1 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 282 1048 262 0 0 0 8 3 628824 336155 67298 5980 199 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 6 0 0 6 4 840 638 179 22 1 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl) (rf_u4 440 998 152 0 0 0 6 4 915152 478482 93687 8142 265 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain1x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 31539480 (Nat.mul (Nat.add 23716468 (Nat.mul (Nat.add 7129365 (Nat.mul (Nat.add 1070930 (Nat.mul (Nat.add 80385 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 35690760 (Nat.mul (Nat.add 26182358 (Nat.mul (Nat.add 7678245 (Nat.mul (Nat.add 1125190 (Nat.mul (Nat.add 82395 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 40275060 (Nat.mul (Nat.add 28837648 (Nat.mul (Nat.add 8254725 (Nat.mul (Nat.add 1180790 (Nat.mul (Nat.add 84405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 45315480 (Nat.mul (Nat.add 31688998 (Nat.mul (Nat.add 8859285 (Nat.mul (Nat.add 1237730 (Nat.mul (Nat.add 86415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 50851080 (Nat.mul (Nat.add 34747448 (Nat.mul (Nat.add 9492705 (Nat.mul (Nat.add 1296010 (Nat.mul (Nat.add 88425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 56906640 (Nat.mul (Nat.add 38019898 (Nat.mul (Nat.add 10155465 (Nat.mul (Nat.add 1355630 (Nat.mul (Nat.add 90435 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 3 | 1 => 469 | 2 => 5210 | 3 => 26072 | 4 => 87759 | 5 => 232657 | _ => 0
    | 1 => match n with | 0 => 10 | 1 => 762 | 2 => 7072 | 3 => 32594 | 4 => 104644 | 5 => 269024 | _ => 0
    | 2 => match n with | 0 => 30 | 1 => 1197 | 2 => 9455 | 3 => 40400 | 4 => 124094 | 5 => 309889 | _ => 0
    | 3 => match n with | 0 => 70 | 1 => 1804 | 2 => 12428 | 3 => 49614 | 4 => 146304 | 5 => 355534 | _ => 0
    | 4 => match n with | 0 => 145 | 1 => 2639 | 2 => 16114 | 3 => 60452 | 4 => 171609 | 5 => 406439 | _ => 0
    | 5 => match n with | 0 => 266 | 1 => 3740 | 2 => 20594 | 3 => 73054 | 4 => 200224 | 5 => 462910 | _ => 0
    | _ => 0

private theorem tabMain1x2F_eq (n i : ℕ) : (tabMain1x2F n i, 0) = toneAt 5 n [[(3, 0), (451, 0), (2441, 0), (1787, 0), (142, 0)], [(10, 0), (702, 0), (2650, 0), (1392, 0), (70, 0)], [(30, 0), (1017, 0), (2723, 0), (1025, 0), (29, 0)], [(70, 0), (1384, 0), (2654, 0), (706, 0), (10, 0)], [(145, 0), (1769, 0), (2455, 0), (453, 0), (2, 0)], [(266, 0), (2144, 0), (2144, 0), (270, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 3 451 2441 1787 142 0 2 60 31539480 23716468 7129365 1070930 80385 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 10 702 2650 1392 70 0 2 60 35690760 26182358 7678245 1125190 82395 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 30 1017 2723 1025 29 0 2 60 40275060 28837648 8254725 1180790 84405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 70 1384 2654 706 10 0 2 60 45315480 31688998 8859285 1237730 86415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 145 1769 2455 453 2 0 2 60 50851080 34747448 9492705 1296010 88425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 266 2144 2144 270 0 0 2 60 56906640 38019898 10155465 1355630 90435 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain1x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 4998 (Nat.mul (Nat.add 3143 (Nat.mul (Nat.add 739 (Nat.mul (Nat.add 77 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 6132 (Nat.mul (Nat.add 3662 (Nat.mul (Nat.add 818 (Nat.mul (Nat.add 81 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 7448 (Nat.mul (Nat.add 4235 (Nat.mul (Nat.add 901 (Nat.mul (Nat.add 85 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 8 | 2 => 90 | 3 => 384 | 4 => 1100 | 5 => 2520 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 22 | 2 => 156 | 3 => 564 | 4 => 1480 | 5 => 3210 | _ => 0
    | 2 => match n with | 0 => 2 | 1 => 48 | 2 => 252 | 3 => 800 | 4 => 1950 | 5 => 4032 | _ => 0
    | _ => 0

private theorem tabMain1x3F_eq (n i : ℕ) : (0, tabMain1x3F n i) = toneAt 4 n [[(0, 0), (0, 8), (0, 50), (0, 14)], [(0, 0), (0, 22), (0, 46), (0, 4)], [(0, 2), (0, 38), (0, 32)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain1x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 8 50 14 0 0 4998 3143 739 77 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 22 46 4 0 0 6132 3662 818 81 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 2 38 32 0 0 0 7448 4235 901 85 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain1x4F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 607296 (Nat.mul (Nat.add 498710 (Nat.mul (Nat.add 163689 (Nat.mul (Nat.add 26842 (Nat.mul (Nat.add 2199 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 1390062 (Nat.mul (Nat.add 1111067 (Nat.mul (Nat.add 354957 (Nat.mul (Nat.add 56656 (Nat.mul (Nat.add 4518 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 792624 (Nat.mul (Nat.add 617078 (Nat.mul (Nat.add 192021 (Nat.mul (Nat.add 29854 (Nat.mul (Nat.add 2319 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 1802136 (Nat.mul (Nat.add 1367305 (Nat.mul (Nat.add 414681 (Nat.mul (Nat.add 62840 (Nat.mul (Nat.add 4758 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 1020852 (Nat.mul (Nat.add 755410 (Nat.mul (Nat.add 223449 (Nat.mul (Nat.add 33026 (Nat.mul (Nat.add 2439 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 2306094 (Nat.mul (Nat.add 1665343 (Nat.mul (Nat.add 480741 (Nat.mul (Nat.add 69344 (Nat.mul (Nat.add 4998 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 32 | 2 => 936 | 3 => 6752 | 4 => 27592 | 5 => 82520 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 67 | 2 => 1379 | 3 => 8788 | 4 => 33698 | 5 => 96945 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 128 | 2 => 1976 | 3 => 11288 | 4 => 40840 | 5 => 113320 | _ => 0
    | 3 => match n with | 0 => 1 | 1 => 231 | 2 => 2774 | 3 => 14346 | 4 => 49175 | 5 => 131881 | _ => 0
    | 4 => match n with | 0 => 4 | 1 => 384 | 2 => 3796 | 3 => 18008 | 4 => 58780 | 5 => 152744 | _ => 0
    | 5 => match n with | 0 => 12 | 1 => 609 | 2 => 5099 | 3 => 22382 | 4 => 69830 | 5 => 176167 | _ => 0
    | _ => 0

private theorem tabMain1x4F_eq (n i : ℕ) : (0, tabMain1x4F n i) = toneAt 5 n [[(0, 0), (0, 32), (0, 744), (0, 1616), (0, 480), (0, 8)], [(0, 0), (0, 67), (0, 977), (0, 1519), (0, 315), (0, 2)], [(0, 0), (0, 128), (0, 1208), (0, 1352), (0, 192)], [(0, 1), (0, 225), (0, 1403), (0, 1147), (0, 104)], [(0, 4), (0, 360), (0, 1552), (0, 912), (0, 52)], [(0, 12), (0, 537), (0, 1625), (0, 683), (0, 23)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 32 744 1616 480 8 40 3 607296 498710 163689 26842 2199 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 67 977 1519 315 2 20 6 1390062 1111067 354957 56656 4518 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 128 1208 1352 192 0 40 3 792624 617078 192021 29854 2319 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 225 1403 1147 104 0 20 6 1802136 1367305 414681 62840 4758 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 4 360 1552 912 52 0 40 3 1020852 755410 223449 33026 2439 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 12 537 1625 683 23 0 20 6 2306094 1665343 480741 69344 4998 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain1x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 35280 (Nat.mul (Nat.add 29106 (Nat.mul (Nat.add 9535 (Nat.mul (Nat.add 1550 (Nat.mul (Nat.add 125 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 52080 (Nat.mul (Nat.add 39766 (Nat.mul (Nat.add 12045 (Nat.mul (Nat.add 1810 (Nat.mul (Nat.add 135 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 18 | 4 => 78 | 5 => 238 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 6 | 3 => 38 | 4 => 138 | 5 => 378 | _ => 0
    | _ => 0

private theorem tabMain1x5F_eq (n i : ℕ) : (0, tabMain1x5F n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 6), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · dsimp only [tabMain1x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|i
    · exact Prod.ext rfl (rf_u5 0 0 2 6 0 0 2 60 35280 29106 9535 1550 125 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 6 2 0 0 2 60 52080 39766 12045 1810 135 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain1 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain1x0F q6 r6)
  let v2 := tabMain1x2F q6 r6
  let t1 := tabMain1x1F q6 r6
  let pA := Nat.add (Nat.add v0 (Nat.mul c1 t1.1)) v2
  let nA := Nat.mul c1 t1.2
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain1x3F q3 r3)
    let pB := pA
    let nB := Nat.add (Nat.add nA n3) (tabMain1x4F (Nat.div d3 6) (Nat.mod d3 6))
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain1x5F (Nat.div d4 2) (Nat.mod d4 2)
      (pB, Nat.add nB n5)

theorem evalMain1_eq (n m : ℕ) : evalMain1 n m = applyChannels n m mainLane1 := by
  have h0 := tabMain1x0F_eq (m / 6) (m % 6)
  have h1 := tabMain1x1F_eq (m / 6) (m % 6)
  have h2 := tabMain1x2F_eq (m / 6) (m % 6)
  have h3 := tabMain1x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain1x4F_eq ((m - 3 * n) / 6) ((m - 3 * n) % 6)
  have h5 := tabMain1x5F_eq ((m - 4 * n) / 2) ((m - 4 * n) % 2)
  dsimp only [evalMain1, applyChannels, mainLane1, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

private def tabMain2x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain2x0F_eq (n i : ℕ) : (tabMain2x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain2x1F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (0, Nat.add 137312 (Nat.mul (Nat.add 81461 (Nat.mul (Nat.add 18103 (Nat.mul (Nat.add 1786 (Nat.mul (66) q)) q)) q)) q))
    | 1 => (0, Nat.add 151382 (Nat.mul (Nat.add 87643 (Nat.mul (Nat.add 19007 (Nat.mul (Nat.add 1830 (Nat.mul (66) q)) q)) q)) q))
    | 2 => (0, Nat.add 166530 (Nat.mul (Nat.add 94133 (Nat.mul (Nat.add 19933 (Nat.mul (Nat.add 1874 (Nat.mul (66) q)) q)) q)) q))
    | 3 => (0, Nat.add 182784 (Nat.mul (Nat.add 100935 (Nat.mul (Nat.add 20881 (Nat.mul (Nat.add 1918 (Nat.mul (66) q)) q)) q)) q))
    | 4 => (0, Nat.add 200200 (Nat.mul (Nat.add 108057 (Nat.mul (Nat.add 21851 (Nat.mul (Nat.add 1962 (Nat.mul (66) q)) q)) q)) q))
    | 5 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 12, Nat.div (Nat.add 2626512 (Nat.mul (Nat.add 1386674 (Nat.mul (Nat.add 274295 (Nat.mul (Nat.add 24094 (Nat.mul (793) q)) q)) q)) q)) 12)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 14) | 1 => (0, 582) | 2 => (0, 3708) | 3 => (0, 12980) | 4 => (0, 33570) | 5 => (0, 72234) | _ => (0, 0)
    | 1 => match n with | 0 => (0, 32) | 1 => (0, 842) | 2 => (0, 4698) | 3 => (0, 15452) | 4 => (0, 38540) | 5 => (0, 80982) | _ => (0, 0)
    | 2 => match n with | 0 => (0, 72) | 1 => (0, 1190) | 2 => (0, 5886) | 3 => (0, 18276) | 4 => (0, 44060) | 5 => (0, 90522) | _ => (0, 0)
    | 3 => match n with | 0 => (0, 138) | 1 => (0, 1634) | 2 => (0, 7284) | 3 => (0, 21468) | 4 => (0, 50150) | 5 => (0, 100878) | _ => (0, 0)
    | 4 => match n with | 0 => (0, 238) | 1 => (0, 2190) | 2 => (0, 8916) | 3 => (0, 25060) | 4 => (0, 56850) | 5 => (0, 112098) | _ => (0, 0)
    | 5 => match n with | 0 => (0, 376) | 1 => (0, 2866) | 2 => (0, 10794) | 3 => (2, 29070) | 4 => (10, 64190) | 5 => (30, 124236) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain2x1F_eq (n i : ℕ) : tabMain2x1F n i = toneAt 4 n [[(0, 14), (0, 512), (0, 938), (0, 120)], [(0, 32), (0, 682), (0, 808), (0, 62)], [(0, 72), (0, 830), (0, 656), (0, 26)], [(0, 138), (0, 944), (0, 494), (0, 8)], [(0, 238), (0, 1000), (0, 346)], [(0, 376), (0, 986), (0, 224), (2, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rfl) (rf_u4_1 14 512 938 120 0 0 137312 81461 18103 1786 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 32 682 808 62 0 0 151382 87643 19007 1830 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 72 830 656 26 0 0 166530 94133 19933 1874 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 138 944 494 8 0 0 182784 100935 20881 1918 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 238 1000 346 0 0 0 200200 108057 21851 1962 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 2 0 0 2 12 840 638 179 22 1 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 376 986 224 0 0 0 2 12 2626512 1386674 274295 24094 793 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain2x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 29633520 (Nat.mul (Nat.add 22564708 (Nat.mul (Nat.add 6868485 (Nat.mul (Nat.add 1044680 (Nat.mul (Nat.add 79395 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 33585720 (Nat.mul (Nat.add 24941468 (Nat.mul (Nat.add 7404075 (Nat.mul (Nat.add 1098280 (Nat.mul (Nat.add 81405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 37955400 (Nat.mul (Nat.add 27503098 (Nat.mul (Nat.add 7966935 (Nat.mul (Nat.add 1153220 (Nat.mul (Nat.add 83415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 42765240 (Nat.mul (Nat.add 30256198 (Nat.mul (Nat.add 8557545 (Nat.mul (Nat.add 1209500 (Nat.mul (Nat.add 85425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 48053460 (Nat.mul (Nat.add 33211688 (Nat.mul (Nat.add 9176685 (Nat.mul (Nat.add 1267120 (Nat.mul (Nat.add 87435 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 53844420 (Nat.mul (Nat.add 36376408 (Nat.mul (Nat.add 9824835 (Nat.mul (Nat.add 1326080 (Nat.mul (Nat.add 89445 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 1 | 1 => 358 | 2 => 4436 | 3 => 23238 | 4 => 80229 | 5 => 216160 | _ => 0
    | 1 => match n with | 0 => 5 | 1 => 598 | 2 => 6082 | 3 => 29202 | 4 => 95969 | 5 => 250484 | _ => 0
    | 2 => match n with | 0 => 18 | 1 => 961 | 2 => 8204 | 3 => 36368 | 4 => 114144 | 5 => 289117 | _ => 0
    | 3 => match n with | 0 => 46 | 1 => 1475 | 2 => 10868 | 3 => 44856 | 4 => 134944 | 5 => 332335 | _ => 0
    | 4 => match n with | 0 => 102 | 1 => 2192 | 2 => 14191 | 3 => 54874 | 4 => 158694 | 5 => 380606 | _ => 0
    | 5 => match n with | 0 => 196 | 1 => 3148 | 2 => 18251 | 3 => 66558 | 4 => 185604 | 5 => 434230 | _ => 0
    | _ => 0

private theorem tabMain2x2F_eq (n i : ℕ) : (tabMain2x2F n i, 0) = toneAt 5 n [[(1, 0), (352, 0), (2303, 0), (1972, 0), (196, 0)], [(5, 0), (568, 0), (2569, 0), (1580, 0), (102, 0)], [(18, 0), (853, 0), (2708, 0), (1199, 0), (46, 0)], [(46, 0), (1199, 0), (2708, 0), (853, 0), (18, 0)], [(102, 0), (1580, 0), (2569, 0), (568, 0), (5, 0)], [(196, 0), (1972, 0), (2303, 0), (352, 0), (1, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 1 352 2303 1972 196 0 2 60 29633520 22564708 6868485 1044680 79395 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 5 568 2569 1580 102 0 2 60 33585720 24941468 7404075 1098280 81405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 18 853 2708 1199 46 0 2 60 37955400 27503098 7966935 1153220 83415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 46 1199 2708 853 18 0 2 60 42765240 30256198 8557545 1209500 85425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 102 1580 2569 568 5 0 2 60 48053460 33211688 9176685 1267120 87435 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 196 1972 2303 352 1 0 2 60 53844420 36376408 9824835 1326080 89445 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain2x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 4242 (Nat.mul (Nat.add 2783 (Nat.mul (Nat.add 682 (Nat.mul (Nat.add 74 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 5250 (Nat.mul (Nat.add 3263 (Nat.mul (Nat.add 758 (Nat.mul (Nat.add 78 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 6426 (Nat.mul (Nat.add 3795 (Nat.mul (Nat.add 838 (Nat.mul (Nat.add 82 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 2 | 2 => 54 | 3 => 276 | 4 => 860 | 5 => 2070 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 10 | 2 => 102 | 3 => 420 | 4 => 1180 | 5 => 2670 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 26 | 2 => 174 | 3 => 612 | 4 => 1580 | 5 => 3390 | _ => 0
    | _ => 0

private theorem tabMain2x3F_eq (n i : ℕ) : (0, tabMain2x3F n i) = toneAt 4 n [[(0, 0), (0, 2), (0, 44), (0, 26)], [(0, 0), (0, 10), (0, 52), (0, 10)], [(0, 0), (0, 26), (0, 44), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain2x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 2 44 26 0 0 4242 2783 682 74 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 10 52 10 0 0 5250 3263 758 78 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 26 44 2 0 0 6426 3795 838 82 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain2x4F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 157584 (Nat.mul (Nat.add 128702 (Nat.mul (Nat.add 41973 (Nat.mul (Nat.add 6832 (Nat.mul (Nat.add 555 (Nat.mul (18) q)) q)) q)) q)) q)) 24
    | 1 => Nat.div (Nat.add 205296 (Nat.mul (Nat.add 159010 (Nat.mul (Nat.add 49179 (Nat.mul (Nat.add 7592 (Nat.mul (Nat.add 585 (Nat.mul (18) q)) q)) q)) q)) q)) 24
    | 2 => Nat.div (Nat.add 263928 (Nat.mul (Nat.add 194378 (Nat.mul (Nat.add 57165 (Nat.mul (Nat.add 8392 (Nat.mul (Nat.add 615 (Nat.mul (18) q)) q)) q)) q)) q)) 24
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 1 | 2 => 31 | 3 => 223 | 4 => 905 | 5 => 2690 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 4 | 2 => 65 | 3 => 371 | 4 => 1335 | 5 => 3685 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 12 | 2 => 124 | 3 => 589 | 4 => 1915 | 5 => 4955 | _ => 0
    | _ => 0

private theorem tabMain2x4F_eq (n i : ℕ) : (0, tabMain2x4F n i) = toneAt 5 n [[(0, 0), (0, 1), (0, 25), (0, 52), (0, 12)], [(0, 0), (0, 4), (0, 41), (0, 41), (0, 4)], [(0, 0), (0, 12), (0, 52), (0, 25), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain2x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u5 0 1 25 52 12 0 5 24 157584 128702 41973 6832 555 18 q (Nat.succ_pos 4) (Nat.succ_pos 23) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4 41 41 4 0 5 24 205296 159010 49179 7592 585 18 q (Nat.succ_pos 4) (Nat.succ_pos 23) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 12 52 25 1 0 5 24 263928 194378 57165 8392 615 18 q (Nat.succ_pos 4) (Nat.succ_pos 23) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain2x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 2320200 (Nat.mul (Nat.add 1970466 (Nat.mul (Nat.add 668565 (Nat.mul (Nat.add 113280 (Nat.mul (Nat.add 9585 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 1 => Nat.div (Nat.add 2666880 (Nat.mul (Nat.add 2202666 (Nat.mul (Nat.add 726795 (Nat.mul (Nat.add 119760 (Nat.mul (Nat.add 9855 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 2 => Nat.div (Nat.add 3055620 (Nat.mul (Nat.add 2455376 (Nat.mul (Nat.add 788355 (Nat.mul (Nat.add 126420 (Nat.mul (Nat.add 10125 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 3 => Nat.div (Nat.add 3486420 (Nat.mul (Nat.add 2728596 (Nat.mul (Nat.add 853245 (Nat.mul (Nat.add 133260 (Nat.mul (Nat.add 10395 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 4 => Nat.div (Nat.add 3966480 (Nat.mul (Nat.add 3024606 (Nat.mul (Nat.add 921645 (Nat.mul (Nat.add 140280 (Nat.mul (Nat.add 10665 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 5 => Nat.div (Nat.add 4495820 (Nat.mul (Nat.add 3343406 (Nat.mul (Nat.add 993555 (Nat.mul (Nat.add 147480 (Nat.mul (Nat.add 10935 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 6 | 2 => 372 | 3 => 3249 | 4 => 14514 | 5 => 45714 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 15 | 2 => 570 | 3 => 4302 | 4 => 17898 | 5 => 54039 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 37 | 2 => 857 | 3 => 5637 | 4 => 21928 | 5 => 63599 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 72 | 2 => 1233 | 3 => 7254 | 4 => 26604 | 5 => 74394 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 135 | 2 => 1746 | 3 => 9252 | 4 => 32094 | 5 => 86679 | _ => 0
    | 5 => match n with | 0 => 1 | 1 => 227 | 2 => 2397 | 3 => 11632 | 4 => 38399 | 5 => 100455 | _ => 0
    | _ => 0

private theorem tabMain2x5F_eq (n i : ℕ) : (0, tabMain2x5F n i) = toneAt 5 n [[(0, 0), (0, 6), (0, 336), (0, 1107), (0, 480), (0, 15)], [(0, 0), (0, 15), (0, 480), (0, 1107), (0, 336), (0, 6)], [(0, 0), (0, 37), (0, 635), (0, 1050), (0, 221), (0, 1)], [(0, 0), (0, 72), (0, 801), (0, 936), (0, 135)], [(0, 0), (0, 135), (0, 936), (0, 801), (0, 72)], [(0, 1), (0, 221), (0, 1050), (0, 635), (0, 37)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 6 336 1107 480 15 6 20 2320200 1970466 668565 113280 9585 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 15 480 1107 336 6 6 20 2666880 2202666 726795 119760 9855 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 37 635 1050 221 1 6 20 3055620 2455376 788355 126420 10125 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 72 801 936 135 0 6 20 3486420 2728596 853245 133260 10395 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 135 936 801 72 0 6 20 3966480 3024606 921645 140280 10665 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 221 1050 635 37 0 6 20 4495820 3343406 993555 147480 10935 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain2 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain2x0F q6 r6)
  let v2 := tabMain2x2F q6 r6
  let t1 := tabMain2x1F q6 r6
  let pA := Nat.add (Nat.add v0 (Nat.mul c1 t1.1)) v2
  let nA := Nat.mul c1 t1.2
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain2x3F q3 r3)
    let pB := pA
    let nB := Nat.add (Nat.add nA n3) (tabMain2x4F q3 r3)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain2x5F (Nat.div d4 6) (Nat.mod d4 6)
      (pB, Nat.add nB n5)

theorem evalMain2_eq (n m : ℕ) : evalMain2 n m = applyChannels n m mainLane2 := by
  have h0 := tabMain2x0F_eq (m / 6) (m % 6)
  have h1 := tabMain2x1F_eq (m / 6) (m % 6)
  have h2 := tabMain2x2F_eq (m / 6) (m % 6)
  have h3 := tabMain2x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain2x4F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h5 := tabMain2x5F_eq ((m - 4 * n) / 6) ((m - 4 * n) % 6)
  dsimp only [evalMain2, applyChannels, mainLane2, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

private def tabMain3x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain3x0F_eq (n i : ℕ) : (tabMain3x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain3x1F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 130480 (Nat.mul (Nat.add 78343 (Nat.mul (Nat.add 17629 (Nat.mul (Nat.add 1762 (Nat.mul (66) q)) q)) q)) q)
    | 1 => Nat.add 144018 (Nat.mul (Nat.add 84365 (Nat.mul (Nat.add 18521 (Nat.mul (Nat.add 1806 (Nat.mul (66) q)) q)) q)) q)
    | 2 => Nat.add 158606 (Nat.mul (Nat.add 90691 (Nat.mul (Nat.add 19435 (Nat.mul (Nat.add 1850 (Nat.mul (66) q)) q)) q)) q)
    | 3 => Nat.add 174272 (Nat.mul (Nat.add 97325 (Nat.mul (Nat.add 20371 (Nat.mul (Nat.add 1894 (Nat.mul (66) q)) q)) q)) q)
    | 4 => Nat.add 191072 (Nat.mul (Nat.add 104275 (Nat.mul (Nat.add 21329 (Nat.mul (Nat.add 1938 (Nat.mul (66) q)) q)) q)) q)
    | 5 => Nat.add 209034 (Nat.mul (Nat.add 111545 (Nat.mul (Nat.add 22309 (Nat.mul (Nat.add 1982 (Nat.mul (66) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 10 | 1 => 490 | 2 => 3300 | 3 => 11884 | 4 => 31270 | 5 => 68070 | _ => 0
    | 1 => match n with | 0 => 24 | 1 => 718 | 2 => 4206 | 3 => 14196 | 4 => 35980 | 5 => 76434 | _ => 0
    | 2 => match n with | 0 => 56 | 1 => 1026 | 2 => 5298 | 3 => 16844 | 4 => 41220 | 5 => 85566 | _ => 0
    | 3 => match n with | 0 => 110 | 1 => 1422 | 2 => 6588 | 3 => 19844 | 4 => 47010 | 5 => 95490 | _ => 0
    | 4 => match n with | 0 => 194 | 1 => 1922 | 2 => 8100 | 3 => 23228 | 4 => 53390 | 5 => 106254 | _ => 0
    | 5 => match n with | 0 => 312 | 1 => 2534 | 2 => 9846 | 3 => 27012 | 4 => 60380 | 5 => 117882 | _ => 0
    | _ => 0

private theorem tabMain3x1F_eq (n i : ℕ) : (0, tabMain3x1F n i) = toneAt 4 n [[(0, 10), (0, 440), (0, 950), (0, 184)], [(0, 24), (0, 598), (0, 856), (0, 106)], [(0, 56), (0, 746), (0, 728), (0, 54)], [(0, 110), (0, 872), (0, 578), (0, 24)], [(0, 194), (0, 952), (0, 430), (0, 8)], [(0, 312), (0, 974), (0, 296), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u4_1 10 440 950 184 0 0 130480 78343 17629 1762 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 24 598 856 106 0 0 144018 84365 18521 1806 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 56 746 728 54 0 0 158606 90691 19435 1850 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 110 872 578 24 0 0 174272 97325 20371 1894 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 194 952 430 8 0 0 191072 104275 21329 1938 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 312 974 296 2 0 0 209034 111545 22309 1982 66 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain3x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 27830040 (Nat.mul (Nat.add 21459718 (Nat.mul (Nat.add 6614715 (Nat.mul (Nat.add 1018790 (Nat.mul (Nat.add 78405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 31591140 (Nat.mul (Nat.add 23749748 (Nat.mul (Nat.add 7137195 (Nat.mul (Nat.add 1071730 (Nat.mul (Nat.add 80415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 35754600 (Nat.mul (Nat.add 26220178 (Nat.mul (Nat.add 7686615 (Nat.mul (Nat.add 1126010 (Nat.mul (Nat.add 82425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 40342680 (Nat.mul (Nat.add 28877548 (Nat.mul (Nat.add 8263455 (Nat.mul (Nat.add 1181630 (Nat.mul (Nat.add 84435 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 45392760 (Nat.mul (Nat.add 31732658 (Nat.mul (Nat.add 8868495 (Nat.mul (Nat.add 1238590 (Nat.mul (Nat.add 86445 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 50928780 (Nat.mul (Nat.add 34792288 (Nat.mul (Nat.add 9502215 (Nat.mul (Nat.add 1296890 (Nat.mul (Nat.add 88455 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 270 | 2 => 3764 | 3 => 20678 | 4 => 73274 | 5 => 200704 | _ => 0
    | 1 => match n with | 0 => 2 | 1 => 465 | 2 => 5215 | 3 => 26124 | 4 => 87934 | 5 => 233081 | _ => 0
    | 2 => match n with | 0 => 10 | 1 => 766 | 2 => 7100 | 3 => 32694 | 4 => 104904 | 5 => 269584 | _ => 0
    | 3 => match n with | 0 => 29 | 1 => 1199 | 2 => 9482 | 3 => 40504 | 4 => 124369 | 5 => 310483 | _ => 0
    | 4 => match n with | 0 => 70 | 1 => 1812 | 2 => 12472 | 3 => 49754 | 4 => 146644 | 5 => 356234 | _ => 0
    | 5 => match n with | 0 => 142 | 1 => 2639 | 2 => 16145 | 3 => 60576 | 4 => 171934 | 5 => 407131 | _ => 0
    | _ => 0

private theorem tabMain3x2F_eq (n i : ℕ) : (tabMain3x2F n i, 0) = toneAt 5 n [[(0, 0), (270, 0), (2144, 0), (2144, 0), (266, 0)], [(2, 0), (453, 0), (2455, 0), (1769, 0), (145, 0)], [(10, 0), (706, 0), (2654, 0), (1384, 0), (70, 0)], [(29, 0), (1025, 0), (2723, 0), (1017, 0), (30, 0)], [(70, 0), (1392, 0), (2650, 0), (702, 0), (10, 0)], [(142, 0), (1787, 0), (2441, 0), (451, 0), (3, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 270 2144 2144 266 0 2 60 27830040 21459718 6614715 1018790 78405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2 453 2455 1769 145 0 2 60 31591140 23749748 7137195 1071730 80415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 10 706 2654 1384 70 0 2 60 35754600 26220178 7686615 1126010 82425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 29 1025 2723 1017 30 0 2 60 40342680 28877548 8263455 1181630 84435 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 70 1392 2650 702 10 0 2 60 45392760 31732658 8868495 1238590 86445 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 142 1787 2441 451 3 0 2 60 50928780 34792288 9502215 1296890 88455 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain3x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 3600 (Nat.mul (Nat.add 2460 (Nat.mul (Nat.add 628 (Nat.mul (Nat.add 71 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 4494 (Nat.mul (Nat.add 2903 (Nat.mul (Nat.add 701 (Nat.mul (Nat.add 75 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 5544 (Nat.mul (Nat.add 3396 (Nat.mul (Nat.add 778 (Nat.mul (Nat.add 79 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 32 | 3 => 198 | 4 => 672 | 5 => 1700 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 4 | 2 => 66 | 3 => 312 | 4 => 940 | 5 => 2220 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 14 | 2 => 120 | 3 => 468 | 4 => 1280 | 5 => 2850 | _ => 0
    | _ => 0

private theorem tabMain3x3F_eq (n i : ℕ) : (0, tabMain3x3F n i) = toneAt 4 n [[(0, 0), (0, 0), (0, 32), (0, 38), (0, 2)], [(0, 0), (0, 4), (0, 46), (0, 22)], [(0, 0), (0, 14), (0, 50), (0, 8)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain3x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 0 32 38 2 0 3600 2460 628 71 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 4 46 22 0 0 4494 2903 701 75 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 14 50 8 0 0 5544 3396 778 79 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain3x4F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 1165218 (Nat.mul (Nat.add 964981 (Nat.mul (Nat.add 319383 (Nat.mul (Nat.add 52808 (Nat.mul (Nat.add 4362 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 667536 (Nat.mul (Nat.add 537946 (Nat.mul (Nat.add 173259 (Nat.mul (Nat.add 27878 (Nat.mul (Nat.add 2241 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 1524174 (Nat.mul (Nat.add 1196095 (Nat.mul (Nat.add 375147 (Nat.mul (Nat.add 58784 (Nat.mul (Nat.add 4602 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 867216 (Nat.mul (Nat.add 663098 (Nat.mul (Nat.add 202659 (Nat.mul (Nat.add 30946 (Nat.mul (Nat.add 2361 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 1966902 (Nat.mul (Nat.add 1466513 (Nat.mul (Nat.add 437055 (Nat.mul (Nat.add 65080 (Nat.mul (Nat.add 4842 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 1111824 (Nat.mul (Nat.add 808838 (Nat.mul (Nat.add 235203 (Nat.mul (Nat.add 34174 (Nat.mul (Nat.add 2481 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 23 | 2 => 821 | 3 => 6206 | 4 => 25918 | 5 => 78505 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 52 | 2 => 1224 | 3 => 8116 | 4 => 31736 | 5 => 92380 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 104 | 2 => 1771 | 3 => 10469 | 4 => 38554 | 5 => 108150 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 192 | 2 => 2504 | 3 => 13352 | 4 => 46520 | 5 => 126040 | _ => 0
    | 4 => match n with | 0 => 2 | 1 => 327 | 2 => 3451 | 3 => 16818 | 4 => 55720 | 5 => 146177 | _ => 0
    | 5 => match n with | 0 => 8 | 1 => 528 | 2 => 4664 | 3 => 20968 | 4 => 66320 | 5 => 168808 | _ => 0
    | _ => 0

private theorem tabMain3x4F_eq (n i : ℕ) : (0, tabMain3x4F n i) = toneAt 5 n [[(0, 0), (0, 23), (0, 683), (0, 1625), (0, 537), (0, 12)], [(0, 0), (0, 52), (0, 912), (0, 1552), (0, 360), (0, 4)], [(0, 0), (0, 104), (0, 1147), (0, 1403), (0, 225), (0, 1)], [(0, 0), (0, 192), (0, 1352), (0, 1208), (0, 128)], [(0, 2), (0, 315), (0, 1519), (0, 977), (0, 67)], [(0, 8), (0, 480), (0, 1616), (0, 744), (0, 32)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 23 683 1625 537 12 20 6 1165218 964981 319383 52808 4362 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 52 912 1552 360 4 40 3 667536 537946 173259 27878 2241 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 104 1147 1403 225 1 20 6 1524174 1196095 375147 58784 4602 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 192 1352 1208 128 0 40 3 867216 663098 202659 30946 2361 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 2 315 1519 977 67 0 20 6 1966902 1466513 437055 65080 4842 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 8 480 1616 744 32 0 40 3 1111824 808838 235203 34174 2481 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain3x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 14280 (Nat.mul (Nat.add 14206 (Nat.mul (Nat.add 5595 (Nat.mul (Nat.add 1090 (Nat.mul (Nat.add 105 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 22680 (Nat.mul (Nat.add 20586 (Nat.mul (Nat.add 7385 (Nat.mul (Nat.add 1310 (Nat.mul (Nat.add 115 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 18 | 5 => 78 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 6 | 4 => 38 | 5 => 138 | _ => 0
    | _ => 0

private theorem tabMain3x5F_eq (n i : ℕ) : (0, tabMain3x5F n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 0), (0, 6), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · dsimp only [tabMain3x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 2 6 0 2 60 14280 14206 5595 1090 105 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 6 2 0 2 60 22680 20586 7385 1310 115 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain3 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain3x0F q6 r6)
  let v2 := tabMain3x2F q6 r6
  let pA := Nat.add v0 v2
  let nA := Nat.mul c1 (tabMain3x1F q6 r6)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain3x3F q3 r3)
    let pB := pA
    let nB := Nat.add (Nat.add nA n3) (tabMain3x4F (Nat.div d3 6) (Nat.mod d3 6))
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain3x5F (Nat.div d4 2) (Nat.mod d4 2)
      (pB, Nat.add nB n5)

theorem evalMain3_eq (n m : ℕ) : evalMain3 n m = applyChannels n m mainLane3 := by
  have h0 := tabMain3x0F_eq (m / 6) (m % 6)
  have h1 := tabMain3x1F_eq (m / 6) (m % 6)
  have h2 := tabMain3x2F_eq (m / 6) (m % 6)
  have h3 := tabMain3x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain3x4F_eq ((m - 3 * n) / 6) ((m - 3 * n) % 6)
  have h5 := tabMain3x5F_eq ((m - 4 * n) / 2) ((m - 4 * n) % 2)
  dsimp only [evalMain3, applyChannels, mainLane3, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

end Aster71.Biv
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
def evalMain (x m : ℕ) :=
  let q := Nat.div x 4
  match Nat.mod x 4 with
  | 0 => evalMain0 q m
  | 1 => evalMain1 q m
  | 2 => evalMain2 q m
  | 3 => evalMain3 q m
  | _ => quiet

theorem evalMain_eq (x m : ℕ) : evalMain x m = report 4 mainNet x m := by
  unfold evalMain report
  dsimp only
  rw [show Nat.mod x 4 = x % 4 from rfl]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  generalize x%4 = i at *
  interval_cases i
  · exact evalMain0_eq _ _
  · exact evalMain1_eq _ _
  · exact evalMain2_eq _ _
  · exact evalMain3_eq _ _

def evalTail (x m : ℕ) :=
  let q := Nat.div x 6
  match Nat.mod x 6 with
  | 0 => evalTail0 q m
  | 1 => evalTail1 q m
  | 2 => evalTail2 q m
  | 3 => evalTail3 q m
  | 4 => evalTail4 q m
  | 5 => evalTail5 q m
  | _ => quiet

theorem evalTail_eq (x m : ℕ) : evalTail x m = report 6 tailNet x m := by
  unfold evalTail report
  dsimp only
  rw [show Nat.mod x 6 = x % 6 from rfl]
  have h := Nat.mod_lt x (by decide : 0 < 6)
  generalize x%6 = i at *
  interval_cases i
  · exact evalTail0_eq _ _
  · exact evalTail1_eq _ _
  · exact evalTail2_eq _ _
  · exact evalTail3_eq _ _
  · exact evalTail4_eq _ _
  · exact evalTail5_eq _ _

end Aster71.Biv
end
end
