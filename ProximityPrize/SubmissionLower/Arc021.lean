import ProximityPrize.SubmissionLower.Arc008
import ProximityPrize.SubmissionLower.RayTailA
import ProximityPrize.SubmissionLower.RayTailB
import ProximityPrize.SubmissionLower.Arc014
import ProximityPrize.SubmissionLower.Slateord7_19
import ProximityPrize.SubmissionLower.SurfaceRank
import ProximityPrize.SubmissionLower.Arc019
import ProximityPrize.SubmissionLower.PlaneCurve
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Homogenize
set_option linter.all false
set_option Elab.async false

section AgMerge_RayMain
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
end AgMerge_RayMain

section AgMerge_RayReport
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
end AgMerge_RayReport

section AgMerge_Slateord7_6
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

theorem PolyBox.wide_short (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 229) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 229 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,932,1133000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (229*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.wide_short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 229) :
    ShortEq k S := (h.polyBox hd hR).wide_short hw (h.total ht)

end Aster71
end
end AgMerge_Slateord7_6

section AgMerge_Slateord7_3
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem JetData.wide_reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 74968) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 456)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀) (hws : 33*v₀ ≤ 20*s+19)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 229) (hw' : w₀ ≤ 98) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    {cut : Bool} (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      (cut → 175 ≤ v₀ ∧ 400 ≤ s ∧ V.totalDegree ≤ 253 ∧ WeightCap Fin.val 110 V) ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((Trace.fresh v₀ cut)/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hcut,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117300 := by have := hr.tight;omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.wide_costs v₀ cut (l:=l) hc hmax hr.charges.2.2.1.le
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(49000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur := ((hj.curve hu hi (by omega : b₀<2130706433) he hb hw hr
    (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (Trace.cash v₀ cut)/(l:ℚ)^2 ≤ (Trace.fresh v₀ cut)/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh₀.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hbase
  let S₀ := W₀.filter (fun z => eval (j₀ z) (pderiv 3 R) ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  have hwt : 2*(a-3)+1 ≤ v₀ := by omega
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hh₁ : Heavy B₀ P S₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.wide_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw hcut (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (mem_filter.mp hz).2) hf hwt (hder.wide_short hd' hU hu' (hu.ordinary.trans hb'))
    (hU.wide_short hu' (hu.ordinary.trans hb')) hVk

end Aster71
end
end AgMerge_Slateord7_3

section AgMerge_Arc020
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterOccupancy71 -/
section
/-! Occupancy is nonincreasing and convex in the width of the new equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

open Census

def terms (a w c : ℕ) := ∑ g ∈ range (w/3+1),
  ∑ k ∈ range ((w-3*g)/2+1), ∑ j ∈ range (w-3*g-2*k+1),
    (a+1-(c+(1*g+k+j)))

theorem debit_eq (a w c d : ℕ) :
    debit a w c d = if d ≤ w then terms a (w-d) c else 0 := by
  unfold debit terms
  by_cases hd : d ≤ w
  · rw [if_pos hd]
    by_cases hc : c ≤ a
    · rw [if_pos ⟨hc,hd⟩,count_raw (standardS flat_standard) (standardT flat_standard)
        (show 0 < 3 by decide)]
      unfold raw
      refine sum_congr rfl fun g _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      omega
    rw [if_neg (by simp [hc])]
    symm
    refine sum_eq_zero fun g _ => sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
    omega
  simp [hd]

theorem debit_width {c c' : ℕ} (h : c ≤ c') (a w d : ℕ) :
    debit a w c' d ≤ debit a w c d := by
  rw [debit_eq,debit_eq]
  split_ifs
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => Nat.sub_le_sub_left (Nat.add_le_add_right h _) _
  exact le_rfl

theorem occupancy_width {b b' : ℕ} (h : b ≤ b') (a w u r t z N : ℕ) :
    occupancy a w b' u r t z N ≤ occupancy a w b u r t z N :=
  sum_le_sum fun j _ => debit_width (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) h) _) _ _ _

theorem sub_blend {c l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (c:ℚ) = p*l+q*v) (a : ℕ) :
    ((a-c:ℕ):ℚ) ≤ p*((a-l:ℕ):ℚ)+q*((a-v:ℕ):ℚ) := by
  by_cases h : c ≤ a
  · rw [Nat.cast_sub h,hb]
    have h₁ : (a:ℚ) ≤ l+((a-l:ℕ):ℚ) := by
      exact_mod_cast (show a ≤ l+(a-l) by omega)
    have h₂ : (a:ℚ) ≤ v+((a-v:ℕ):ℚ) := by
      exact_mod_cast (show a ≤ v+(a-v) by omega)
    linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
      congrArg (fun y => y*(a:ℚ)) hs]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  positivity

theorem debit_blend {c l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (c:ℚ) = p*l+q*v) (a w d : ℕ) :
    (debit a w c d:ℚ) ≤ p*debit a w l d+q*debit a w v d := by
  rw [debit_eq,debit_eq,debit_eq]
  split_ifs
  · unfold terms
    simp only [Nat.cast_sum]
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => sub_blend hp hq hs ?_ _
    simp only [Nat.cast_add,hb,Nat.cast_mul,Nat.cast_one,one_mul]
    linarith only [congrArg (fun y => y*((g:ℚ)+k+j)) hs]
  simp

theorem occupancy_blend {b l v : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hb : (b:ℚ) = p*l+q*v) (a w u r t z N : ℕ) :
    (occupancy a w b u r t z N:ℚ) ≤
      p*occupancy a w l u r t z N+q*occupancy a w v u r t z N := by
  unfold occupancy roomAt
  simp only [Nat.cast_sum]
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => debit_blend hp hq hs ?_ _ _ _
  simp only [Nat.cast_add,Nat.cast_mul,hb]
  linarith only [congrArg (fun y => y*((j+1-z:ℕ):ℚ)*r) hs]

end Aster71.Layers
end
end

/- AsterRateBlend71 -/
section
/-! The normalized costs depend affinely on the jet degree and the slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {v l : ℕ} {p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂ : ℚ}
variable (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
  (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂)

theorem blend_pos (hh : 0 < h₁) (hg : 0 < h₂)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (eh : h = p₀*h₁+q₀*h₂) : 0 < h := by
  rw [eh]
  rcases hp.eq_or_lt with h₀|h₀
  · subst p₀
    simp only [zero_add] at hs
    simpa [hs] using hg
  positivity

theorem blend_le (h₀ : h₁ ≤ k₁) (h₃ : h₂ ≤ k₂)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀)
    (eh : h = p₀*h₁+q₀*h₂) (ek : k = p₀*k₁+q₀*k₂) : h ≤ k := by
  rw [eh,ek]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left h₃ hq)

include hs in
theorem blend_const (a : ℚ) : a = p₀*a+q₀*a := by rw [←add_mul,hs,one_mul]

include hs hb he

theorem costH_blend (u : ℕ) :
    costH b u s = p₀*costH l u s₁+q₀*costH v u s₂ := by
  unfold costH
  rw [hb,he]
  linear_combination -220*(u:ℚ)*(vRate u:ℚ)^3*hs.symm

theorem costM_blend (u a w : ℕ) :
    costM b u s a w = p₀*costM l u s₁ a w+q₀*costM v u s₂ a w := by
  unfold costM
  rw [hb,he]
  linear_combination 20*(vRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem self_blend (u : ℕ) :
    costM b u s b u = p₀*costM l u s₁ l u+q₀*costM v u s₂ v u := by
  unfold costM
  rw [hb,he]
  linear_combination -220*(u:ℚ)^2*(vRate u:ℚ)^2*hs.symm

theorem center_blend (u a w r t z : ℕ) (ε : ℚ) :
    costM b u s (a+3) (w+3) + ε + z*costM b u s r t =
      p₀*(costM l u s₁ (a+3) (w+3) + ε + z*costM l u s₁ r t)+
      q₀*(costM v u s₂ (a+3) (w+3) + ε + z*costM v u s₂ r t) := by
  rw [costM_blend hs hb he,costM_blend hs hb he]
  linear_combination ε*hs.symm

end Aster71.Layers
end
end

/- AsterGate71 -/
section
/-! Every intermediate test follows from the two endpoint tests and the common error tolerance. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p₀ q₀ s s₁ s₂ κ ε τ f σ : ℚ} {l v : ℕ}

variable {L₀ : ℕ}

structure Gate (a w b u r t z n m L₀ : ℕ) (s f κ ε τ σ : ℚ) : Prop where
  first : 33*(vRate u:ℚ) ≤ s
  second : 40*(b:ℚ) ≤ s+40
  pos : 0 < costH b u s
  cap : costM b u s b u ≤ κ
  horizontal : ((a+3:ℕ):ℚ)*20 ≤ τ*s
  vertical : ((w+3:ℕ):ℚ) ≤ τ*vRate u
  margin : 117300*costM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6) ≤ ε^2*f
  valid : Valid (costH b u s) (costM b u s b u) (costM b u s r t)
    (costM b u s (a+3) (w+3) + ε + z*costM b u s r t) (density f n)
    (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
  size : a ≤ 144500

namespace Gate

theorem blend (h₁ : Gate a w l u r t z n m L₀ s₁ f κ ε τ σ)
    (h₂ : Gate a w v u r t z n m L₀ s₂ f κ ε τ σ)
    (hp : 0 ≤ p₀) (hq : 0 ≤ q₀) (hs : p₀+q₀ = 1)
    (hb : (b:ℚ) = p₀*l+q₀*v) (he : s = p₀*s₁+q₀*s₂) :
    Gate a w b u r t z n m L₀ s f κ ε τ σ := by
  have hh := costH_blend hs hb he u
  have hk := self_blend hs hb he u
  have hm := costM_blend hs hb he u (a+3) (w+3)
  have h₀ := blend_pos h₁.pos h₂.pos hp hq hs hh
  refine ⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
    blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
    blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
    blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
    blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
    Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
      (costM_blend hs hb he ..) (center_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
  · rw [hb];ring
  · rw [he];linarith only [hs]
  · rw [he];ring
  rw [hm];ring

variable (h : Gate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 229)
    (hl : 1 ≤ l) (hl' : l ≤ 229) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, Gauge B b u l s := by
  apply gauge hu hb h.first _ hl hl' he
  rcases b with _|b
  · simp only [Nat.zero_sub,Nat.cast_zero,mul_zero]
    exact le_trans (by positivity) h.first
  have hh := h.second
  rw [Nat.add_sub_cancel]
  push_cast at hh
  linarith only [hh]

theorem fit (hg : Gauge B b u l s) (ht : 0 ≤ τ) (hε : 0 < ε) :
    Margin B b u l a w n f κ ε := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr hg.speed.pos
  refine ⟨hε,τ,ht,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have h₁ := mul_le_mul_of_nonneg_left h.horizontal hl.le
    have h₂ := congrArg (fun x => τ*x) hg.hor
    linarith only [h₁,h₂]
  · rw [hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
    exact h.vertical
  rw [hg.mixed_eq]
  exact h.margin

end Gate

end Aster71.Layers
end
end

/- AsterLicense71 -/
section
/-! The common-denominator interpolation for points of an integral interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l v : ℕ}

def Licensed (a w b u r t z n : ℕ) (f σ : ℚ) : Prop :=
  ∃ (B : Box Coord) (l m L₀ : ℕ) (s κ ε τ : ℚ),
    b ≤ m ∧ 0 < L₀ ∧ L₀ ≤ b ∧ 0 < ε ∧ 0 ≤ τ ∧ Gauge B b u l s ∧ Gate a w b u r t z n m L₀ s f κ ε τ σ

theorem bracket {s₁ s₂ : ℕ} (hl : l ≤ b) (hv : b ≤ v) (hc : v ≤ 229) :
    ∃ (p q : ℚ) (i j : ℕ),0 ≤ p ∧ 0 ≤ q ∧ p+q=1 ∧ (b:ℚ)=p*l+q*v ∧
      1 ≤ i ∧ i ≤ 229 ∧ i*(p*s₁+q*s₂) = (j:ℚ) := by
  rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
  · have h₀ : (0:ℚ) < (v:ℚ)-l := sub_pos.mpr (by exact_mod_cast ht)
    have h₁ : (l:ℚ) ≤ b := by exact_mod_cast hl
    have h₂ : (b:ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
      div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
      ?_,?_,by omega,by omega,?_⟩
    · field_simp
      ring
    · field_simp
      ring
    rw [Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
      Nat.cast_sub hl]
    field_simp
  have he : b=l := by omega
  exact ⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp [he],
    by decide,by decide,by simp⟩

theorem Licensed.between {s₁ s₂ : ℕ} (hl₀ : 0 < l)
    (h₁ : Gate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
    (h₂ : Gate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
    (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hu : 3 ≤ u) (hc : v ≤ 229) (hl : l ≤ b) (hv : b ≤ v) :
    Licensed a w b u r t z n f σ := by
  obtain ⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩ := bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
  have hh := Gate.blend h₁ h₂ hp hq hs hb rfl
  obtain ⟨B,l,hg⟩ := hh.gauge_for hu (hv.trans hc) hi hi' he
  exact ⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

theorem origin_gauge (hu : 3 ≤ u) (hb : b ≤ 229) :
    ∃ B : Box Coord,∃ l,Gauge B b u l (originRate b u) := by
  have h₁ : 33*vRate u ≤ originRate b u := le_max_left ..
  have h₂ : 40*(b-1) ≤ originRate b u := le_max_right ..
  exact gauge (l:=1) hu hb (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    (by decide) (by decide) (j:=originRate b u) (by simp)

end Aster71.Layers
end
end

/- AsterDeny71 -/
section
/-! Application of a licensed numerical interval to the full unaided layer bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s κ ε τ f σ : ℚ} {l : ℕ} {P : ℕ → MvPolynomial Coord E → Prop}
  [Infinite E]

theorem Gate.deny {L₀ : ℕ} (h : Gate a w b u r t z n m L₀ s f κ ε τ σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (he : 0 < ε) (hτ : 0 ≤ τ) (hm : b ≤ m) (hl₀ : 0 < L₀) (hb₀ : L₀ ≤ b)
    (hg : Gauge B b u l s)
    (ht : Tested B H b u l S y e f κ)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0) : False := by
  subst n
  have h₀ : 0 < strength B l b u := hg.volume_eq.symm ▸ h.pos
  have h₁ := hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
  have h₂ := h.valid S e hS' (fun x hx =>
    ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
      have hd := ht.model.degree
      rw [hg.first,one_weight] at hd
      exact hd.le) hm)⟩) ht.budget
  simp only [center,hg.volume_eq,hg.mixed_eq] at h₁
  exact h₂.not_ge h₁

theorem Licensed.deny (h : Licensed a w b u r t z n f σ)
    (hh : Supply T y a w a P σ) (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hi : 3 ∈ H.vars) (hd : pderiv 3 H ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hf : 0 < f)
    (hS : S ⊆ T) (hn : S.card = n) (hS' : S.Nonempty)
    (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hX : ∀ x ∈ S,eval (y x) H = 0)
    (hc : ∀ {B : Box Coord} {l : ℕ}, Band B H b u (sRate b u) (vRate u) l →
      ∀ e : J → ℕ, (∀ x ∈ S,H ∈ thick (y x) (e x)) → 0 < ∑ x ∈ S,e x →
        B.Scene H S y e (f/(l:ℚ)^2) (117300/(l:ℚ))) : False := by
  obtain ⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩ := h
  choose e he using fun x => Exact.of_ne (y x) hH.prime.ne_zero
  have hv (x) (hx : x ∈ S) : 0 < e x := (he x).vanishes.mp (hX x hx)
  have hsum : 0 < ∑ x ∈ S,e x := sum_pos hv hS'
  have ht : Tested B H b u l S y e f κ :=
    ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
      hc (hg.band hH hi) e (fun x _ => (he x).contact) hsum,fun x _ => he x,hv,
      (hg.mixed_eq _ _).le.trans ha'.cap⟩
  exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end Aster71.Layers
end
end

/- AsterShortPartial71 -/
section
/-! Take an ordinary partial directly on the undivided auxiliary equation. This preserves contact on singular as well as regular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  {R : MvPolynomial Coord (Polynomial k)} {p : ℕ}

theorem sheet_partial (h : Sheet Fin.val n m R) :
    Sheet Fin.val n m (pderiv 3 R) := by
  have hs (x) (hx : x ∈ (pderiv 3 R).support) :
      x+Finsupp.single 3 1 ∈ R.support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv] at hx
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx)
  constructor
  · intro x hx
    have hd := h.1 _ (hs _ hx)
    rw [map_add Finsupp.degree,Finsupp.degree_single] at hd
    rw [coeff_pderiv,←Nat.cast_one (R:=Polynomial k),←Nat.cast_add]
    exact Nat.add_le_add_right Polynomial.natDegree_mul_le _ |>.trans (by
      rw [Polynomial.natDegree_natCast];omega)
  intro x hx
  have h₂ := h.2 _ (hs _ hx)
  rw [map_add,map_add,Finsupp.degree_single] at h₂
  omega

theorem short_partial (h : ShortEq k F) : ShortEq k (pderiv 3 F) := by
  obtain ⟨R,n,m,hs,hn,rfl⟩ := h
  exact ⟨_,n,m,sheet_partial hs,hn,pderiv_map⟩

theorem drop_power [CharP E p] (h : Prime H) (hd : pderiv 3 H ≠ 0)
    (hj : 0 < j) (hp : j < p)
    (hF : ¬H^(j+1) ∣ F) (hj' : H^j ∣ F) :
    ¬ H^j ∣ pderiv 3 F := by
  obtain ⟨G,rfl⟩ := hj'
  have hG : ¬H ∣ G := by
    intro h₀
    exact hF (by rw [pow_succ];exact mul_dvd_mul_left _ h₀)
  have h₀ : (j:E) ≠ 0 :=
    fun hz => Nat.not_dvd_of_pos_of_lt hj hp ((CharP.cast_eq_zero_iff E p j).mp hz)
  have h₁ : ¬ H ∣ (j:MvPolynomial Coord E) := by
    intro he
    have hu : IsUnit (j:MvPolynomial Coord E) := by
      rw [←map_natCast (MvPolynomial.C (σ:=Coord) (R:=E))]
      exact (isUnit_iff_ne_zero.mpr h₀).map _
    exact h.not_isUnit (isUnit_of_dvd_unit he hu)
  intro hx
  rw [pderiv_mul,pderiv_pow] at hx
  have hy := (dvd_add_left (dvd_mul_right (H^j) (pderiv 3 G))).mp hx
  have hz : H^(j-1)*H ∣ H^(j-1)*((j:MvPolynomial Coord E)*pderiv 3 H*G) := by
    rw [←pow_succ,Nat.sub_add_cancel hj]
    convert hy using 1
    ring
  have hw := (mul_dvd_mul_iff_left (pow_ne_zero (j-1) h.ne_zero)).mp hz
  have hs := (h.dvd_or_dvd ((h.dvd_or_dvd hw).resolve_right hG)).resolve_left h₁
  exact partial_out hd (Ideal.mem_span_singleton.mpr hs)

end Aster71.Layers
end
end

/- AsterAuxiliary71 -/
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E]
  [CharP E 2130706433] {σ : ℚ}

def brief (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a j : ℕ) (F : MvPolynomial Coord E) :=
  F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,F ∈ thick (y x) j

def aux (k : Type) [Field k] [Algebra (Polynomial k) E] (T : Finset J)
    (y : J → Coord → E) (a : ℕ) (H : MvPolynomial Coord E) :=
  ∃ F,F ∉ Ideal.span {H} ∧ F.totalDegree ≤ a ∧ WeightCap Fin.val 3284 F ∧ ShortEq k F ∧ ∀ x ∈ T,eval (y x) F = 0

theorem brief.lower (h : brief k T y a (j+1) F) : brief k T y a j F :=
  ⟨h.1,h.2.1,h.2.2.1,fun x hx => thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩

theorem brief.diff (h : brief k T y a (j+1) F) : brief k T y a j (pderiv 3 F) := by
  refine ⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx => partial_thick 3 (h.2.2.2 x hx)⟩
  exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))

theorem brief.extract (h : brief k T y a (j+1) F) (hh : Prime H)
    (hd : pderiv 3 H ≠ 0) (hj : j < 2130706433) (hf : ¬H^(j+1) ∣ F) :
    aux k T y a H := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,pow_one] at hf
    refine ⟨F,fun he => hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx => ?_⟩
    rw [←aeval_eq_eval,←thick_one]
    exact h.2.2.2 x hx
  | succ j ih =>
    by_cases hn : H^(j+1) ∣ F
    · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
    exact ih h.lower (by omega) hn

theorem Supply.auxiliary (h : Supply T y a w a (brief k T y a) σ)
    (hp : Prior D T y a w r t z) (hH : TypeCap H b u) (hd : pderiv 3 H ≠ 0)
    (hc : IsRelPrime D H) (ha : a ≤ 2130706433)
    (hs : (occupancy a w b u r t z a:ℚ) < σ) :
    aux k T y a H := by
  obtain ⟨j,hj,F,hF,hn⟩ := h.extra hp hH hc hs
  exact hF.extract hH.prime hd (hj.trans_le ha) hn

theorem aux.subset (h : aux k T y a H) (hS : S ⊆ T) :
    aux k S y a H := by
  obtain ⟨F,hF,h₁,h₂,h₂',h₃⟩ := h
  exact ⟨F,hF,h₁,h₂,h₂',fun x hx => h₃ x (hS hx)⟩

end Aster71.Layers
end
end

/- AsterLowerCount71 -/
section
/-! A single upper bound for both projected indices, with
room to charge the worst allowed first degree in the test. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]

def projectedCost (b u : ℚ) (s v : ℕ) :=
  (planeFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4

theorem TypeCap.lower_count
    (hc : TypeCap R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (h₀ : ShortEq k R)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hu : 0 < u₀) (h3 : 3 ∉ R.vars)
    (hb : b₀ ≤ y) (hdeg : y ≤ 229) (hs : 2*(y-1) ≤ s)
    (hv : 2*u₀-1 ≤ v₀) (hw : v₀ < s) :
    (T.card:ℚ) ≤ projectedCost y u₀ s v₀ := by
  obtain ⟨i,hi,ha⟩ := hc.active_last
  have hi' := hc.variable_pos hu ha
  have hne : i ≠ 3 := by rintro rfl;exact h3 hi
  have h₃ : i < 3 := by fin_cases i <;> first | decide | contradiction
  let B₀ := scalarBox (6*s) v₀ (by omega) (by omega)
  have hR : Room B₀ := ⟨standard _ _,show 6*v₀ < 6*s by omega,dvd_mul_right _ _⟩
  have hsp : Speeds B₀ 6 s v₀ :=
    ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
  have hl := (hc.model hR).thin hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
  refine hl.trans ?_
  change ((planeFee s v₀:ℚ)/(6:ℚ)^2) * mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3 ≤ _
  unfold mixed projectedCost
  push_cast
  have hb' : (b₀:ℚ) ≤ y := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (planeFee s v₀) : (0:ℚ) ≤ _)]

end Census
end Aster71
end
end

/- AsterSetup71 -/
section
/-! The general setup works after extension of scalars. The physical setup retains both scales and the constant subfield. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def longSum : ℚ := 44370206545783627154404722/46313
def shortSum : ℚ := 16738904776322511996/46313

structure Setup (f : Family) (y : K → Coord → E) where
  basis : f.Basis
  rate : Rate
  rates : rate.Valid basis.d
  ι : K →+* E
  base : E
  d : Derivation ℤ E E
  jets : JetData f ι base d y f.labels 3 2130706433
  supply : Supply f.labels y 144500 63000 144500 (fun _ _ => True) longSum

structure Concrete (k : Type) [Field k] [Algebra (Polynomial k) E]
    (f : Family) (y : K → Coord → E) extends Setup f y where
  base_eq : base = algebraMap (Polynomial k) E Polynomial.X
  properties : PhysicalBase k d ι 2130706433
  supply' : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) shortSum

structure Incidence (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop extends TypeCap H b u where
  inside : S ⊆ f.labels
  nonempty : S.Nonempty
  vanishes : ∀ z ∈ S,eval (y z) H = 0

structure Full (f : Family) (y : K → Coord → E)
    (H : MvPolynomial Coord E) (b u : ℕ) (S : Finset K) : Prop
    extends Incidence f y H b u S where
  active : 3 ∈ H.vars
  small : b ≤ 229

theorem Incidence.restrict (h : Incidence f y H b u T) (hS : S ⊆ T) (hne : S.Nonempty) :
    Incidence f y H b u S :=
  ⟨h.toTypeCap,hS.trans h.inside,hne,fun z hz => h.vanishes z (hS hz)⟩

theorem Concrete.jets_at (g : Concrete k f y) (hS : S ⊆ f.labels) :
    JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433 := by
  rw [←g.base_eq]
  exact g.jets.sub hS le_rfl

theorem Incidence.projected (h : Incidence f y H b u T) (g : Concrete k f y)
    (hpoly : PolyBox k q H) (hq : q ≤ 1100000000)
    (hu : 0 < u) (h₀ : 3 ∉ H.vars) (hb : b ≤ m) (hm : m ≤ 229)
    (hw : 2*u-1 < 2*(m-1)) :
    (T.card:ℚ) ≤ projectedCost m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)) :=
  h.toTypeCap.lower_count (g.jets_at h.inside) g.rates g.properties
    (hpoly.short hq (h.degree.le.trans (hb.trans hm)))
    h.nonempty h.vanishes hu h₀ hb hm le_rfl le_rfl hw

namespace Full
variable (h : Full f y H b u T)
include h

theorem restrict (hS : S ⊆ T) (hne : S.Nonempty) : Full f y H b u S :=
  ⟨h.toIncidence.restrict hS hne,h.active,h.small⟩

theorem low : 3 ≤ u := h.mem_index h.active

theorem derivative : pderiv 3 H ≠ 0 :=
  active_partial (h.degree.le.trans_lt (h.small.trans_lt (by decide : 229 < 2130706433))) h.active

theorem unit (g : Setup f y) (hg : Gauge B b u l s) :
    B.Scene H T y (fun _ => 1) (117300^2/(l:ℚ)^2) (117300/(l:ℚ)) :=
  (hg.band h.toTypeCap h.active).unit g.rates (by decide)
    (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty

end Full
end Aster71.Layers
end
end

/- AsterCuts71 -/
section
/-! Uniform cut, mandatory power, and graph estimates in the original slope. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def slice (b u a w : ℕ) : ℚ :=
  (117300^2/720)*costM b u (originRate b u) a w

def discard (b u : ℕ) : ℚ := slice b u b u

theorem Gauge.convert (h : Gauge B b u l (originRate b u)) (a w : ℕ) :
    (117300^2/(l:ℚ)^2)*mixed B.a B.b b u a w = slice b u a w := by
  rw [slice,←h.mixed_eq,←renormalize h.speed.pos]
  ring

theorem slice_pos (hu : 3 ≤ u) (hb : b ≤ 229) (a w : ℕ) : 0 ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge hu hb
  rw [slice,←hg.mixed_eq]
  exact mul_nonneg (by positivity) (charge_nonneg hg.toRoom ..)

namespace Full
variable (h : Full f y H b u T)
include h

theorem singular (g : Setup f y) :
    ((T.filter (fun z => eval (y z) (pderiv 3 H) = 0)).card:ℚ) ≤ discard b u := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  exact ((h.model hg.toRoom).derivative_bound (h.unit g hg) h.derivative).trans_eq
    (hg.convert ..)

theorem intersection (g : Setup f y) (hG : G ∈ flat.frame E a w) (hn : ¬H ∣ G)
    (hh : ∀ z ∈ T,eval (y z) G = 0) :
    (T.card:ℚ) ≤ slice b u a w := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [←cap_eq hg.toStandard] at hG
  have he := (h.model hg.toRoom).portion_bound (h.unit g hg)
    (fun h' => hn (Ideal.mem_span_singleton.mp h')) hG
  rw [filter_true_of_mem hh,hg.convert] at he
  exact he

theorem prior (g : Setup f y)
    (hh : slice b u a w < ((z:ℚ)+1)*((T.card:ℚ)-discard b u)) :
    Prior H f.labels y a w b u z := by
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  apply Prior.of_model (h.model hg.toRoom) (h.unit g hg) h.derivative h.inside
  rw [hg.convert,hg.convert]
  exact hh

theorem graph_count (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 18) (hv : 0 < v) (hv' : v ≤ 3) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A)
    (h₂ : pderiv 2 (pderiv 3 H) ≠ 0 → 3 ≤ v → secondCost m v ≤ A) :
    (T.card:ℚ) ≤ 564400000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_count g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' hy hw h.derivative hF h₁ h₂

end Full
end Aster71.Layers
end
end

/- AsterAfford71 -/
section
/-! Connection from checked width intervals to the actual size of a factor, using either one or two physical scales. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

def Plain (b u r t z n : ℕ) :=
  Licensed 144500 63000 b u r t z n (117300^2) longSum

def tierFee (u : ℕ) : ℕ :=
  if 15 ≤ u ∧ u ≤ 98 then max (Trace.price (vRate u)) 6102549800 else 7660000000

theorem tier_pos (u : ℕ) : 0 < (tierFee u:ℚ) := by
  unfold tierFee
  split
  · unfold Trace.price Trace.buffer
    positivity
  norm_num

def Afford (b u r t z n : ℕ) :=
  Plain b u r t z n ∨
    ((occupancy 7619 3284 b u r t z 7619:ℚ) < shortSum ∧
      Licensed 144500 63000 b u r t z n (tierFee u) longSum)

theorem Incidence.coprime (h : Incidence f y H b u T)
    (hd : ∀ z ∈ T,eval (y z) D ≠ 0) : IsRelPrime D H := by
  apply IsRelPrime.symm
  apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rintro ⟨G,rfl⟩
  obtain ⟨z,hz⟩ := h.nonempty
  exact hd z hz (by rw [map_mul,h.vanishes z hz,zero_mul])

namespace Full
variable (h : Full f y H b u T)
include h

theorem plain (g : Setup f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Plain b u r t z n) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem afford (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : Afford b u r t z n) :
    T.card < n := by
  rcases he with he|⟨hs₀,he⟩
  · exact h.plain g.toSetup hp hd ha h₀ he
  have hx := g.supply'.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (tier_pos u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  refine hb.scene g.rates (by decide) hj ho hw (tier_pos u).le ?_
  unfold tierFee
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    have hs' := hb.small
    refine (hj.wide_reduced (cut:=false) hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hb.small hu.2 hb.prime hR hm
      ⟨F,hF,hdeg.trans (by decide),hfw,(by simp),hsf,hv⟩).mono ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Trace.fresh_le _ _).trans (le_max_left _ _))) (by positivity)
  exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Aster71.Layers
end
end

/- AsterPaired71 -/
section
/-! The two degrees of a foreign prime together cost at most half of the original pair. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem mapped_degree (ι : E →+* L) (H : MvPolynomial Coord E) :
    (MvPolynomial.map ι H).totalDegree = H.totalDegree := by
  rw [totalDegree,totalDegree,support_map_of_injective _ ι.injective]

theorem mapped_index (ι : E →+* L) (H : MvPolynomial Coord E) :
    idx (MvPolynomial.map ι H) = idx H := by
  unfold idx weightedTotalDegree
  rw [support_map_of_injective _ ι.injective]

theorem paired (h : TypeCap H b u) (hp : TypeCap P n m)
    (hd : P ∣ ρ H) (hn : ¬Prime (ρ H)) :
    2*n ≤ b ∧ 2*m ≤ u ∧
      ∃ Q : MvPolynomial Coord L,TypeCap Q n m ∧ Q ∣ ρ H ∧ ¬P ∣ Q := by
  obtain ⟨g,hg⟩ := moved h.prime hp.prime hd hn
  have hq : Prime (twist g P) := (MulEquiv.prime_iff _).mpr hp.prime
  have ht : TypeCap (twist g P) n m := ⟨hq,
    (mapped_degree g.toRingEquiv.toRingHom P).trans hp.degree,
    (mapped_index g.toRingEquiv.toRingHom P).trans hp.index⟩
  have h₀ := Covers.base hd g
  have hc := hp.prime.irreducible.isRelPrime_iff_not_dvd.mpr hg
  have hr := hc.mul_dvd hd h₀
  obtain ⟨W,hw⟩ := hr
  have hl := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hw' : W ≠ 0 := right_ne_zero_of_mul (hw ▸ hl)
  have hp' := mul_ne_zero hp.prime.ne_zero hq.ne_zero
  have h₁ := (mapped_degree (algebraMap E L) H).trans h.degree
  have h₂ := (mapped_index (algebraMap E L) H).trans h.index
  rw [hw,totalDegree_mul_of_isDomain hp' hw',
    totalDegree_mul_of_isDomain hp.prime.ne_zero hq.ne_zero,hp.degree,ht.degree] at h₁
  rw [hw,idx,weight_mul _ hp' hw',weight_mul _ hp.prime.ne_zero hq.ne_zero,
    ←idx,←idx,hp.index,ht.index] at h₂
  exact ⟨by omega,by omega,_,ht,h₀,hg⟩

theorem first_factor (h : TypeCap H b u) :
    ∃ P : MvPolynomial Coord L,Prime P ∧ P ∣ ρ H := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero
  have hu : ¬IsUnit (ρ H) := by
    intro hu
    exact h.degree_pos.ne' <| ((mapped_degree (algebraMap E L) H).trans h.degree).symm.trans
      (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  obtain ⟨Q,hQ,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  exact ⟨Q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ,hd⟩

end Aster71.Factors
end
end

/- AsterExtendJets71 -/
section
/-! Extend the diagonal sample jets through a separable algebraic extension using the existing formally smooth lifting lemma. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Koala73.Protocol Layers

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {ι : K →+* E} {w : E} {d : Derivation ℤ E E}

def extended (L : Type) [Field L] [Algebra E L] (y : K → Coord → E) :=
  fun z => extPoint L (y z)

variable (L) in
theorem extend_jets (h : JetData f ι w d y T 3 n) :
    ∃ D : Derivation ℤ L L,JetData f ((algebraMap E L).comp ι)
      (algebraMap E L w) D (extended L y) T 3 n := by
  have := Algebra.FormallyEtale.of_isSeparable E L
  obtain ⟨D,hD⟩ := Koala73.Polar.prolong L d
  let j := algebraMap E L
  refine ⟨D,fun c => ?_,?_,fun i hi => ?_,fun a => ?_,h.inside,?_,fun z hz => ?_,
    fun z hz i hi => ?_⟩
  · rw [RingHom.comp_apply,hD,h.constant,map_zero]
  · rw [hD,h.unit,map_one]
  · simpa only [map_add,map_natCast,map_one] using
      ((map_ne_zero_iff j j.injective).mpr (h.char i hi))
  · simpa only [nodeAt,RingHom.comp_apply,map_sub] using
      ((map_ne_zero_iff j j.injective).mpr (h.fresh a))
  · intro x hx z hz he
    exact h.values hx hz (j.injective he)
  · change algebraMap E L (y z 0) = _
    rw [h.init z hz,translate,translate,←Polynomial.coeff_map,Polynomial.map_taylor,
      Polynomial.map_map]
  change D (algebraMap E L (y z i)) = algebraMap E L (y z _)
  rw [hD,h.aligned z hz i hi]

end Aster71.Factors
end
end

/- AsterLiftSupply71 -/
section
/-! All ambient contact orders and the sum of ranks survive extension of the coefficient field. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Koala73.Protocol Layers Module

variable {f : Family} {y : K → Coord → E} {T : Finset K}
  {V : Submodule E (MvPolynomial Coord E)} {j w : ℕ}

theorem map_around (x : Coord → E) (H : MvPolynomial Coord E) :
    around (extPoint L x) (ρ H) = ρ (around x H) := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [around]
  | add H F ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X H i ih => rw [map_mul,map_mul,ih,map_mul,map_mul];simp [around,extPoint]

theorem map_contact (h : H ∈ thick x j) : ρ H ∈ thick (extPoint L x) j := by
  refine in_thick.mpr fun i hi => ?_
  rw [map_around,coeff_map,in_thick.mp h i hi,map_zero]

def liftSpace (L : Type) [Field L] [Algebra E L] (V : Submodule E (MvPolynomial Coord E)) :=
  Submodule.span L (MvPolynomial.map (algebraMap E L) '' (V : Set (MvPolynomial Coord E)))

theorem lift_stage (h : Stage T y b w j V) :
    Stage T (extended L y) b w j (liftSpace L V) := by
  refine ⟨Submodule.span_le.mpr ?_,fun F hF z hz => ?_⟩
  · rintro _ ⟨G,hG,rfl⟩
    exact Extension.frame _ (h.cap hG)
  have he : liftSpace L V ≤ (thick (extended L y z) j).restrictScalars L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨G,hG,rfl⟩
    exact map_contact (h.contact _ hG z hz)
  exact he hF

theorem full_rank (V : Submodule E (MvPolynomial Coord E)) :
    Box.imageDim ⊥ V = finrank E V := by
  apply (Submodule.equivMapOfInjective _ _ _).finrank_eq.symm
  intro x y h
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_sub (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial Coord E))) _ _).trans
      (sub_eq_zero.mpr h))))

theorem lift_rank (L : Type) [Field L] [Algebra E L] (h : Stage T y b w j V) :
    finrank E V ≤ finrank L (liftSpace L V) := by
  let _ := Submodule.finiteDimensional_of_le h.cap
  let _ := Submodule.finiteDimensional_of_le (lift_stage (L:=L) h).cap
  rw [←full_rank,←full_rank]
  exact Extension.rank bot_le (fun F hF => Submodule.subset_span ⟨_,hF,rfl⟩)

def long_lift (L : Type) [Field L] [Algebra E L] {σ : ℚ} (h : Supply T y b w n (fun _ _ => True) σ) :
    Supply T (extended L y) b w n (fun _ _ => True) σ where
  spaces j := liftSpace L (h.spaces j)
  proper j hj := lift_stage (h.proper j hj)
  rows _ _ := fun F _ => Submodule.subset_span (show True from trivial)
  lower := h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj =>
    lift_rank L (h.proper j (mem_range.mp hj))))

theorem setup_lift (L : Type) [Field L] [Algebra E L] [IsGalois E L] (g : Setup f y) :
    Nonempty (Setup f (extended L y)) := by
  obtain ⟨D,hD⟩ := extend_jets L g.jets
  exact ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩

end Aster71.Factors
end
end

/- AsterLiftPrior71 -/
section
/-! The prescribed factors survive extension of scalars. Coefficientwise linear projections commute with translation and detect ideal membership. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Extension Layers Koala73.Protocol
variable {c : L} {ℓ : L →ₗ[E] E}
  {I : Ideal (MvPolynomial Coord E)} {r t z w j : ℕ}
  {y : K → Coord → E} {T : Finset K}

theorem project_C (ℓ : L →ₗ[E] E) (c : L) :
    project ℓ (MvPolynomial.C c) = MvPolynomial.C (ℓ c) := by
  ext a
  rw [project_coeff,coeff_C,coeff_C]
  split_ifs <;> simp

theorem project_shift (ℓ : L →ₗ[E] E) (x : Coord → E) (F : MvPolynomial Coord L) :
    project ℓ (around (extPoint L x) F) = around x (project ℓ F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [around,project_C]
  | add F G ih ih' => rw [map_add,map_add,ih,ih',map_add,map_add]
  | mul_X F i ih =>
    have he : MvPolynomial.X i = ρ (MvPolynomial.X i) := (map_X ..).symm
    rw [map_mul,he,project_mul,map_mul (around x),map_around,project_mul,ih]

theorem project_contact (h : F ∈ thick (extPoint L x) j) :
    project ℓ F ∈ thick x j := by
  refine in_thick.mpr fun i hi => ?_
  rw [←project_shift,project_coeff,in_thick.mp h i hi,map_zero]

theorem support_project (ℓ : L →ₗ[E] E) (F : MvPolynomial Coord L) :
    (project ℓ F).support ⊆ F.support := by
  intro i hi
  rw [mem_support_iff,project_coeff] at hi
  exact mem_support_iff.mpr (fun h => hi (by rw [h,map_zero]))

theorem projected (h : ∀ ℓ : L →ₗ[E] E,project ℓ F ∈ I) : F ∈ I.map ρ := by
  induction F using WellFounded.induction (measure (fun g : MvPolynomial Coord L =>
    g.support.card)).wf with
  | h F ih =>
    by_cases hF : F = 0
    · rw [hF];exact Ideal.zero_mem _
    obtain ⟨a,ha⟩ := support_nonempty.mpr hF
    obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one E (mem_support_iff.mp ha)
    let U := F.coeff a • ρ (project ℓ F)
    have hu : U ∈ I.map ρ :=
      ((I.map ρ).restrictScalars L).smul_mem (F.coeff a) (Ideal.mem_map_of_mem _ (h ℓ))
    have hs : (F-U).support ⊂ F.support := by
      constructor
      · intro i hi
        by_contra hn
        apply mem_support_iff.mp hi
        unfold U
        rw [coeff_sub,coeff_smul,coeff_map,project_coeff,
          notMem_support_iff.mp hn]
        simp
      intro he
      apply mem_support_iff.mp (he ha)
      unfold U
      rw [coeff_sub,coeff_smul,coeff_map,project_coeff,hℓ,map_one,smul_eq_mul,mul_one,sub_self]
    have hh : F-U ∈ I.map ρ := by
      refine ih _ (Finset.card_lt_card hs) ?_
      intro d
      unfold U
      rw [map_sub,project_smul]
      exact I.sub_mem (h d) ((I.restrictScalars E).smul_mem _ (h ℓ))
    exact (sub_add_cancel F U) ▸ (I.map ρ).add_mem hh hu

theorem lift_prior [IsGalois E L] (h : Prior D T y b w r t z) :
    Prior (ρ D) T (extended L y) b w r t z := by
  have hn := (map_ne_zero_iff ρ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.ne
  refine ⟨hn,h.degree.trans_eq (mapped_degree _ _).symm,h.index.trans_eq
    (mapped_index _ _).symm,fun {j F} hF hc => ?_⟩
  rw [←map_pow,←Ideal.mem_span_singleton,←Set.image_singleton,←Ideal.map_span]
  apply projected
  intro ℓ
  apply Ideal.mem_span_singleton.mpr
  obtain ⟨h₁,h₂⟩ := flat.mem_frame.mp hF
  exact h.divides (flat.mem_frame.mpr
    ⟨h₁.via (support_project ℓ F),h₂.via (support_project ℓ F)⟩)
    (fun x hx => project_contact (hc x hx))

end Aster71.Factors
end
end

/- AsterForeign71 -/
section
/-! Transfer of the active partial and the two simultaneous equations for an irreducible factor over a separable closure. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

open Layers Koala73.Protocol
variable [Infinite E] [Infinite L] [IsSepClosed L] [CharP L 2130706433] [CharP E 2130706433]
  {f : Family} {y : K → Coord → E} {T : Finset K}

theorem active (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hx : pderiv 3 H ≠ 0) : 3 ∈ P.vars := by
  have hm : pderiv 3 (ρ H) ≠ 0 := by
    rw [pderiv_map]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hx
  by_contra hn
  have hv := pderiv_eq_zero_of_notMem_vars hn
  apply partial_out hm
  apply Ideal.mem_span_singleton.mpr
  apply all_conjugates hH hp hd
  intro g
  obtain ⟨R,hr⟩ := Covers.base hd g
  have he : pderiv 3 (twist g P) = 0 := by
    rw [twist,mapEquiv_apply,pderiv_map,hv,map_zero]
  rw [hr,pderiv_mul,he,zero_mul,zero_add]
  exact dvd_mul_right ..

theorem accessible (hp : Prime P) (hd : pderiv 3 P ≠ 0) :
    Accessible (Ideal.span {P}) := by
  obtain ⟨x,hx⟩ := Projection.simple_point hp hd
  refine ⟨Ideal.isPrime_span_singleton_of_prime hp,⟨P,hp.ne_zero,rfl⟩,L,
    inferInstance,inferInstance,x,?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  have he : MvPolynomial.map (algebraMap L L) P = P := by
    ext a
    rw [coeff_map]
    rfl
  rw [he]
  exact hx

theorem full (h : Full f y H b u T) (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) :
    Full f (extended L y) P n m T := by
  have h₀ := h.small
  exact ⟨⟨hp,h.inside,h.nonempty,fun x hx => through h.prime hp.prime hd (h.vanishes x hx)⟩,
    active h.prime hp.prime hd h.derivative,by omega⟩

theorem two_cost (h : Full f y H b u T) (g : Setup f y)
    (hp : TypeCap P n m) (hd : P ∣ ρ H)
    (hl : 2*n ≤ b) (hq : TypeCap Q n m) (hq' : Q ∣ ρ H) (he : ¬P ∣ Q) :
    (T.card:ℚ) ≤ discard n m := by
  obtain ⟨g'⟩ := setup_lift L g
  exact (full h hp hd hl).intersection g' (flat_mem.mpr ⟨hq.degree.le,hq.index.le⟩) he
    (fun z hz => through h.prime hq.prime hq' (h.vanishes z hz))

end Aster71.Factors
end
end

/- AsterTrial71 -/
section
/-! Numerical requirements on an entire test. The width limits specify exactly where a further argument may be needed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors

structure Trial where
  c : ℕ
  r : ℕ
  t : ℕ
  z : ℕ
  limits : List ℕ
deriving DecidableEq

namespace Trial
variable {W : Trial}

def price (W : Trial) (u : ℕ) := W.c*u*1000000000000
def limit (W : Trial) (u : ℕ) := W.limits[u-3]?.getD 0
def width (W : Trial) := 229-W.r

def Conditions (W : Trial) (b u : ℕ) :=
  3 ≤ u ∧ u ≤ 3*b ∧ b+W.r ≤ 229 ∧ u+W.t ≤ 98

structure Checked (W : Trial) : Prop where
  rate : 0 < W.c
  project : ∀ u : ℕ,0 < u → u+W.t ≤ 98 →
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u
  localPrice : ∀ b u, W.Conditions b u → W.limit u < b →
    Afford b u W.r W.t W.z (W.price u)
  foreign : ∀ b u,3 ≤ u → u ≤ 3*b → 2*b+W.r ≤ 229 → 2*u+W.t ≤ 98 →
    discard b u < W.price (2*u) ∨ Plain b u W.r W.t W.z (W.price (2*u))

theorem price_mono (W : Trial) (hu : u ≤ v) : W.price u ≤ W.price v :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)

theorem price_add (W : Trial) (u v : ℕ) : W.price (u+v) = W.price u + W.price v := by
  unfold price
  ring

theorem Checked.positive (h : Checked W) (hu : 0 < u) : 0 < W.price u := by
  have := h.rate
  unfold price
  positivity

theorem Checked.full (h : Checked W) (g : Concrete k f y)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hh : Incidence f y H b u T) (hu : 0 < u)
    (hb : b+W.r ≤ 229) (hw : u+W.t ≤ 98) (hx : W.price u ≤ T.card) :
    Full f y H b u T := by
  refine ⟨hh,?_,by omega⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.project u hu hw
  exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
    (show b ≤ W.width by unfold width;omega) (Nat.sub_le ..) h₁))

end Trial
end Aster71.Layers
end
end

/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

open Factors
namespace Trial.Checked
variable {W : Trial}
  {L : Type} [Field L] [Algebra E L] [IsGalois E L] [IsSepClosed L]
  [CharP L 2130706433] [Infinite L]

local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)

theorem descent (h : W.Checked) (g : Setup f y) (hh : Full f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hb : b+W.r ≤ 229) (hw : u+W.t ≤ 98) (hx : W.price u ≤ T.card) :
    Prime (ρ H) := by
  by_contra hn
  obtain ⟨P,hP,hp'⟩ := first_factor (L:=L) hh.toTypeCap
  have ht : TypeCap P P.totalDegree (idx P) := ⟨hP,rfl,rfl⟩
  obtain ⟨hb',hu',Q,hQ,hq,hq'⟩ := paired hh.toTypeCap ht hp' hn
  have hg := Factors.full hh ht hp' hb'
  have hx' := (W.price_mono hu').trans hx
  rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) with he|he
  · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
  obtain ⟨g'⟩ := setup_lift L g
  have hd' (x) (h₀ : x ∈ T) : eval (extended L y x) (ρ D) ≠ 0 := by
    rw [extended,eval_base]
    exact (map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
  exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
    (accessible hP hg.derivative) (h.positive (by have := hg.low;omega)) he)

theorem focus (h : W.Checked) (g : Concrete k f y) (hh : Incidence f y H b u T)
    (hp : Prior D f.labels y 144500 63000 W.r W.t W.z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (hu : 0 < u) (hb : b+W.r ≤ 229) (hw : u+W.t ≤ 98)
    (hF : PolyBox k m H) (hm : m ≤ 1100000000)
    (hx : W.price u ≤ T.card) :
    Full f y H b u T ∧ Accessible (Ideal.span {H}) ∧ b ≤ W.limit u := by
  have hf := h.full g hF hm hh hu hb hw hx
  let L := SeparableClosure E
  let _ : Infinite L := Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
  let _ : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap E L).injective _
  have hL := h.descent (L:=L) g.toSetup hf hp hd hb hw hx
  have ha := Accessible.of_map hh.prime hL hf.derivative
  refine ⟨hf,ha,le_of_not_gt fun hn => ?_⟩
  exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
    (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))

end Trial.Checked
end Aster71.Layers
end
end

/- AsterLocalPrime71 -/
section
/-! A physical prime of positive jet degree remains prime over the rational function field. Its divisibility also contracts. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev den (k : Type) [Field k] :=
  (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))

theorem base_inj : Function.Injective toE :=
  MvPolynomial.map_injective _ (IsFractionRing.injective ..)

theorem base_ne (h : H ≠ 0) : toE H ≠ 0 := (map_ne_zero_iff _ base_inj).mpr h

theorem base_support (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).support = H.support := support_map_of_injective _ (IsFractionRing.injective ..)

theorem base_degree (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).totalDegree = H.totalDegree := by rw [totalDegree,totalDegree,base_support]

def index (H : MvPolynomial Coord (Polynomial k)) := weightedTotalDegree Fin.val H

theorem base_index (H : MvPolynomial Coord (Polynomial k)) :
    idx (toE H) = index H := by
  unfold idx index weightedTotalDegree
  rw [base_support]

theorem disjoint (h : 0 < H.totalDegree) :
    Disjoint (den k : Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hh
  have hn : MvPolynomial.C p ≠ (0 : MvPolynomial Coord (Polynomial k)) :=
    (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
  obtain ⟨F,hF⟩ := Ideal.mem_span_singleton.mp hh
  have h' : H*F ≠ 0 := hF ▸ hn
  have he := congrArg MvPolynomial.totalDegree hF
  rw [totalDegree_C,totalDegree_mul_of_isDomain
    (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
  omega

theorem local_prime (h : Prime H) (hd : 0 < H.totalDegree) : Prime (toE H) := by
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
  exact (Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp

theorem local_dvd (h : Prime H) (hd : 0 < H.totalDegree) :
    toE H ∣ toE F ↔ H ∣ F := by
  have hc := IsLocalization.under_map_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton] at hc
  rw [←Ideal.mem_span_singleton,←Ideal.mem_span_singleton,←hc]
  rfl

end Aster71.Raw
end
end

/- AsterWide71 -/
section
/-! Introduce the physical variable as an additional monomial coordinate. This makes the exact weighted physical height a weighted total degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..

theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']

theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]

def wide : MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k :=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip

theorem wide_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n) = (F.coeff a).coeff n := by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a = _
  rw [AlgEquiv.apply_symm_apply]

theorem wide_ne (h : F ≠ 0) : wide F ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp

def weight (d : ℕ) (i : Option Coord) := i.elim 1 (fun _ => d)

theorem weight_eq (d n : ℕ) (a : Coord →₀ ℕ) :
    Finsupp.weight (weight d) (a.optionElim n) = n + d*a.degree := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
    Finsupp.weight_eq_sum]
  simp only [weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
    Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
  exact congrArg (n+·) (sum_congr rfl (fun i _ => Nat.mul_comm ..))

end Aster71.Raw
end
end

end
end AgMerge_Arc020

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterAltitude71 -/
section
/-! Exact physical heights, with the sharp lower bound supplied by a highest jet monomial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def altitude (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :=
  weightedTotalDegree (weight d) (wide F)

theorem altitude_iff :
    altitude d F ≤ m ↔ Height d m F := by
  rw [altitude,cap_equiv]
  constructor
  · intro h a ha
    have hp : F.coeff a ≠ 0 := mem_support_iff.mp ha
    have hi : a.optionElim (F.coeff a).natDegree ∈ (wide F).support := by
      rw [mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa only [weight_eq] using h _ hi
  intro h a ha
  have hx := mem_support_iff.mp ha
  conv at hx => lhs;rw [←Finsupp.optionElim_some a,wide_coeff]
  have hn : F.coeff a.some ≠ 0 := by
    intro hz
    exact hx (by rw [hz,Polynomial.coeff_zero])
  have hn' := h _ (mem_support_iff.mpr hn)
  rw [←Finsupp.optionElim_some a,weight_eq]
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'

theorem ceiling (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :
    Height d (altitude d F) F :=
  altitude_iff.mp le_rfl

theorem altitude_mul (hF : F ≠ 0) (hG : G ≠ 0) (d : ℕ) :
    altitude d (F*G) = altitude d F + altitude d G := by
  unfold altitude
  rw [map_mul,weight_mul _ (wide_ne hF) (wide_ne hG)]

theorem altitude_mono (hd : d ≤ n) (F : MvPolynomial Coord (Polynomial k)) :
    altitude d F ≤ altitude n F := by
  apply altitude_iff.mpr
  intro i hi
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _).trans (ceiling n F i hi)

theorem altitude_degree (d : ℕ) (hF : F ≠ 0) :
    d*F.totalDegree ≤ altitude d F := by
  obtain ⟨i,hi,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
    (fun x => x.sum fun _ a => a)
  rw [totalDegree,he]
  have h₀ := ceiling d F i hi
  exact (Nat.le_add_left _ _).trans h₀

theorem altitude_factors (d : ℕ) (hF : F ≠ 0) (hH : H ∣ F) :
    altitude d H ≤ altitude d F := by
  obtain ⟨G,rfl⟩ := hH
  rw [altitude_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)]
  exact Nat.le_add_right ..

end Aster71.Raw
end
end

/- AsterSeed71 -/
section
/-! A short physical polynomial and its factors over the polynomial ring, with both jet degrees and exact physical heights. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

theorem index_mul (hf : F ≠ 0) (hg : G ≠ 0) : index (F*G) = index F+index G := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),map_mul,idx,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (base_index F) (base_index G)

theorem index_le_degree (F : MvPolynomial Coord (Polynomial k)) :
    index F ≤ 3*F.totalDegree := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),←base_degree (E:=L) F]
  exact idx_le _

theorem degree_factor (hr : R ≠ 0) (h : H ∣ R) : H.totalDegree ≤ R.totalDegree := by
  obtain ⟨G,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

theorem index_factor (hr : R ≠ 0) (h : H ∣ R) : index H ≤ index R := by
  obtain ⟨G,rfl⟩ := h
  rw [index_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

structure Seed (f : Family) (y : K → Coord → E)
    (R : MvPolynomial Coord (Polynomial k)) : Prop where
  ne : R ≠ 0
  degree : R.totalDegree ≤ 229
  order : index R ≤ 98
  height : altitude 132040 R < 170*178353
  vanishes : ∀ z ∈ f.labels,eval (y z) (toE R) = 0
  count : 250590000000000000 = f.labels.card

structure Atom (R H : MvPolynomial Coord (Polynomial k)) : Prop where
  prime : Prime H
  divides : H ∣ R
  positive : 0 < index H

namespace Atom
variable (h : Atom R H)
include h

theorem degree_pos : 0 < H.totalDegree := by
  have := index_le_degree H
  have := h.positive
  omega

theorem typeCap : TypeCap (toE H) H.totalDegree (index H) :=
  ⟨local_prime h.prime h.degree_pos,base_degree _,base_index _⟩

theorem short_height (hr : Seed f y R) : altitude 132040 H < 170*178353 :=
  (altitude_factors _ hr.ne h.divides).trans_lt hr.height

theorem box (hr : Seed f y R) : PolyBox k (170*178353) (toE H) :=
  polyBox_map (altitude_iff.mp (h.short_height hr).le)

theorem degree (hr : Seed f y R) : H.totalDegree ≤ 229 :=
  (degree_factor hr.ne h.divides).trans hr.degree

theorem bound (hr : Seed f y R) : index H ≤ 98 :=
  (index_factor hr.ne h.divides).trans hr.order

theorem short (hr : Seed f y R) : ShortEq k (toE H) :=
  (h.box hr).short (by decide) ((base_degree H).le.trans (h.degree hr))

end Atom
end Aster71.Raw
end
end

/- AsterContactBox71 -/
section
/-! Physical polynomials in ordinary jet coordinates, with an optional cap on the third exponent. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

abbrev Shape := Coord →₀ ℕ
abbrev Form (k : Type) [Field k] := MvPolynomial Coord (Polynomial k)

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def ord (x : Shape) := Finsupp.weight Fin.val x

theorem ord_eq (x : Shape) : ord x = x 1 + 2*x 2 + 3*x 3 := by
  rw [ord,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul]
  omega

theorem deg_eq (x : Shape) : x.degree = x 0+x 1+x 2+x 3 := by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,add_assoc]

def entries (a w l : ℕ) : Finset Shape :=
  (flat.region a w).toFinset.filter (fun x => x 3 ≤ l)

theorem entry : x ∈ entries a w l ↔ x.degree ≤ a ∧ ord x ≤ w ∧ x 3 ≤ l := by
  rw [entries,mem_filter,Set.mem_toFinset]
  unfold Box.region
  rw [Set.mem_ofPred_eq,flat_standard.first,flat_standard.second,←Finsupp.degree_eq_weight_one]
  unfold ord
  tauto

def box (k : Type) [Field k] (a w l : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(entries a w l) : Set Shape)).restrictScalars k

theorem mem_box : F ∈ box k a w l ↔ ∀ x ∈ F.support,x ∈ entries a w l :=
  mem_restrictSupport_iff (Polynomial k)

theorem box_mono {a' w' l' : ℕ} (ha : a ≤ a') (hw : w ≤ w') (hl : l ≤ l') :
    box k a w l ≤ box k a' w' l' := by
  intro F hF
  refine mem_box.mpr fun x hx => ?_
  obtain ⟨hb,hi,hj⟩ := entry.mp (mem_box.mp hF x hx)
  exact entry.mpr ⟨hb.trans ha,hi.trans hw,hj.trans hl⟩

theorem full_box : F ∈ box k a w w ↔ F.totalDegree ≤ a ∧ Raw.index F ≤ w := by
  rw [mem_box,totalDegree,Raw.index,weightedTotalDegree,Finset.sup_le_iff,Finset.sup_le_iff]
  constructor
  · intro h
    exact ⟨fun x hx => (entry.mp (h x hx)).1,fun x hx => (entry.mp (h x hx)).2.1⟩
  rintro ⟨ha,hw⟩ x hx
  have hi : ord x ≤ w := hw _ hx
  exact entry.mpr ⟨ha _ hx,hi,by rw [ord_eq] at hi;omega⟩

end Aster71.Contact
end
end

/- AsterContactTube71 -/
section
/-! Local contact in ordinary derivative coordinates. The four output variables encode V, −W/2, R/6 and the remainder. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def localX (α : k) := Polynomial.X - Polynomial.C α
def lineX (α : k) : Form k := cc (localX α)

theorem lineX_ne (α : k) : lineX α ≠ 0 :=
  (map_ne_zero_iff _ (C_injective _ _)).mpr (Polynomial.X_sub_C_ne_zero α)

def lead (α : k) : Form k :=
  lineX α*xx 0 + lineX α^2*xx 1 + lineX α^3*xx 2 + lineX α^4*xx 3

def unitJet (α : k) : Jet (Form k) :=
  ⟨lineX α,lead α,xx 0,-xx 1,xx 2⟩

theorem contact (α : k) : (unitJet α).Hit := by
  constructor
  · refine ⟨xx 0 + lineX α*xx 1 + lineX α^2*xx 2 + lineX α^3*xx 3,?_⟩
    simp only [unitJet,lead]
    ring
  · refine ⟨xx 1 + lineX α*xx 2 + lineX α^2*xx 3,?_⟩
    simp only [Jet.L,unitJet,lead]
    ring
  · refine ⟨xx 2 + lineX α*xx 3,?_⟩
    simp only [Jet.M,Jet.L,unitJet,lead]
    ring
  · refine ⟨xx 3,?_⟩
    simp only [Jet.N,Jet.M,Jet.L,unitJet,lead]
    ring

def tube (α β : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2]

theorem tube_C (α β : k) (P : Polynomial k) : tube α β (cc P) = cc P :=
  algHom_C _ _

theorem tube_X (α β : k) (i : Coord) : tube α β (xx i) =
    ![cc (Polynomial.C β)+lead α,xx 0,-2*xx 1,6*xx 2] i :=
  aeval_X _ _

def transfer (α β : k) : Form k →ₗ[k] Form k :=
  (tube α β).toLinearMap.restrictScalars k

theorem transfer_eq (α β : k) (F : Form k) : transfer α β F = tube α β F := rfl

def closed (α : k) (m : ℕ) : Ideal (Form k) :=
  Ideal.span {lineX α^m}

def channel (α β : k) (m : ℕ) : Form k →ₗ[k] (Form k ⧸ closed α m) :=
  (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap.comp (transfer α β)

theorem channel_ker :
    F ∈ LinearMap.ker (channel α β m) ↔ lineX α^m ∣ tube α β F := by
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk (closed α m) (tube α β F) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]

end Aster71.Contact
end
end

/- AsterColumns71 -/
section
/-! Count the selected low contact columns; the later-column elimination will show they span. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def loss (w l m : ℕ) (x : Shape) :=
  Tickets.fee w l m (x 0) (x 1) (x 2) (x 3)

def shifted (a w l m : ℕ) :=
  (entries a w l).sigma (fun x => range (loss w l m x))

def cost (a w l m : ℕ) :=
  ∑ x ∈ entries a w l,loss w l m x

theorem card_shifted (a w l m : ℕ) : (shifted a w l m).card = cost a w l m := by
  simp [shifted,card_sigma,cost]

abbrev Image (α : k) (m : ℕ) := Form k ⧸ closed α m

def project (α : k) (m : ℕ) : Form k →ₗ[k] Image α m :=
  (Ideal.Quotient.mkₐ k (closed α m)).toLinearMap

theorem project_zero : project α m F = 0 ↔ lineX α^m ∣ F := by
  change Ideal.Quotient.mk (closed α m) F = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,closed,Ideal.mem_span_singleton]

def col (α : k) (m : ℕ) (x : Shape) (i : ℕ) : Image α m :=
  project α m ((unitJet α).raw i (x 0) (x 1) (x 2) (x 3))

def selected (α : k) (a w l m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(shifted a w l m) => col α m j.val.1 j.val.2)

instance finite_selected : Module.Finite k (selected α a w l m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem selected_bound (α : k) (a w l m : ℕ) :
    finrank k (selected α a w l m) ≤ cost a w l m := by
  rw [selected,←card_shifted,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem col_mem (hx : x ∈ entries a w l) (hi : i < loss w l m x) (α : k) :
    col α m x i ∈ selected α a w l m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

end Aster71.Contact
end
end

/- AsterColumnSpan71 -/
section
/-! Projection onto the required homogeneous part enforces the first cap throughout ticket elimination. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.Halyard71

theorem line_hom (α : k) (n : ℕ) : IsHomogeneous (lineX α^n) 0 := by
  simpa only [zero_mul,lineX] using (isHomogeneous_C (σ:=Coord) (localX α)).pow n

theorem lead_hom (α : k) : IsHomogeneous (lead α) 1 := by
  have h₀ : IsHomogeneous (lineX α) 0 := isHomogeneous_C Coord _
  unfold lead
  exact (((h₀.mul (isHomogeneous_X (Polynomial k) _)).add
    ((line_hom α 2).mul (isHomogeneous_X (Polynomial k) _))).add
      ((line_hom α 3).mul (isHomogeneous_X (Polynomial k) _))).add ((line_hom α 4).mul (isHomogeneous_X (Polynomial k) _))

theorem raw_hom (α : k) (h a b c d : ℕ) :
    IsHomogeneous ((unitJet α).raw h a b c d) (a+b+c+d) := by
  have hv : IsHomogeneous ((unitJet α).v) 1 := isHomogeneous_X (Polynomial k) _
  have hw : IsHomogeneous ((unitJet α).w) 1 := (isHomogeneous_X (Polynomial k) _).neg
  have hz : IsHomogeneous ((unitJet α).z) 1 := isHomogeneous_X (Polynomial k) _
  simpa only [Jet.raw,unitJet,one_mul,zero_add] using
    ((((line_hom α h).mul ((lead_hom α).pow a)).mul (hv.pow b)).mul (hw.pow c)).mul (hz.pow d)

theorem raw_mem (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) : project α m ((unitJet α).raw h a b c d) ∈ selected α n w l m := by
  let q := a+b+c+d
  let U := (selected α n w l m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  have hz : ∀ v, (unitJet α).t^m ∣ v → v ∈ V := by
    intro v hv
    change project α m (homogeneousComponent q v) ∈ selected α n w l m
    have hh : project α m (homogeneousComponent q v) = 0 := by
      rw [project_zero]
      change lineX α^m ∣ v at hv
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro i
      rw [coeff_homogeneousComponent]
      split
      · exact hv i
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → h < Tickets.fee w l m a b c d →
      (unitJet α).raw h a b c d ∈ V := by
    intro h a b c d hw hd hh
    change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ selected α n w l m
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      exact col_mem (x:=vec a b c d) (entry.mpr
        ⟨by rw [deg_eq];exact he ▸ ha,by rw [ord_eq];exact hw,hd⟩) hh α
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.reduce (h:=h) (a:=a) (contact α) hz hs hw hd
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ selected α n w l m at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

end Aster71.Contact
end
end

/- AsterColumnLift71 -/
section
/-! Scalar multiples, translation in the zeroth jet, and arbitrary physical polynomial coefficients. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem inner_smul (β : k) (F : Form k) :
    β • F = cc (Polynomial.C β)*F := by
  rw [Algebra.smul_def]
  rfl

theorem raw_succ (α : k) (h a b c d : ℕ) :
    (unitJet α).raw (h+1) a b c d = lineX α*(unitJet α).raw h a b c d := by
  simp only [unitJet,Jet.raw,pow_succ]
  ring

theorem raw_multiple (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ selected α n w l m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_mem α h m ha hw hd)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_multiple (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      selected α n w l m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_multiple α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

end Aster71.Contact
end
end

/- AsterLocalUpper71 -/
section
/-! The local map on the full polynomial box has rank at most the ticket fee. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

theorem mono_eq (x : Shape) (P : Polynomial k) : monomial x P =
    cc P * xx 0^(x 0) * xx 1^(x 1) * xx 2^(x 2) * xx 3^(x 3) := by
  rw [monomial_eq,x.prod_fintype _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ,mul_assoc]

theorem mono_mem (α β : k) (m : ℕ) (hx : x ∈ entries a w l) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ selected α a w l m := by
  obtain ⟨ha,hw,hl⟩ := entry.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val,
    Matrix.head_cons,Matrix.tail_cons]
  have ht := shifted_multiple α β m ha hw hl (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

def rangeAt (α β : k) (a w l m : ℕ) : Submodule k (Image α m) :=
  (box k a w l).map (channel α β m)

theorem upper (α β : k) (a w l m : ℕ) :
    rangeAt α β a w l m ≤ selected α a w l m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_mem α β m (mem_box.mp hF x hx) _

instance finite_rangeAt : Module.Finite k (rangeAt α β a w l m) :=
  Module.Finite.of_injective (Submodule.inclusion (upper ..))
    (Submodule.inclusion_injective _)

theorem upper_dim (α β : k) (a w l m : ℕ) :
    finrank k (rangeAt α β a w l m) ≤ cost a w l m :=
  (Submodule.finrank_mono (upper ..)).trans (selected_bound ..)

end Aster71.Contact
end
end

/- AsterTape71 -/
section
/-! A polynomial coefficient space with independent finite lengths in the physical variable. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {S : Finset Shape} {g : Shape → ℕ}

abbrev Tape (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :=
  (x : S) → Polynomial.degreeLT k (g x.val)

def pack (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Tape k S g →ₗ[k] Form k where
  toFun v := ∑ x : S,monomial x.val (v x).val
  map_add' v w := by
    simp only [Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,SetLike.mk_smul_mk,Submodule.coe_smul_of_tower,
      RingHom.id_apply,Finset.smul_sum,smul_monomial]

theorem pack_coeff (v : Tape k S g) (x : S) :
    (pack k S g v).coeff x.val = (v x).val := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp

theorem pack_out (v : Tape k S g) (hx : x ∉ S) :
    (pack k S g v).coeff x = 0 := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
  refine sum_eq_zero fun y _ => ?_
  split
  · next he => exact False.elim (hx (he ▸ y.property))
  rfl

theorem pack_inj (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Function.Injective (pack k S g) := by
  intro x y he
  ext i : 1
  exact Subtype.ext (by rw [←pack_coeff,he,pack_coeff])

def seriesSpace (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :=
  LinearMap.range (pack k S g)

instance tape_finite : Module.Finite k (Tape k S g) := by
  have (x : S) : Module.Finite k (Polynomial.degreeLT k (g x.val)) :=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
      (Polynomial.degreeLTEquiv k (g x.val)).injective
  unfold Tape
  infer_instance

instance space_finite : Module.Finite k (seriesSpace k S g) := by
  unfold seriesSpace
  infer_instance

theorem tape_dim (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    finrank k (Tape k S g) = ∑ x ∈ S,g x := by
  unfold Tape
  rw [Module.finrank_pi_fintype]
  simp only [(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  exact Finset.sum_attach _ _

theorem series_dim (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    finrank k (seriesSpace k S g) = ∑ x ∈ S,g x := by
  rw [seriesSpace,LinearMap.finrank_range_of_inj (pack_inj ..),tape_dim]

end Aster71.Contact
end
end

/- AsterPhysicalSpace71 -/
section
/-! An exact support description and dimension formula for a physical height cutoff. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {S : Finset Shape} {g : Shape → ℕ}

theorem series_mem : F ∈ seriesSpace k S g ↔
    ∀ x ∈ F.support,x ∈ S ∧ (F.coeff x).natDegree < g x := by
  constructor
  · rintro ⟨v,rfl⟩ x hx
    have he := mem_support_iff.mp hx
    have hs : x ∈ S := by
      by_contra hh
      exact he (pack_out v hh)
    refine ⟨hs,?_⟩
    rw [Polynomial.natDegree_lt_iff_degree_lt he,←Polynomial.mem_degreeLT]
    have ht := pack_coeff v ⟨x,hs⟩
    exact ht.symm ▸ (v ⟨x,hs⟩).property
  intro h
  have hc (x : S) : F.coeff x ∈ Polynomial.degreeLT k (g x) := by
    by_cases hx : x.val ∈ F.support
    · rw [Polynomial.mem_degreeLT,←Polynomial.natDegree_lt_iff_degree_lt (mem_support_iff.mp hx)]
      exact (h _ hx).2
    rw [notMem_support_iff.mp hx]
    exact Submodule.zero_mem _
  let v : Tape k S g := fun x => ⟨_,hc x⟩
  refine ⟨v,?_⟩
  ext x : 1
  by_cases hx : x ∈ S
  · exact pack_coeff v ⟨x,hx⟩
  rw [pack_out v hx]
  exact (notMem_support_iff.mp (fun he => hx (h _ he).1)).symm

def physical (k : Type) [Field k] (a w l d n : ℕ) :=
  seriesSpace k (entries a w l) (fun x => n-d*x.degree)

def columns (a w l d n : ℕ) :=
  ∑ x ∈ entries a w l,(n-d*x.degree)

instance physical_finite : Module.Finite k (physical k a w l d n) := space_finite

theorem physical_dim (k : Type) [Field k] (a w l d n : ℕ) :
    finrank k (physical k a w l d n) = columns a w l d n := series_dim ..

theorem phys_mem : F ∈ physical k a w l d n ↔
    ∀ x ∈ F.support,x ∈ entries a w l ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [physical,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem phys_le : physical k a w l d n ≤ box k a w l :=
  fun _ hF => mem_box.mpr fun x hx => (phys_mem.mp hF x hx).1

theorem physical_iff (hn : 0 < n) :
    F ∈ physical k a w l d n ↔ F ∈ box k a w l ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨phys_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (phys_mem.mp h _ hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact phys_mem.mpr fun x hx => ⟨mem_box.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩

end Aster71.Contact
end
end

/- AsterConstraint71 -/
section
/-! Rank inequalities for a simultaneous collection of constraints with varying codomains. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {M N I : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {V W : Submodule k M} [Module.Finite k V] [Module.Finite k W]
  {P : I → Type} [∀ i,AddCommGroup (P i)] [∀ i,Module k (P i)] [Fintype I]

theorem cut_dim (g : M →ₗ[k] N) (h : ∀ x ∈ V,g x=0 → x ∈ W) :
    finrank k V ≤ finrank k (V.map g) + finrank k W := by
  let f := g.domRestrict V
  let b := V.subtype.comp (LinearMap.ker f).subtype
  have hb : Function.Injective b :=
    (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
  have hf : LinearMap.range b ≤ W := by
    rintro _ ⟨x,rfl⟩
    exact h x.val x.val.property (LinearMap.mem_ker.mp x.property)
  have hr := Submodule.finrank_mono hf
  rw [LinearMap.finrank_range_of_inj hb] at hr
  rw [←LinearMap.range_domRestrict,←f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left hr _

theorem pi_dim (g : ∀ i,M →ₗ[k] P i) (V : Submodule k M) [Module.Finite k V] :
    finrank k (V.map (LinearMap.pi g)) ≤ ∑ i,finrank k (V.map (g i)) := by
  let f (i : I) := (g i).domRestrict V
  let F := LinearMap.pi fun i => (f i).rangeRestrict
  let G : (∀ i,LinearMap.range (f i)) →ₗ[k] (∀ i,P i) :=
    LinearMap.pi fun i => (LinearMap.range (f i)).subtype.comp (LinearMap.proj i)
  have hh : V.map (LinearMap.pi g) ≤ LinearMap.range G := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨F ⟨x,hx⟩,rfl⟩
  have hr := (Submodule.finrank_mono hh).trans G.finrank_range_le
  rw [Module.finrank_pi_fintype] at hr
  refine hr.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [←LinearMap.range_domRestrict]

theorem simultaneous (g : ∀ i,M →ₗ[k] P i) (h : ∀ x ∈ V,(∀ i,g i x=0) → x ∈ W) :
    finrank k V ≤ (∑ i,finrank k (V.map (g i))) + finrank k W :=
  (cut_dim (LinearMap.pi g) (fun x hx he => h x hx (fun i => congrFun he i))).trans
    (Nat.add_le_add_right (pi_dim g V) _)

end Aster71.Contact
end
end

/- AsterVault71 -/
section
/-! Filter the simultaneous physical kernel by height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

def accepts (pin msg : ι → k) (m : ℕ) (F : Form k) :=
  ∀ i, lineX (pin i)^m ∣ tube (pin i) (msg i) F

def vault (pin msg : ι → k) (m a w l d n : ℕ) :=
  physical k a w l d n ⊓ LinearMap.ker (LinearMap.pi fun i => channel (pin i) (msg i) m)

theorem mem_vault :
    F ∈ vault pin msg m a w l d n ↔ F ∈ physical k a w l d n ∧ accepts pin msg m F := by
  rw [vault,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right' (show _ ↔ _ from
    ⟨fun he i => channel_ker.mp (LinearMap.mem_ker.mpr (congrFun he i)),
      fun hx => funext fun i => LinearMap.mem_ker.mp (channel_ker.mpr (hx i))⟩)

instance vault_finite : Module.Finite k (vault pin msg m a w l d n) := by
  let h : IsNoetherian k (physical k a w l d n) := isNoetherian_of_isNoetherianRing_of_finite k (physical k a w l d n)
  exact Module.Finite.of_injective (Submodule.inclusion (inf_le_left :
    vault pin msg m a w l d n ≤ physical k a w l d n))
    (Submodule.inclusion_injective _)

theorem vault_zero (pin msg : ι → k) (m a w l d : ℕ) :
    vault pin msg m a w l d 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hF
  obtain ⟨hp,_⟩ := mem_vault.mp hF
  rw [Submodule.mem_bot]
  by_contra he
  obtain ⟨x,hx⟩ := support_nonempty.mpr he
  exact Nat.not_lt_zero _ (phys_mem.mp hp _ hx).2

theorem vault_bound [Fintype ι] (pin msg : ι → k) (m a w l d n : ℕ) :
    columns a w l d n ≤ Fintype.card ι * cost a w l m + finrank k (vault pin msg m a w l d n) := by
  rw [←physical_dim k]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=physical k a w l d n)
    (W:=vault pin msg m a w l d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (show _ ≤ rangeAt (pin i) (msg i) a w l m from Submodule.map_mono phys_le)).trans (upper_dim ..)

theorem pick [Fintype ι] (pin msg : ι → k)
    (hh : Fintype.card ι * cost a w l m < columns a w l d n) :
    ∃ F ∈ vault pin msg m a w l d n,F ≠ 0 := by
  by_contra! he
  have hz : vault pin msg m a w l d n = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := vault_bound pin msg m a w l d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end Aster71.Contact
end
end

/- AsterRowLoop71 -/
section
/-! A common row order for the physical source, local fee and auxiliary moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.Halyard71

def loop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loop f n + f n

theorem loop_eq (f : ℕ → ℕ) (n : ℕ) : loop f n = ∑ x ∈ range n, f x := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop,ih,sum_range_succ]

def rows (w l : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :=
  loop (fun d => if d ≤ l then
    loop (fun c => loop (fun b => g b c d) (w-3*d-2*c+1)) ((w-3*d)/2+1) else 0)
    (w/3+1)

theorem rows_eq {g : ℕ → ℕ → ℕ → ℕ} {f : Shape → ℕ}
    (he : ∀ b c d,b+2*c+3*d ≤ w → d ≤ l →
      g b c d = ∑ i ∈ range (a+1-(b+c+d)),f (vec i b c d)) :
    rows w l g = ∑ x ∈ entries a w l,f x := by
  rw [entries,sum_filter,sum_subtype _ (p:=fun x => x ∈ flat.region a w)
    (fun _ => Set.mem_toFinset)]
  rw [region_sum (standardS flat_standard) (standardT flat_standard) (by decide) a w (fun x => if x 3 ≤ l then f x else 0)]
  simp only [rows,loop_eq,weights,one_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  split
  · rename_i hh
    refine sum_congr rfl fun c hc => sum_congr rfl fun b hb => ?_
    rw [mem_range] at hc hb
    rw [he _ _ _ (by omega) hh,show b+c+d=d+c+b by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left (show vec i b c d 3 ≤ l from hh)]
  rename_i hh
  symm
  refine sum_eq_zero fun c _ => sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
  exact ite_eq_right (show ¬vec i b c d 3 ≤ l from hh)

end Aster71.Contact
end
end

/- AsterSheetRows71 -/
section
/-! Identify the generated width faces with the physical row loops. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Koala73.Pivot7101

def stack (w : ℕ) := (range (w/3+1)).sigma fun d =>
  (range ((w-3*d)/2+1)).sigma fun c => range (w-3*d-2*c+1)

theorem rows_eq_stack (w : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    Contact.rows w w f =
      ∑ x ∈ stack w,f x.2.2 x.2.1 x.1 := by
  simp only [stack,sum_sigma,Contact.rows,loop_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega)]

theorem to_sheet (w : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (F : Cell → ℤ)
    (h : ∀ b c d s,b+2*c+3*d+s=w → (f b c d:ℤ)=F (b,c,d,s)) :
    (Contact.rows w w f:ℤ) = ∑ x ∈ sheets w,F x := by
  rw [rows_eq_stack,Nat.cast_sum]
  symm
  refine sum_nbij' (fun x => ⟨x.2.2.1,x.2.1,x.1⟩)
    (fun x => (x.2.2,x.2.1,x.1,w-(x.2.2+2*x.2.1+3*x.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b,c,d,s⟩ hx
    rw [sheet_mem] at hx
    simp only [stack,mem_sigma,mem_range]
    omega
  · rintro ⟨d,c,b⟩ hx
    simp only [stack,mem_sigma,mem_range] at hx
    rw [sheet_mem]
    change b+2*c+3*d+(w-(b+2*c+3*d))=w
    omega
  · rintro ⟨b,c,d,s⟩ hx
    rw [sheet_mem] at hx
    simp only [Prod.mk.injEq,true_and]
    omega
  · rintro ⟨d,c,b⟩ _
    rfl
  rintro ⟨b,c,d,s⟩ hx
  exact (h b c d s (sheet_mem.mp hx)).symm

theorem cost_series (ha : w ≤ a) (m : ℕ) :
    (cost a w w m:ℤ) = pick w m mainCap - pick w (w+m-a) tailCap := by
  rw [←fee_eq ha]
  let f b c d := ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w w m i b c d
  have he : Contact.rows w w f = cost a w w m := by
    refine rows_eq fun _ _ _ _ _ => rfl
  rw [←he]
  refine to_sheet _ _ _ fun b c d s hx => ?_
  simp only [f,charge,Nat.cast_sum,Tickets.fee,Tickets.unbounded (by omega : b+2*c+3*d≤w),
    discount,gap,show w-(b+2*c+3*d)=s by omega]

end Aster71.Biv
end
end

/- AsterCostFast71 -/
section
/-! Closed constant-size rank formula for every box with total degree at least its width. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def asNat (x : Note) := x.1-x.2

theorem asNat_eq {x : Note} (h : tone x=(n:ℤ)) : asNat x=n := by
  unfold asNat
  unfold tone at h
  omega

def costFast (a w m : ℕ) :=
  let m1 := evalMain m w
  let t1 := evalTail w (Nat.sub (Nat.add w m) a)
  Nat.sub (Nat.add m1.1 t1.2) (Nat.add m1.2 t1.1)

theorem cost_fast (ha : w ≤ a) (m : ℕ) :
    Contact.cost a w w m = costFast a w m := by
  have hg : pick w m mainCap = tone (report 4 mainNet m w) :=
    Frame.read main_valid main_passed m w
  have hy : pick w (w+m-a) tailCap = tone (report 6 tailNet w (w+m-a)) :=
    Frame.read tail_valid tail_passed w (w+m-a)
  have hdef : costFast a w m = asNat (blend (evalMain m w) (invert (evalTail w (w+m-a)))) := rfl
  rw [hdef]
  symm
  apply asNat_eq
  rw [tone_blend,tone_invert,evalMain_eq,evalTail_eq,cost_series ha,hg,hy,sub_eq_add_neg]

theorem primary_cost : Contact.cost 7619 3284 3284 5684 = 9479105921458166 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem reserve_cost : Contact.cost 144500 63000 63000 107530 = 23712371000258606425945 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

end Aster71.Biv
end
end

/- AsterTotals71 -/
section
/-! Transfer physical box counts and degree weights to the width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

open Contact Koala73.Geometry.Halyard71

theorem prefix_le {x : Cell} (hx : x ∈ sheets w) : prefixDegree x≤w := by
  rcases x with ⟨b,c,d,s⟩
  rw [sheet_mem] at hx
  change b+c+d≤w
  omega

theorem sheet_transfer (a w : ℕ) (f : Shape → ℕ) (F : Cell → ℕ)
    (h : ∀ b c d s,b+2*c+3*d+s=w →
      ∑ i ∈ range (a+1-(b+c+d)),f (vec i b c d)=F (b,c,d,s)) :
    ∑ x ∈ Contact.entries a w w,f x = ∑ x ∈ sheets w,F x := by
  let g b c d := ∑ i ∈ range (a+1-(b+c+d)),f (vec i b c d)
  have he : Contact.rows w w g = ∑ x ∈ Contact.entries a w w,f x := rows_eq fun _ _ _ _ _ => rfl
  rw [←he]
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_sum]
  exact to_sheet _ _ (fun x => (F x:ℤ)) fun b c d s hx => congrArg Nat.cast (h b c d s hx)

def sizeBox (a w : ℕ) := (Contact.entries a w w).card
def degBox (a w : ℕ) := ∑ x ∈ Contact.entries a w w,x.degree
def derBox (a w : ℕ) := ∑ x ∈ Contact.entries a w w,(x 1+x 2+x 3)
def poleBox (a w : ℕ) := ∑ x ∈ sheets w,(a-prefixDegree x+2).choose 3

theorem size_sheet (a w : ℕ) :
    sizeBox a w = ∑ x ∈ sheets w,(a+1-prefixDegree x) := by
  have hh : sizeBox a w=∑ _ ∈ Contact.entries a w w,(1:ℕ) := by simp [sizeBox]
  rw [hh]
  refine sheet_transfer _ _ _ _ fun b c d s _ => ?_
  rw [sum_const,card_range,smul_eq_mul,mul_one]
  rfl

theorem deg_sheet (a w : ℕ) :
    degBox a w = ∑ x ∈ sheets w,∑ i ∈ range (a+1-prefixDegree x),(i+prefixDegree x) := by
  refine sheet_transfer _ _ _ _ fun b c d s _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq]
  change i+b+c+d=i+(b+c+d)
  omega

theorem der_sheet (a w : ℕ) :
    derBox a w = ∑ x ∈ sheets w,(a+1-prefixDegree x)*prefixDegree x := by
  refine sheet_transfer _ _ _ _ fun b c d s _ => ?_
  change ∑ _ ∈ range (a+1-(b+c+d)),(b+c+d)=(a+1-(b+c+d))*(b+c+d)
  rw [sum_const,card_range,smul_eq_mul]

end Aster71.Biv
end
end

/- AsterRowTotals71 -/
section
/-! Telescoping first and cubic sums on the pure-variable fiber. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem deg_tally (hp : p≤a) :
    2*(∑ i ∈ range (a+1-p),(i+p))+p^2=a*(a+1)+p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show p+k+1-p=k+1 by omega,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    Nat.mul_add 2,mul_comm 2 (∑ i ∈ range (k+1),i),sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

theorem choose_tally (k : ℕ) : 6*(k+2).choose 3=k*(k+1)*(k+2) := by
  have hh := Nat.descFactorial_eq_factorial_mul_choose (k+2) 3
  rw [show Nat.factorial 3=6 from rfl] at hh
  rw [←hh,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.descFactorial_zero,show k+2-2=k by omega,show k+2-1=k+1 by omega,Nat.sub_zero]
  ring

theorem pole_tally (hp : p≤a) :
    6*(a-p+2).choose 3+(3*a^2+6*a+2)*p+p^3=a*(a+1)*(a+2)+(3*a+3)*p^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left,choose_tally]
  ring

def massFast (a w : ℕ) := (a+1)*momentN 0 w-momentN 1 w
def degFast (a w : ℕ) := (a*(a+1)*momentN 0 w+momentN 1 w-momentN 2 w)/2
def derFast (a w : ℕ) := (a+1)*momentN 1 w-momentN 2 w
def poleFast (a w : ℕ) :=
  (a*(a+1)*(a+2)*momentN 0 w + (3*a+3)*momentN 2 w -
    ((3*a^2+6*a+2)*momentN 1 w+momentN 3 w))/6

theorem mass_fast (ha : w≤a) : sizeBox a w=massFast a w := by
  have he : sizeBox a w+momentN 1 w=(a+1)*momentN 0 w := by
    rw [size_sheet,←moment_eq (by decide),←moment_eq (by decide),mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := (prefix_le hx).trans ha
    rw [pow_one,pow_zero,mul_one]
    omega
  rw [massFast,←he,Nat.add_sub_cancel]

theorem deg_fast (ha : w≤a) : degBox a w=degFast a w := by
  have he : 2*degBox a w+momentN 2 w=a*(a+1)*momentN 0 w+momentN 1 w := by
    rw [deg_sheet,←moment_eq (by decide),←moment_eq (by decide),←moment_eq (by decide),
      mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [pow_zero,mul_one,pow_one]
    exact deg_tally ((prefix_le hx).trans ha)
  rw [degFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

end Aster71.Biv
end
end

/- AsterGeneralTotals71 -/
section
/-! Physical source costs, pole weights and the linear bound for positive-part columns. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem der_fast (ha : w≤a) : derBox a w=derFast a w := by
  have he : derBox a w+momentN 2 w=(a+1)*momentN 1 w := by
    rw [der_sheet,←moment_eq (by decide),←moment_eq (by decide),mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := (prefix_le hx).trans ha
    rw [pow_one,sq,←add_mul,Nat.sub_add_cancel (by omega)]
  rw [derFast,←he,Nat.add_sub_cancel]

theorem pole_fast (ha : w≤a) : poleBox a w=poleFast a w := by
  have he : 6*poleBox a w+((3*a^2+6*a+2)*momentN 1 w+momentN 3 w)=
      a*(a+1)*(a+2)*momentN 0 w+(3*a+3)*momentN 2 w := by
    simp only [poleBox,←moment_eq (by decide : 0≤3),←moment_eq (by decide : 1≤3),
      ←moment_eq (by decide : 2≤3),←moment_eq (by decide : 3≤3),mul_sum,←sum_add_distrib,
      pow_zero,mul_one,pow_one]
    refine sum_congr rfl fun x hx => ?_
    rw [←add_assoc,pole_tally ((prefix_le hx).trans ha)]
  rw [poleFast,←he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem linear_lower (a w d n : ℕ) :
    n*sizeBox a w ≤ Contact.columns a w w d n+d*degBox a w := by
  rw [sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exact (hn : d*a≤n) (w : ℕ) :
    n*sizeBox a w = Contact.columns a w w d n+d*degBox a w := by
  rw [sizeBox,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degBox,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Contact.entry.mp hx).1).trans hn)).symm

theorem linear_fast (ha : w≤a) (hn : d*a≤n) :
    Contact.columns a w w d n=n*massFast a w-d*degFast a w := by
  rw [←mass_fast ha,←deg_fast ha,linear_exact hn,Nat.add_sub_cancel]

end Aster71.Biv
end
end

/- AsterBannerBase71 -/
section
/-! Adjoin a label variable of prescribed degree to any linear coefficient space. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
variable {R : Type} [CommRing R] [Algebra k R] {V W : Submodule k R} {P Q : Polynomial R}

def collect (l : ℕ) (V : Submodule k R) : (Fin (l+1) → V) →ₗ[k] Polynomial R where
  toFun f := Polynomial.ofFn (l+1) fun i => (f i).val
  map_add' f g := by
    change Polynomial.ofFn (l+1) ((fun i => (f i).val)+(fun i => (g i).val))=_
    rw [map_add]
  map_smul' c f := by
    change Polynomial.ofFn (l+1) (c • (fun i => (f i).val))=_
    rw [LinearMap.map_smul_of_tower]
    rfl

theorem collect_inj (l : ℕ) (V : Submodule k R) : Function.Injective (collect l V) := by
  intro f g he
  have hh := Polynomial.injective_ofFn (R:=R) (l+1) he
  exact funext fun i => Subtype.ext (congrFun hh i)

def palette (l : ℕ) (V : Submodule k R) : Submodule k (Polynomial R) :=
  LinearMap.range (collect l V)

theorem mem_palette :
    P ∈ palette l V ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ V := by
  constructor
  · rintro ⟨x,rfl⟩
    change (Polynomial.ofFn (l+1) (fun i => (x i).val)).natDegree≤l ∧ _
    refine ⟨Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _),fun i => ?_⟩
    change (Polynomial.ofFn (l+1) (fun i => (x i).val)).coeff i ∈ V
    rcases lt_or_ge i (l+1) with hi|hi
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
      exact (x _).property
    rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hi]
    exact V.zero_mem
  rintro ⟨hd,h⟩
  refine ⟨fun i => ⟨P.coeff i.val,h _⟩,?_⟩
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (n:=l+1) (Nat.lt_succ_of_le hd)

theorem palette_mono (hl : l≤m) (hv : V≤W) : palette l V ≤ palette m W := by
  intro P hP
  obtain ⟨hd,h⟩ := mem_palette.mp hP
  exact mem_palette.mpr ⟨hd.trans hl,fun i => hv (h i)⟩

instance palette_finite [Module.Finite k V] : Module.Finite k (palette l V) := by
  unfold palette
  infer_instance

theorem palette_dim (l : ℕ) (V : Submodule k R) [Module.Finite k V] :
    finrank k (palette l V)=(l+1)*finrank k V := by
  rw [palette,LinearMap.finrank_range_of_inj (collect_inj ..),Module.finrank_pi_fintype]
  simp [smul_eq_mul]

end Aster71.Banner
end
end

/- AsterBannerSpace71 -/
section
/-! A finite physical slice and its unrestricted label box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}
open Contact Biv
local notation "Coord" => Fin 4
abbrev Labels (k : Type) [Field k] := Polynomial (Form k)
variable {F G H R : Form k} {P Q S : Labels k} {D : Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def rack (k : Type) [Field k] (l a w : ℕ) :=
  palette l (box k a w w)

def slab (k : Type) [Field k] (l a w h : ℕ) :=
  palette l (physical k a w w 0 h)

def physically (k : Type) [Field k] (l a w d n : ℕ) :=
  palette l (physical k a w w d n)

theorem in_rack : P ∈ rack k l a w ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ box k a w w :=
  mem_palette

theorem in_slab :
    P ∈ slab k l a w h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ physical k a w w 0 h :=
  mem_palette

theorem slab_le : slab k l a w h ≤ rack k l a w := palette_mono le_rfl phys_le
theorem physically_le : physically k l a w d n ≤ rack k l a w :=
  palette_mono le_rfl phys_le

instance finite_phys : Module.Finite k (physically k l a w d n) := by
  unfold physically
  infer_instance

instance finite_slab : Module.Finite k (slab k l a w h) := finite_phys

theorem physically_dim (k : Type) [Field k] (l a w d n : ℕ) :
    finrank k (physically k l a w d n)=(l+1)*columns a w w d n := by
  rw [physically,palette_dim,physical_dim]

theorem slab_dim (k : Type) [Field k] (l a w h : ℕ) :
    finrank k (slab k l a w h)=(l+1)*(h*sizeBox a w) := by
  rw [slab,palette_dim,physical_dim,columns]
  simp [sizeBox,smul_eq_mul,mul_comm]

theorem zero_slab (k : Type) [Field k] (l a w : ℕ) : slab k l a w 0=⊥ := by
  apply eq_bot_iff.mpr
  intro P h
  rw [Submodule.mem_bot]
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  by_contra hi
  obtain ⟨x,hx⟩ := MvPolynomial.support_nonempty.mpr hi
  exact Nat.not_lt_zero _ (phys_mem.mp ((in_slab.mp h).2 i) _ hx).2

theorem thin_column (hh : 0<h) :
    F ∈ physical k a w w 0 h ↔ F ∈ box k a w w ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨phys_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (phys_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact phys_mem.mpr fun x hx => ⟨mem_box.mp hF x hx,by simpa using hg x⟩

end Aster71.Banner
end
end

/- AsterBannerPolar71 -/
section
/-! Homogeneous substitution on one label variable without dividing at the pole. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {R : Type} [CommRing R] {P Q x y u v : Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

def polar (l : ℕ) (x y : Polynomial R) : Polynomial R →ₗ[R] Polynomial R :=
  (MvPolynomial.aeval ![x,y]).toLinearMap.comp (Polynomial.homogenizeLM l)

theorem polar_eq (P : Polynomial R) (l : ℕ) (x y : Polynomial R) :
    polar l x y P = MvPolynomial.aeval ![x,y] (P.homogenize l) := rfl

theorem polar_C_mul (l : ℕ) (x y : Polynomial R) (a : R) (P : Polynomial R) :
    polar l x y (CV a*P)=CV a*polar l x y P := by
  rw [polar_eq,Polynomial.homogenize_C_mul,map_mul,MvPolynomial.aeval_C,polar_eq]
  rfl

theorem polar_C (l : ℕ) (x y : Polynomial R) (a : R) :
    polar l x y (CV a)=CV a*y^l := by
  rw [polar_eq,Polynomial.homogenize_C,map_mul,MvPolynomial.aeval_C,map_pow,MvPolynomial.aeval_X]
  rfl

theorem polar_Xpow (hi : i≤l) (x y : Polynomial R) :
    polar l x y (XV^i)=x^i*y^(l-i) := by
  rw [polar_eq,Polynomial.homogenize_X_pow hi,map_mul,map_pow,map_pow,
    MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  rfl

theorem polar_X (x y : Polynomial R) : polar 1 x y XV=x := by
  simpa using polar_Xpow (le_rfl : 1≤1) x y

theorem polar_mul (hp : P.natDegree≤l) (hq : Q.natDegree≤m) (x y : Polynomial R) :
    polar (l+m) x y (P*Q)=polar l x y P * polar m x y Q := by
  rw [polar_eq,Polynomial.homogenize_mul P Q hp hq,map_mul]
  rfl

theorem polar_sum (hp : P.natDegree≤l) (x y : Polynomial R) :
    polar l x y P=∑ i ∈ range (l+1),CV (P.coeff i)*x^i*y^(l-i) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [polar_C_mul,polar_Xpow (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]

theorem line_pow (hx : x.natDegree≤1) (i : ℕ) : (x^i).natDegree≤ i := by
  simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le i hx

theorem polar_pow (hu : u.natDegree≤1) (x y : Polynomial R) (i : ℕ) :
    polar i x y (u^i)=polar 1 x y u ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero,←map_one CV,polar_C,pow_zero,map_one,mul_one]
  | succ i ih => rw [pow_succ,polar_mul (line_pow hu i) hu,ih,pow_succ]

end Aster71.Banner
end
end

/- AsterBannerCompose71 -/
section
/-! Composition law for homogeneous substitutions and translation of the label center. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable {k : Type} [Field k] {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {R : Type} [CommRing R] {P Q x y u v : Polynomial R}
local notation "CV" => Polynomial.C (R:=R)
local notation "XV" => (Polynomial.X : Polynomial R)

theorem polar_min (hu : u.natDegree≤1) (hv : v.natDegree≤1) (x y : Polynomial R) (hi : i≤l) :
    polar l x y (u^i*v^(l-i))=(polar 1 x y u)^i*(polar 1 x y v)^(l-i) := by
  have hg := polar_mul (line_pow hu i) (line_pow hv (l-i)) x y
  rw [Nat.add_sub_of_le hi,polar_pow hu,polar_pow hv] at hg
  exact hg

theorem polar_comp (hp : P.natDegree≤l) (hu : u.natDegree≤1)
    (hv : v.natDegree≤1) (x y : Polynomial R) :
    polar l x y (polar l u v P) = polar l (polar 1 x y u) (polar 1 x y v) P := by
  rw [polar_sum hp,polar_sum hp,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc,polar_C_mul,polar_min hu hv x y (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]

theorem polar_scaled (hp : P.natDegree≤l) (c : R) :
    polar l (CV c*XV) (CV c) P = CV c^l * P := by
  rw [polar_sum hp]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : CV c^l = CV c^i*CV c^(l-i) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [he,mul_pow]
  ring

theorem polar_taylor (hp : P.natDegree≤l) (U : R) :
    Polynomial.taylor U P = polar l (XV+CV U) 1 P := by
  rw [polar_sum hp]
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.taylor_pow,
    Polynomial.taylor_X,one_pow,mul_one]

theorem translated (hp : P.natDegree≤l) (U : R) (x y : Polynomial R) :
    polar l (x-CV U*y) y (Polynomial.taylor U P)=polar l x y P := by
  have hu : (XV+CV U).natDegree≤1 := Polynomial.natDegree_add_le_of_degree_le
    Polynomial.natDegree_X_le (by simp)
  rw [polar_taylor hp,polar_comp hp hu (by simp),map_add,polar_X,polar_C,pow_one,
    sub_add_cancel,←map_one CV,polar_C,pow_one,map_one,one_mul]

end Aster71.Banner
end
end

/- AsterBoxMoves71 -/
section
/-! The full physical boxes are stable under triangular affine changes of variables. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def Stable (f : Form k →ₐ[Polynomial k] Form k) :=
  ∀ i : Coord,f (xx i) ∈ box k 1 i.val i.val

theorem box_caps : F ∈ box k a w w ↔
    WeightCap (fun _ => 1) a F ∧ WeightCap Fin.val w F := by
  rw [mem_box]
  constructor
  · intro h
    refine ⟨fun x hx => ?_,fun x hx => (entry.mp (h _ hx)).2.1⟩
    rw [←Finsupp.degree_eq_weight_one]
    exact (entry.mp (h _ hx)).1
  intro h x hx
  have hi : ord x ≤ w := h.2 x hx
  exact entry.mpr ⟨by rw [Finsupp.degree_eq_weight_one];exact h.1 x hx,hi,
    by rw [ord_eq] at hi;omega⟩

theorem var_box (i : Coord) : (xx i : Form k) ∈ box k 1 i.val i.val :=
  box_caps.mpr ⟨WeightCap.var _,WeightCap.var _⟩

theorem const_box (P : Polynomial k) : cc P ∈ box k a w w :=
  box_caps.mpr ⟨(WeightCap.const _).mono (Nat.zero_le _),(WeightCap.const _).mono (Nat.zero_le _)⟩

theorem mul_box (hf : F ∈ box k a w w) (hg : G ∈ box k b u u) :
    F*G ∈ box k (a+b) (w+u) (w+u) := by
  rw [box_caps] at hf hg ⊢
  exact ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩

theorem coeff_box (P : Polynomial k) (hf : F ∈ box k a w w) :
    cc P * F ∈ box k a w w := by
  rw [box_caps] at hf ⊢
  exact ⟨hf.1.scal _,hf.2.scal _⟩

theorem Stable.in_box {f : Form k →ₐ[Polynomial k] Form k}
    (hf : Stable f) (hF : F ∈ box k a w w) : f F ∈ box k a w w := by
  rw [box_caps] at hF ⊢
  constructor
  · refine hF.1.substitute f.toRingHom (fun c => ?_) (fun i => (box_caps.mp (hf i)).1)
    exact (show f (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  refine hF.2.substitute f.toRingHom (fun c => ?_) (fun i => (box_caps.mp (hf i)).2)
  exact (show f (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c

end Aster71.Contact
end
end

end
