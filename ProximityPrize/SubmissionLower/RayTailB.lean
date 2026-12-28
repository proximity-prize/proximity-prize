import ProximityPrize.SubmissionLower.Arc007
import ProximityPrize.SubmissionLower.RayTailA

set_option linter.all false
set_option Elab.async false

section UnitRayTailB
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

private theorem rf_ble_B (q : ℕ) : Nat.ble 9 (q + 9) = true :=
  Nat.ble_eq.mpr (by omega)

private theorem rf_sub_B (q : ℕ) : Nat.sub (q + 9) 9 = q := by
  change (q + 9) - 9 = q; omega

private theorem rf_add_def (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem rf_mul_def (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem rf_sub_def (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem rf_div_def (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem rf_mod_def (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem rf_s5_2 (q c rest : ℕ) : 120 * ((q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) / 120 * c + rest) = (q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 2))
private theorem rf_s5_3 (q c rest : ℕ) : 120 * ((q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) / 120 * c + rest) = (q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 3))
private theorem rf_s5_4 (q c rest : ℕ) : 120 * ((q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8) / 120 * c + rest) = (q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 4))
private theorem rf_s5_5 (q c rest : ℕ) : 120 * ((q + 5) * (q + 6) * (q + 7) * (q + 8) * (q + 9) / 120 * c + rest) = (q + 5) * (q + 6) * (q + 7) * (q + 8) * (q + 9) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 5))
private theorem rf_s5_6 (q c rest : ℕ) : 120 * ((q + 6) * (q + 7) * (q + 8) * (q + 9) * (q + 10) / 120 * c + rest) = (q + 6) * (q + 7) * (q + 8) * (q + 9) * (q + 10) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 6))
private theorem rf_s5_7 (q c rest : ℕ) : 120 * ((q + 7) * (q + 8) * (q + 9) * (q + 10) * (q + 11) / 120 * c + rest) = (q + 7) * (q + 8) * (q + 9) * (q + 10) * (q + 11) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 7))
private theorem rf_s5_8 (q c rest : ℕ) : 120 * ((q + 8) * (q + 9) * (q + 10) * (q + 11) * (q + 12) / 120 * c + rest) = (q + 8) * (q + 9) * (q + 10) * (q + 11) * (q + 12) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 8))
private theorem rf_s5_9 (q c rest : ℕ) : 120 * ((q + 9) * (q + 10) * (q + 11) * (q + 12) * (q + 13) / 120 * c + rest) = (q + 9) * (q + 10) * (q + 11) * (q + 12) * (q + 13) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 9))
private theorem rf_s5_10 (q c rest : ℕ) : 120 * ((q + 10) * (q + 11) * (q + 12) * (q + 13) * (q + 14) / 120 * c + rest) = (q + 10) * (q + 11) * (q + 12) * (q + 13) * (q + 14) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 10))
private theorem rf_u5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 g rD a0 a1 a2 a3 a4 a5 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 120)
    (h0 : 240240 * c0 + 154440 * c1 + 95040 * c2 + 55440 * c3 + 30240 * c4 + 15120 * c5 + 6720 * c6 + 2520 * c7 + 720 * c8 = g * a0)
    (h1 : 101524 * c0 + 71394 * c1 + 48504 * c2 + 31594 * c3 + 19524 * c4 + 11274 * c5 + 5944 * c6 + 2754 * c7 + 1044 * c8 = g * a1)
    (h2 : 17100 * c0 + 13145 * c1 + 9850 * c2 + 7155 * c3 + 5000 * c4 + 3325 * c5 + 2070 * c6 + 1175 * c7 + 580 * c8 = g * a2)
    (h3 : 1435 * c0 + 1205 * c1 + 995 * c2 + 805 * c3 + 635 * c4 + 485 * c5 + 355 * c6 + 245 * c7 + 155 * c8 = g * a3)
    (h4 : 60 * c0 + 55 * c1 + 50 * c2 + 45 * c3 + 40 * c4 + 35 * c5 + 30 * c6 + 25 * c7 + 20 * c8 = g * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 = g * a5)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q)) rD = (chooseFast 5 (q + 9) * c0 + (chooseFast 5 (q + 8) * c1 + (chooseFast 5 (q + 7) * c2 + (chooseFast 5 (q + 6) * c3 + (chooseFast 5 (q + 5) * c4 + (chooseFast 5 (q + 4) * c5 + (chooseFast 5 (q + 3) * c6 + (chooseFast 5 (q + 2) * c7 + (chooseFast 5 (q + 1) * c8 + 0))))))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7, rf_s5_8, rf_s5_9, rf_s5_10]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (240240 * c0 + 154440 * c1 + 95040 * c2 + 55440 * c3 + 30240 * c4 + 15120 * c5 + 6720 * c6 + 2520 * c7 + 720 * c8) + (101524 * c0 + 71394 * c1 + 48504 * c2 + 31594 * c3 + 19524 * c4 + 11274 * c5 + 5944 * c6 + 2754 * c7 + 1044 * c8) * q + (17100 * c0 + 13145 * c1 + 9850 * c2 + 7155 * c3 + 5000 * c4 + 3325 * c5 + 2070 * c6 + 1175 * c7 + 580 * c8) * q ^ 2 + (1435 * c0 + 1205 * c1 + 995 * c2 + 805 * c3 + 635 * c4 + 485 * c5 + 355 * c6 + 245 * c7 + 155 * c8) * q ^ 3 + (60 * c0 + 55 * c1 + 50 * c2 + 45 * c3 + 40 * c4 + 35 * c5 + 30 * c6 + 25 * c7 + 20 * c8) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8) * q ^ 5 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 + (g * a4) * q ^ 4 + (g * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring

private theorem rf_u5_1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 a0 a1 a2 a3 a4 a5 q : ℕ)
    (h0 : 240240 * c0 + 154440 * c1 + 95040 * c2 + 55440 * c3 + 30240 * c4 + 15120 * c5 + 6720 * c6 + 2520 * c7 + 720 * c8 = 120 * a0)
    (h1 : 101524 * c0 + 71394 * c1 + 48504 * c2 + 31594 * c3 + 19524 * c4 + 11274 * c5 + 5944 * c6 + 2754 * c7 + 1044 * c8 = 120 * a1)
    (h2 : 17100 * c0 + 13145 * c1 + 9850 * c2 + 7155 * c3 + 5000 * c4 + 3325 * c5 + 2070 * c6 + 1175 * c7 + 580 * c8 = 120 * a2)
    (h3 : 1435 * c0 + 1205 * c1 + 995 * c2 + 805 * c3 + 635 * c4 + 485 * c5 + 355 * c6 + 245 * c7 + 155 * c8 = 120 * a3)
    (h4 : 60 * c0 + 55 * c1 + 50 * c2 + 45 * c3 + 40 * c4 + 35 * c5 + 30 * c6 + 25 * c7 + 20 * c8 = 120 * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 = 120 * a5)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q) = (chooseFast 5 (q + 9) * c0 + (chooseFast 5 (q + 8) * c1 + (chooseFast 5 (q + 7) * c2 + (chooseFast 5 (q + 6) * c3 + (chooseFast 5 (q + 5) * c4 + (chooseFast 5 (q + 4) * c5 + (chooseFast 5 (q + 3) * c6 + (chooseFast 5 (q + 2) * c7 + (chooseFast 5 (q + 1) * c8 + 0))))))))) := by
  apply rf_finish1 (g := 120) (Nat.succ_pos 119)
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7, rf_s5_8, rf_s5_9, rf_s5_10]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (240240 * c0 + 154440 * c1 + 95040 * c2 + 55440 * c3 + 30240 * c4 + 15120 * c5 + 6720 * c6 + 2520 * c7 + 720 * c8) + (101524 * c0 + 71394 * c1 + 48504 * c2 + 31594 * c3 + 19524 * c4 + 11274 * c5 + 5944 * c6 + 2754 * c7 + 1044 * c8) * q + (17100 * c0 + 13145 * c1 + 9850 * c2 + 7155 * c3 + 5000 * c4 + 3325 * c5 + 2070 * c6 + 1175 * c7 + 580 * c8) * q ^ 2 + (1435 * c0 + 1205 * c1 + 995 * c2 + 805 * c3 + 635 * c4 + 485 * c5 + 355 * c6 + 245 * c7 + 155 * c8) * q ^ 3 + (60 * c0 + 55 * c1 + 50 * c2 + 45 * c3 + 40 * c4 + 35 * c5 + 30 * c6 + 25 * c7 + 20 * c8) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8) * q ^ 5 := by ring
       _ = (120 * a0) + (120 * a1) * q + (120 * a2) * q ^ 2 + (120 * a3) * q ^ 3 + (120 * a4) * q ^ 4 + (120 * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring


private def tabTail3x0N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 2782530 (Nat.mul (Nat.add 1434503 (Nat.mul (Nat.add 295425 (Nat.mul (Nat.add 30380 (Nat.mul (Nat.add 1560 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 1 => Nat.div (Nat.add 1580040 (Nat.mul (Nat.add 794004 (Nat.mul (Nat.add 159400 (Nat.mul (Nat.add 15980 (Nat.mul (Nat.add 800 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 2 => Nat.div (Nat.add 3577530 (Nat.mul (Nat.add 1753503 (Nat.mul (Nat.add 343375 (Nat.mul (Nat.add 33580 (Nat.mul (Nat.add 1640 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 3 => Nat.div (Nat.add 2018940 (Nat.mul (Nat.add 965794 (Nat.mul (Nat.add 184590 (Nat.mul (Nat.add 17620 (Nat.mul (Nat.add 840 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 11 | 2 => 141 | 3 => 722 | 4 => 2438 | 5 => 6453 | 6 => 14539 | 7 => 29204 | 8 => 53820 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 24 | 2 => 224 | 3 => 1008 | 4 => 3168 | 5 => 8008 | 6 => 17472 | 7 => 34272 | 8 => 62016 | _ => 0
    | 2 => match n with | 0 => 1 | 1 => 47 | 2 => 342 | 3 => 1378 | 4 => 4063 | 5 => 9849 | 6 => 20860 | 7 => 40020 | 8 => 71181 | _ => 0
    | 3 => match n with | 0 => 4 | 1 => 84 | 2 => 504 | 3 => 1848 | 4 => 5148 | 5 => 12012 | 6 => 24752 | 7 => 46512 | 8 => 81396 | _ => 0
    | _ => 0

private theorem tabTail3x0N_eq (n i : ℕ) : (tabTail3x0N n i, 0) = toneAt 5 n [[(0, 0), (11, 0), (75, 0), (41, 0), (1, 0)], [(0, 0), (24, 0), (80, 0), (24, 0)], [(1, 0), (41, 0), (75, 0), (11, 0)], [(4, 0), (60, 0), (60, 0), (4, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail3x0N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 0 0 4 30 2782530 1434503 295425 30380 1560 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 0 0 8 15 1580040 794004 159400 15980 800 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 0 0 4 30 3577530 1753503 343375 33580 1640 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 0 0 8 15 2018940 965794 184590 17620 840 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail3x1N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 116314002 (Nat.mul (Nat.add 64832853 (Nat.mul (Nat.add 14453125 (Nat.mul (Nat.add 1610800 (Nat.mul (Nat.add 89750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 61471719 (Nat.mul (Nat.add 33886081 (Nat.mul (Nat.add 7470885 (Nat.mul (Nat.add 823450 (Nat.mul (Nat.add 45375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 129871728 (Nat.mul (Nat.add 70810287 (Nat.mul (Nat.add 15441305 (Nat.mul (Nat.add 1683400 (Nat.mul (Nat.add 91750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 68554431 (Nat.mul (Nat.add 36974709 (Nat.mul (Nat.add 7975925 (Nat.mul (Nat.add 860150 (Nat.mul (Nat.add 46375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 144665052 (Nat.mul (Nat.add 77191769 (Nat.mul (Nat.add 16473525 (Nat.mul (Nat.add 1757600 (Nat.mul (Nat.add 93750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 76275366 (Nat.mul (Nat.add 40269789 (Nat.mul (Nat.add 8503225 (Nat.mul (Nat.add 897650 (Nat.mul (Nat.add 47375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 160776558 (Nat.mul (Nat.add 83995107 (Nat.mul (Nat.add 17550745 (Nat.mul (Nat.add 1833400 (Nat.mul (Nat.add 95750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 84676710 (Nat.mul (Nat.add 43780321 (Nat.mul (Nat.add 9053265 (Nat.mul (Nat.add 935950 (Nat.mul (Nat.add 48375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 178292430 (Nat.mul (Nat.add 91238493 (Nat.mul (Nat.add 18673925 (Nat.mul (Nat.add 1910800 (Nat.mul (Nat.add 97750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 93802470 (Nat.mul (Nat.add 47515497 (Nat.mul (Nat.add 9626525 (Nat.mul (Nat.add 975050 (Nat.mul (Nat.add 49375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 263 | 2 => 9751 | 3 => 76764 | 4 => 328602 | 5 => 1011565 | 6 => 2530953 | 7 => 5491066 | 8 => 10735204 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 437 | 2 => 12514 | 3 => 90631 | 4 => 372188 | 5 => 1117585 | 6 => 2750222 | 7 => 5896499 | 8 => 11425816 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 692 | 2 => 15869 | 3 => 106431 | 4 => 420278 | 5 => 1232310 | 6 => 2984427 | 7 => 6325529 | 8 => 12151516 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 1053 | 2 => 19906 | 3 => 124359 | 4 => 473212 | 5 => 1356265 | 6 => 3234318 | 7 => 6779171 | 8 => 12913624 | _ => 0
    | 4 => match n with | 0 => 1 | 1 => 1550 | 2 => 24724 | 3 => 144623 | 4 => 531347 | 5 => 1489996 | 6 => 3500670 | 7 => 7258469 | 8 => 13713493 | _ => 0
    | 5 => match n with | 0 => 5 | 1 => 2218 | 2 => 30431 | 3 => 167444 | 4 => 595057 | 5 => 1634070 | 6 => 3784283 | 7 => 7764496 | 8 => 14552509 | _ => 0
    | 6 => match n with | 0 => 15 | 1 => 3097 | 2 => 37144 | 3 => 193056 | 4 => 664733 | 5 => 1789075 | 6 => 4085982 | 7 => 8298354 | 8 => 15432091 | _ => 0
    | 7 => match n with | 0 => 37 | 1 => 4234 | 2 => 44991 | 3 => 221708 | 4 => 740785 | 5 => 1955622 | 6 => 4406619 | 7 => 8861176 | 8 => 16353693 | _ => 0
    | 8 => match n with | 0 => 78 | 1 => 5681 | 2 => 54109 | 3 => 253662 | 4 => 823640 | 5 => 2134343 | 6 => 4747071 | 7 => 9454124 | 8 => 17318802 | _ => 0
    | 9 => match n with | 0 => 149 | 1 => 7498 | 2 => 64647 | 3 => 289196 | 4 => 913745 | 5 => 2325894 | 6 => 5108243 | 7 => 10078392 | 8 => 18328941 | _ => 0
    | _ => 0

private theorem tabTail3x1N_eq (n i : ℕ) : (0, tabTail3x1N n i) = toneAt 5 n [[(0, 0), (0, 263), (0, 8173), (0, 22203), (0, 9023), (0, 338)], [(0, 0), (0, 437), (0, 9892), (0, 22102), (0, 7372), (0, 197)], [(0, 0), (0, 692), (0, 11717), (0, 21597), (0, 5887), (0, 107)], [(0, 0), (0, 1053), (0, 13588), (0, 20718), (0, 4588), (0, 53)], [(0, 1), (0, 1544), (0, 15439), (0, 19509), (0, 3484), (0, 23)], [(0, 5), (0, 2188), (0, 17198), (0, 18028), (0, 2573), (0, 8)], [(0, 15), (0, 3007), (0, 18787), (0, 16347), (0, 1842), (0, 2)], [(0, 37), (0, 4012), (0, 20142), (0, 14532), (0, 1277)], [(0, 78), (0, 5213), (0, 21193), (0, 12663), (0, 853)], [(0, 149), (0, 6604), (0, 21894), (0, 10804), (0, 549)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail3x1N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 263 8173 22203 9023 338 0 0 0 20 6 116314002 64832853 14453125 1610800 89750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 437 9892 22102 7372 197 0 0 0 40 3 61471719 33886081 7470885 823450 45375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 692 11717 21597 5887 107 0 0 0 20 6 129871728 70810287 15441305 1683400 91750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1053 13588 20718 4588 53 0 0 0 40 3 68554431 36974709 7975925 860150 46375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 1544 15439 19509 3484 23 0 0 0 20 6 144665052 77191769 16473525 1757600 93750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 5 2188 17198 18028 2573 8 0 0 0 40 3 76275366 40269789 8503225 897650 47375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 15 3007 18787 16347 1842 2 0 0 0 20 6 160776558 83995107 17550745 1833400 95750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 37 4012 20142 14532 1277 0 0 0 0 40 3 84676710 43780321 9053265 935950 48375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 78 5213 21193 12663 853 0 0 0 0 20 6 178292430 91238493 18673925 1910800 97750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 149 6604 21894 10804 549 0 0 0 0 40 3 93802470 47515497 9626525 975050 49375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail3x2N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 1023812397 (Nat.mul (Nat.add 573092273 (Nat.mul (Nat.add 128314860 (Nat.mul (Nat.add 14364400 (Nat.mul (Nat.add 804000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 2105579214 (Nat.mul (Nat.add 1172063791 (Nat.mul (Nat.add 260963205 (Nat.mul (Nat.add 29051300 (Nat.mul (Nat.add 1617000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 1082419218 (Nat.mul (Nat.add 599189402 (Nat.mul (Nat.add 132672600 (Nat.mul (Nat.add 14687800 (Nat.mul (Nat.add 813000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 2225424438 (Nat.mul (Nat.add 1225134457 (Nat.mul (Nat.add 269775975 (Nat.mul (Nat.add 29701700 (Nat.mul (Nat.add 1635000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 1143679653 (Nat.mul (Nat.add 626167817 (Nat.mul (Nat.add 137127900 (Nat.mul (Nat.add 15014800 (Nat.mul (Nat.add 822000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 2350665510 (Nat.mul (Nat.add 1279987261 (Nat.mul (Nat.add 278784945 (Nat.mul (Nat.add 30359300 (Nat.mul (Nat.add 1653000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 1207682811 (Nat.mul (Nat.add 654047138 (Nat.mul (Nat.add 141681840 (Nat.mul (Nat.add 15345400 (Nat.mul (Nat.add 831000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 2481482610 (Nat.mul (Nat.add 1336661659 (Nat.mul (Nat.add 287992275 (Nat.mul (Nat.add 31024100 (Nat.mul (Nat.add 1671000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 1274519772 (Nat.mul (Nat.add 682847201 (Nat.mul (Nat.add 146335500 (Nat.mul (Nat.add 15679600 (Nat.mul (Nat.add 840000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 2618059890 (Nat.mul (Nat.add 1395197539 (Nat.mul (Nat.add 297400125 (Nat.mul (Nat.add 31696100 (Nat.mul (Nat.add 1689000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 10 => Nat.div (Nat.add 1344283611 (Nat.mul (Nat.add 712588058 (Nat.mul (Nat.add 151089960 (Nat.mul (Nat.add 16017400 (Nat.mul (Nat.add 849000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 11 => Nat.div (Nat.add 2760585510 (Nat.mul (Nat.add 1455635221 (Nat.mul (Nat.add 307010655 (Nat.mul (Nat.add 32375300 (Nat.mul (Nat.add 1707000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 12 => Nat.div (Nat.add 1417069419 (Nat.mul (Nat.add 743289977 (Nat.mul (Nat.add 155946300 (Nat.mul (Nat.add 16358800 (Nat.mul (Nat.add 858000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 13 => Nat.div (Nat.add 2909251686 (Nat.mul (Nat.add 1518015457 (Nat.mul (Nat.add 316826025 (Nat.mul (Nat.add 33061700 (Nat.mul (Nat.add 1725000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 14 => Nat.div (Nat.add 1492974324 (Nat.mul (Nat.add 774973442 (Nat.mul (Nat.add 160905600 (Nat.mul (Nat.add 16703800 (Nat.mul (Nat.add 867000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 15 => Nat.div (Nat.add 3064254726 (Nat.mul (Nat.add 1582379431 (Nat.mul (Nat.add 326848395 (Nat.mul (Nat.add 33755300 (Nat.mul (Nat.add 1743000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 16 => Nat.div (Nat.add 1572097515 (Nat.mul (Nat.add 807659153 (Nat.mul (Nat.add 165968940 (Nat.mul (Nat.add 17052400 (Nat.mul (Nat.add 876000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 17 => Nat.div (Nat.add 3225795084 (Nat.mul (Nat.add 1648768759 (Nat.mul (Nat.add 337079925 (Nat.mul (Nat.add 34456100 (Nat.mul (Nat.add 1761000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 18 => Nat.div (Nat.add 1654540260 (Nat.mul (Nat.add 841368026 (Nat.mul (Nat.add 171137400 (Nat.mul (Nat.add 17404600 (Nat.mul (Nat.add 885000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 19 => Nat.div (Nat.add 3394077390 (Nat.mul (Nat.add 1717225489 (Nat.mul (Nat.add 347522775 (Nat.mul (Nat.add 35164100 (Nat.mul (Nat.add 1779000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 4151 | 2 => 161142 | 3 => 1299773 | 4 => 5640844 | 5 => 17517155 | 6 => 44093506 | 7 => 96086697 | 8 => 188485528 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 5401 | 2 => 183137 | 3 => 1414508 | 4 => 6008814 | 5 => 18423355 | 6 => 45983431 | 7 => 99602342 | 8 => 194501388 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 6934 | 2 => 207468 | 3 => 1537202 | 4 => 6395736 | 5 => 19366670 | 6 => 47937604 | 7 => 103220138 | 8 => 200669872 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 8797 | 2 => 234319 | 3 => 1668266 | 4 => 6802338 | 5 => 20348235 | 6 => 49957657 | 7 => 106942304 | 8 => 206993876 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 11039 | 2 => 263878 | 3 => 1808117 | 4 => 7229356 | 5 => 21369195 | 6 => 52045234 | 7 => 110771073 | 8 => 213476312 | _ => 0
    | 5 => match n with | 0 => 1 | 1 => 13717 | 2 => 296348 | 3 => 1957194 | 4 => 7677555 | 5 => 22430731 | 6 => 54202022 | 7 => 114708728 | 8 => 220120149 | _ => 0
    | 6 => match n with | 0 => 3 | 1 => 16889 | 2 => 331935 | 3 => 2115941 | 4 => 8147707 | 5 => 23534033 | 6 => 56429719 | 7 => 118757565 | 8 => 226928371 | _ => 0
    | 7 => match n with | 0 => 9 | 1 => 20623 | 2 => 370862 | 3 => 2284826 | 4 => 8640615 | 5 => 24680329 | 6 => 58730068 | 7 => 122919932 | 8 => 233904021 | _ => 0
    | 8 => match n with | 0 => 21 | 1 => 24988 | 2 => 413355 | 3 => 2464322 | 4 => 9157089 | 5 => 25870856 | 6 => 61104823 | 7 => 127198190 | 8 => 241050157 | _ => 0
    | 9 => match n with | 0 => 44 | 1 => 30063 | 2 => 459657 | 3 => 2654926 | 4 => 9697970 | 5 => 27106889 | 6 => 63555783 | 7 => 131594752 | 8 => 248369896 | _ => 0
    | 10 => match n with | 0 => 83 | 1 => 35929 | 2 => 510015 | 3 => 2857141 | 4 => 10264107 | 5 => 28389713 | 6 => 66084759 | 7 => 136112045 | 8 => 255866371 | _ => 0
    | 11 => match n with | 0 => 146 | 1 => 42677 | 2 => 564693 | 3 => 3071494 | 4 => 10856380 | 5 => 29720651 | 6 => 68693607 | 7 => 140752548 | 8 => 263542774 | _ => 0
    | 12 => match n with | 0 => 242 | 1 => 50401 | 2 => 623960 | 3 => 3298519 | 4 => 11475678 | 5 => 31101037 | 6 => 71384196 | 7 => 145518755 | 8 => 271402314 | _ => 0
    | 13 => match n with | 0 => 383 | 1 => 59205 | 2 => 688102 | 3 => 3538774 | 4 => 12122921 | 5 => 32532243 | 6 => 74158440 | 7 => 150413212 | 8 => 279448259 | _ => 0
    | 14 => match n with | 0 => 582 | 1 => 69196 | 2 => 757410 | 3 => 3792824 | 4 => 12799038 | 5 => 34015652 | 6 => 77018266 | 7 => 155438480 | 8 => 287683894 | _ => 0
    | 15 => match n with | 0 => 857 | 1 => 80493 | 2 => 832194 | 3 => 4061260 | 4 => 13504991 | 5 => 35552687 | 6 => 79965648 | 7 => 160597174 | 8 => 296112565 | _ => 0
    | 16 => match n with | 0 => 1226 | 1 => 93217 | 2 => 912768 | 3 => 4344679 | 4 => 14241750 | 5 => 37144781 | 6 => 83002572 | 7 => 165891923 | 8 => 304737634 | _ => 0
    | 17 => match n with | 0 => 1713 | 1 => 107502 | 2 => 999466 | 3 => 4643705 | 4 => 15010319 | 5 => 38793408 | 6 => 86131072 | 7 => 171325411 | 8 => 313562525 | _ => 0
    | 18 => match n with | 0 => 2342 | 1 => 123484 | 2 => 1092626 | 3 => 4958968 | 4 => 15811710 | 5 => 40500052 | 6 => 89353194 | 7 => 176900336 | 8 => 322590678 | _ => 0
    | 19 => match n with | 0 => 3144 | 1 => 141313 | 2 => 1192607 | 3 => 5291126 | 4 => 16646970 | 5 => 42266239 | 6 => 92671033 | 7 => 182619452 | 8 => 331825596 | _ => 0
    | _ => 0

private theorem tabTail3x2N_eq (n i : ℕ) : (tabTail3x2N n i, 0) = toneAt 5 n [[(0, 0), (4151, 0), (136236, 0), (395186, 0), (176316, 0), (8111, 0)], [(0, 0), (5401, 0), (150731, 0), (396701, 0), (160801, 0), (6366, 0)], [(0, 0), (6934, 0), (165864, 0), (396404, 0), (145864, 0), (4934, 0)], [(0, 0), (8797, 0), (181537, 0), (394307, 0), (131587, 0), (3772, 0)], [(0, 0), (11039, 0), (197644, 0), (390434, 0), (118044, 0), (2839, 0)], [(1, 0), (13711, 0), (214061, 0), (384841, 0), (105286, 0), (2100, 0)], [(3, 0), (16871, 0), (230646, 0), (377606, 0), (93351, 0), (1523, 0)], [(9, 0), (20569, 0), (247259, 0), (368819, 0), (82264, 0), (1080, 0)], [(21, 0), (24862, 0), (263742, 0), (358592, 0), (72037, 0), (746, 0)], [(44, 0), (29799, 0), (279939, 0), (347049, 0), (62669, 0), (500, 0)], [(83, 0), (35431, 0), (295686, 0), (334326, 0), (54151, 0), (323, 0)], [(146, 0), (41801, 0), (310821, 0), (320571, 0), (46461, 0), (200, 0)], [(242, 0), (48949, 0), (325184, 0), (305934, 0), (39574, 0), (117, 0)], [(383, 0), (56907, 0), (338617, 0), (290577, 0), (33452, 0), (64, 0)], [(582, 0), (65704, 0), (350964, 0), (274664, 0), (28054, 0), (32, 0)], [(857, 0), (75351, 0), (362091, 0), (258351, 0), (23336, 0), (14, 0)], [(1226, 0), (85861, 0), (371856, 0), (241806, 0), (19246, 0), (5, 0)], [(1713, 0), (97224, 0), (380149, 0), (225179, 0), (15734, 0), (1, 0)], [(2342, 0), (109432, 0), (386852, 0), (208632, 0), (12742, 0)], [(3144, 0), (122449, 0), (391889, 0), (192299, 0), (10219, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail3x2N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 4151 136236 395186 176316 8111 0 0 0 40 3 1023812397 573092273 128314860 14364400 804000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 5401 150731 396701 160801 6366 0 0 0 20 6 2105579214 1172063791 260963205 29051300 1617000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 6934 165864 396404 145864 4934 0 0 0 40 3 1082419218 599189402 132672600 14687800 813000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 8797 181537 394307 131587 3772 0 0 0 20 6 2225424438 1225134457 269775975 29701700 1635000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 11039 197644 390434 118044 2839 0 0 0 40 3 1143679653 626167817 137127900 15014800 822000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 13711 214061 384841 105286 2100 0 0 0 20 6 2350665510 1279987261 278784945 30359300 1653000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 3 16871 230646 377606 93351 1523 0 0 0 40 3 1207682811 654047138 141681840 15345400 831000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 9 20569 247259 368819 82264 1080 0 0 0 20 6 2481482610 1336661659 287992275 31024100 1671000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 21 24862 263742 358592 72037 746 0 0 0 40 3 1274519772 682847201 146335500 15679600 840000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 44 29799 279939 347049 62669 500 0 0 0 20 6 2618059890 1395197539 297400125 31696100 1689000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 83 35431 295686 334326 54151 323 0 0 0 40 3 1344283611 712588058 151089960 16017400 849000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 146 41801 310821 320571 46461 200 0 0 0 20 6 2760585510 1455635221 307010655 32375300 1707000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 242 48949 325184 305934 39574 117 0 0 0 40 3 1417069419 743289977 155946300 16358800 858000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 383 56907 338617 290577 33452 64 0 0 0 20 6 2909251686 1518015457 316826025 33061700 1725000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 582 65704 350964 274664 28054 32 0 0 0 40 3 1492974324 774973442 160905600 16703800 867000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 857 75351 362091 258351 23336 14 0 0 0 20 6 3064254726 1582379431 326848395 33755300 1743000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1226 85861 371856 241806 19246 5 0 0 0 40 3 1572097515 807659153 165968940 17052400 876000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1713 97224 380149 225179 15734 1 0 0 0 20 6 3225795084 1648768759 337079925 34456100 1761000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2342 109432 386852 208632 12742 0 0 0 0 40 3 1654540260 841368026 171137400 17404600 885000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 3144 122449 391889 192299 10219 0 0 0 0 20 6 3394077390 1717225489 347522775 35164100 1779000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail3x3N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 1811033352 (Nat.mul (Nat.add 1038956959 (Nat.mul (Nat.add 238405125 (Nat.mul (Nat.add 27352100 (Nat.mul (Nat.add 1569000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 931790313 (Nat.mul (Nat.add 531501698 (Nat.mul (Nat.add 121265760 (Nat.mul (Nat.add 13833400 (Nat.mul (Nat.add 789000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 1917340608 (Nat.mul (Nat.add 1087464841 (Nat.mul (Nat.add 246705255 (Nat.mul (Nat.add 27983300 (Nat.mul (Nat.add 1587000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 986167053 (Nat.mul (Nat.add 556173017 (Nat.mul (Nat.add 125463300 (Nat.mul (Nat.add 14150800 (Nat.mul (Nat.add 798000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 2028582288 (Nat.mul (Nat.add 1137651757 (Nat.mul (Nat.add 255195825 (Nat.mul (Nat.add 28621700 (Nat.mul (Nat.add 1605000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 1043053218 (Nat.mul (Nat.add 581693402 (Nat.mul (Nat.add 129756600 (Nat.mul (Nat.add 14471800 (Nat.mul (Nat.add 807000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 2144928204 (Nat.mul (Nat.add 1189556011 (Nat.mul (Nat.add 263878995 (Nat.mul (Nat.add 29267300 (Nat.mul (Nat.add 1623000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 1102534677 (Nat.mul (Nat.add 608082113 (Nat.mul (Nat.add 134146740 (Nat.mul (Nat.add 14796400 (Nat.mul (Nat.add 816000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 2266552026 (Nat.mul (Nat.add 1243216339 (Nat.mul (Nat.add 272756925 (Nat.mul (Nat.add 29920100 (Nat.mul (Nat.add 1641000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 1164699234 (Nat.mul (Nat.add 635358626 (Nat.mul (Nat.add 138634800 (Nat.mul (Nat.add 15124600 (Nat.mul (Nat.add 825000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 10 => Nat.div (Nat.add 2393631312 (Nat.mul (Nat.add 1298671909 (Nat.mul (Nat.add 281831775 (Nat.mul (Nat.add 30580100 (Nat.mul (Nat.add 1659000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 11 => Nat.div (Nat.add 1229636652 (Nat.mul (Nat.add 663542633 (Nat.mul (Nat.add 143221860 (Nat.mul (Nat.add 15456400 (Nat.mul (Nat.add 834000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 12 => Nat.div (Nat.add 2526347568 (Nat.mul (Nat.add 1355962321 (Nat.mul (Nat.add 291105705 (Nat.mul (Nat.add 31247300 (Nat.mul (Nat.add 1677000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 13 => Nat.div (Nat.add 1297438674 (Nat.mul (Nat.add 692654042 (Nat.mul (Nat.add 147909000 (Nat.mul (Nat.add 15791800 (Nat.mul (Nat.add 843000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 14 => Nat.div (Nat.add 2664886272 (Nat.mul (Nat.add 1415127607 (Nat.mul (Nat.add 300580875 (Nat.mul (Nat.add 31921700 (Nat.mul (Nat.add 1695000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 15 => Nat.div (Nat.add 1368199044 (Nat.mul (Nat.add 722712977 (Nat.mul (Nat.add 152697300 (Nat.mul (Nat.add 16130800 (Nat.mul (Nat.add 852000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 16 => Nat.div (Nat.add 2809436934 (Nat.mul (Nat.add 1476208231 (Nat.mul (Nat.add 310259445 (Nat.mul (Nat.add 32603300 (Nat.mul (Nat.add 1713000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 17 => Nat.div (Nat.add 1442013531 (Nat.mul (Nat.add 753739778 (Nat.mul (Nat.add 157587840 (Nat.mul (Nat.add 16473400 (Nat.mul (Nat.add 861000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 18 => Nat.div (Nat.add 2960193126 (Nat.mul (Nat.add 1539245089 (Nat.mul (Nat.add 320143575 (Nat.mul (Nat.add 33292100 (Nat.mul (Nat.add 1731000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 19 => Nat.div (Nat.add 1518979947 (Nat.mul (Nat.add 785755001 (Nat.mul (Nat.add 162581700 (Nat.mul (Nat.add 16819600 (Nat.mul (Nat.add 870000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 1080 | 2 => 88744 | 3 => 885083 | 4 => 4248197 | 5 => 13992186 | 6 => 36607150 | 7 => 81979189 | 8 => 164110403 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 1523 | 2 => 102489 | 3 => 969695 | 4 => 4541941 | 5 => 14750027 | 6 => 38236753 | 7 => 85076919 | 8 => 169497325 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 2100 | 2 => 117886 | 3 => 1060657 | 4 => 4851713 | 5 => 15540354 | 6 => 39923880 | 7 => 88267591 | 8 => 175024787 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 2839 | 2 => 135078 | 3 => 1158317 | 4 => 5178156 | 5 => 16364195 | 6 => 41670034 | 7 => 91553273 | 8 => 180695512 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 3772 | 2 => 154219 | 3 => 1263041 | 4 => 5521938 | 5 => 17222610 | 6 => 43476757 | 7 => 94936079 | 8 => 186512276 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 4934 | 2 => 175468 | 3 => 1375202 | 4 => 5883736 | 5 => 18116670 | 6 => 45345604 | 7 => 98418138 | 8 => 192477872 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 6366 | 2 => 198997 | 3 => 1495193 | 4 => 6264254 | 5 => 19047480 | 6 => 47278171 | 7 => 102001627 | 8 => 198595148 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 8111 | 2 => 224982 | 3 => 1623413 | 4 => 6664204 | 5 => 20016155 | 6 => 49276066 | 7 => 105688737 | 8 => 204866968 | _ => 0
    | 8 => match n with | 0 => 0 | 1 => 10219 | 2 => 253613 | 3 => 1760282 | 4 => 7084326 | 5 => 21023845 | 6 => 51340939 | 7 => 109481708 | 8 => 211296252 | _ => 0
    | 9 => match n with | 0 => 0 | 1 => 12742 | 2 => 285084 | 3 => 1906226 | 4 => 7525368 | 5 => 22071710 | 6 => 53474452 | 7 => 113382794 | 8 => 217885936 | _ => 0
    | 10 => match n with | 0 => 1 | 1 => 15740 | 2 => 319604 | 3 => 2061693 | 4 => 7988107 | 5 => 23160946 | 6 => 55678310 | 7 => 117394299 | 8 => 224639013 | _ => 0
    | 11 => match n with | 0 => 5 | 1 => 19276 | 2 => 357387 | 3 => 2227138 | 4 => 8473329 | 5 => 24292760 | 6 => 57954231 | 7 => 121518542 | 8 => 231558493 | _ => 0
    | 12 => match n with | 0 => 14 | 1 => 23420 | 2 => 398661 | 3 => 2403037 | 4 => 8981848 | 5 => 25468394 | 6 => 60303975 | 7 => 125757891 | 8 => 238647442 | _ => 0
    | 13 => match n with | 0 => 32 | 1 => 28246 | 2 => 443660 | 3 => 2589874 | 4 => 9514488 | 5 => 26689102 | 6 => 62729316 | 7 => 130114730 | 8 => 245908944 | _ => 0
    | 14 => match n with | 0 => 64 | 1 => 33836 | 2 => 492633 | 3 => 2788155 | 4 => 10072102 | 5 => 27956174 | 6 => 65232071 | 7 => 134591493 | 8 => 253346140 | _ => 0
    | 15 => match n with | 0 => 117 | 1 => 40276 | 2 => 545835 | 3 => 2998394 | 4 => 10655553 | 5 => 29270912 | 6 => 67814071 | 7 => 139190630 | 8 => 260962189 | _ => 0
    | 16 => match n with | 0 => 200 | 1 => 47661 | 2 => 603537 | 3 => 3221128 | 4 => 11265734 | 5 => 30634655 | 6 => 70477191 | 7 => 143914642 | 8 => 268760308 | _ => 0
    | 17 => match n with | 0 => 323 | 1 => 56089 | 2 => 666015 | 3 => 3456901 | 4 => 11903547 | 5 => 32048753 | 6 => 73223319 | 7 => 148766045 | 8 => 276743731 | _ => 0
    | 18 => match n with | 0 => 500 | 1 => 65669 | 2 => 733563 | 3 => 3706282 | 4 => 12569926 | 5 => 33514595 | 6 => 76054389 | 7 => 153747408 | 8 => 284915752 | _ => 0
    | 19 => match n with | 0 => 746 | 1 => 76513 | 2 => 806480 | 3 => 3969847 | 4 => 13265814 | 5 => 35033581 | 6 => 78972348 | 7 => 158861315 | 8 => 293279682 | _ => 0
    | _ => 0

private theorem tabTail3x3N_eq (n i : ℕ) : (0, tabTail3x3N n i) = toneAt 5 n [[(0, 0), (0, 1080), (0, 82264), (0, 368819), (0, 247259), (0, 20569), (0, 9)], [(0, 0), (0, 1523), (0, 93351), (0, 377606), (0, 230646), (0, 16871), (0, 3)], [(0, 0), (0, 2100), (0, 105286), (0, 384841), (0, 214061), (0, 13711), (0, 1)], [(0, 0), (0, 2839), (0, 118044), (0, 390434), (0, 197644), (0, 11039)], [(0, 0), (0, 3772), (0, 131587), (0, 394307), (0, 181537), (0, 8797)], [(0, 0), (0, 4934), (0, 145864), (0, 396404), (0, 165864), (0, 6934)], [(0, 0), (0, 6366), (0, 160801), (0, 396701), (0, 150731), (0, 5401)], [(0, 0), (0, 8111), (0, 176316), (0, 395186), (0, 136236), (0, 4151)], [(0, 0), (0, 10219), (0, 192299), (0, 391889), (0, 122449), (0, 3144)], [(0, 0), (0, 12742), (0, 208632), (0, 386852), (0, 109432), (0, 2342)], [(0, 1), (0, 15734), (0, 225179), (0, 380149), (0, 97224), (0, 1713)], [(0, 5), (0, 19246), (0, 241806), (0, 371856), (0, 85861), (0, 1226)], [(0, 14), (0, 23336), (0, 258351), (0, 362091), (0, 75351), (0, 857)], [(0, 32), (0, 28054), (0, 274664), (0, 350964), (0, 65704), (0, 582)], [(0, 64), (0, 33452), (0, 290577), (0, 338617), (0, 56907), (0, 383)], [(0, 117), (0, 39574), (0, 305934), (0, 325184), (0, 48949), (0, 242)], [(0, 200), (0, 46461), (0, 320571), (0, 310821), (0, 41801), (0, 146)], [(0, 323), (0, 54151), (0, 334326), (0, 295686), (0, 35431), (0, 83)], [(0, 500), (0, 62669), (0, 347049), (0, 279939), (0, 29799), (0, 44)], [(0, 746), (0, 72037), (0, 358592), (0, 263742), (0, 24862), (0, 21)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail3x3N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 1080 82264 368819 247259 20569 9 0 0 20 6 1811033352 1038956959 238405125 27352100 1569000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1523 93351 377606 230646 16871 3 0 0 40 3 931790313 531501698 121265760 13833400 789000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 2100 105286 384841 214061 13711 1 0 0 20 6 1917340608 1087464841 246705255 27983300 1587000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 2839 118044 390434 197644 11039 0 0 0 40 3 986167053 556173017 125463300 14150800 798000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 3772 131587 394307 181537 8797 0 0 0 20 6 2028582288 1137651757 255195825 28621700 1605000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4934 145864 396404 165864 6934 0 0 0 40 3 1043053218 581693402 129756600 14471800 807000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 6366 160801 396701 150731 5401 0 0 0 20 6 2144928204 1189556011 263878995 29267300 1623000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 8111 176316 395186 136236 4151 0 0 0 40 3 1102534677 608082113 134146740 14796400 816000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 10219 192299 391889 122449 3144 0 0 0 20 6 2266552026 1243216339 272756925 29920100 1641000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 12742 208632 386852 109432 2342 0 0 0 40 3 1164699234 635358626 138634800 15124600 825000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 15734 225179 380149 97224 1713 0 0 0 20 6 2393631312 1298671909 281831775 30580100 1659000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 5 19246 241806 371856 85861 1226 0 0 0 40 3 1229636652 663542633 143221860 15456400 834000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 14 23336 258351 362091 75351 857 0 0 0 20 6 2526347568 1355962321 291105705 31247300 1677000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 32 28054 274664 350964 65704 582 0 0 0 40 3 1297438674 692654042 147909000 15791800 843000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 64 33452 290577 338617 56907 383 0 0 0 20 6 2664886272 1415127607 300580875 31921700 1695000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 117 39574 305934 325184 48949 242 0 0 0 40 3 1368199044 722712977 152697300 16130800 852000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 200 46461 320571 310821 41801 146 0 0 0 20 6 2809436934 1476208231 310259445 32603300 1713000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 323 54151 334326 295686 35431 83 0 0 0 40 3 1442013531 753739778 157587840 16473400 861000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 500 62669 347049 279939 29799 44 0 0 0 20 6 2960193126 1539245089 320143575 33292100 1731000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 746 72037 358592 263742 24862 21 0 0 0 40 3 1518979947 785755001 162581700 16819600 870000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail3x4N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 39925608 (Nat.mul (Nat.add 23994181 (Nat.mul (Nat.add 5767035 (Nat.mul (Nat.add 692950 (Nat.mul (Nat.add 41625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 84766788 (Nat.mul (Nat.add 50337087 (Nat.mul (Nat.add 11954855 (Nat.mul (Nat.add 1419400 (Nat.mul (Nat.add 84250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 44960736 (Nat.mul (Nat.add 26385489 (Nat.mul (Nat.add 6192875 (Nat.mul (Nat.add 726650 (Nat.mul (Nat.add 42625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 95323890 (Nat.mul (Nat.add 55292069 (Nat.mul (Nat.add 12826875 (Nat.mul (Nat.add 1487600 (Nat.mul (Nat.add 86250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 50491431 (Nat.mul (Nat.add 28951209 (Nat.mul (Nat.add 6639175 (Nat.mul (Nat.add 761150 (Nat.mul (Nat.add 43625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 106907418 (Nat.mul (Nat.add 60604107 (Nat.mul (Nat.add 13740295 (Nat.mul (Nat.add 1557400 (Nat.mul (Nat.add 88250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 56553399 (Nat.mul (Nat.add 31699621 (Nat.mul (Nat.add 7106415 (Nat.mul (Nat.add 796450 (Nat.mul (Nat.add 44625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 119590452 (Nat.mul (Nat.add 66289953 (Nat.mul (Nat.add 14696075 (Nat.mul (Nat.add 1628800 (Nat.mul (Nat.add 90250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 63184023 (Nat.mul (Nat.add 34639197 (Nat.mul (Nat.add 7595075 (Nat.mul (Nat.add 832550 (Nat.mul (Nat.add 45625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 133449462 (Nat.mul (Nat.add 72366743 (Nat.mul (Nat.add 15695175 (Nat.mul (Nat.add 1701800 (Nat.mul (Nat.add 92250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 1277 | 3 => 22194 | 4 => 134151 | 5 => 501548 | 6 => 1421785 | 7 => 3365262 | 8 => 7015379 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 2 | 2 => 1854 | 3 => 27441 | 4 => 155663 | 5 => 562420 | 6 => 1560612 | 7 => 3640139 | 8 => 7507901 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 8 | 2 => 2621 | 3 => 33634 | 4 => 179847 | 5 => 629060 | 6 => 1710073 | 7 => 3932686 | 8 => 8027699 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 23 | 2 => 3622 | 3 => 40896 | 4 => 206945 | 5 => 701869 | 6 => 1870768 | 7 => 4243742 | 8 => 8575891 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 53 | 2 => 4906 | 3 => 49359 | 4 => 237212 | 5 => 781265 | 6 => 2043318 | 7 => 4574171 | 8 => 9153624 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 107 | 2 => 6529 | 3 => 59166 | 4 => 270918 | 5 => 867685 | 6 => 2228367 | 7 => 4924864 | 8 => 9762076 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 197 | 2 => 8554 | 3 => 70471 | 4 => 308348 | 5 => 961585 | 6 => 2426582 | 7 => 5296739 | 8 => 10402456 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 338 | 2 => 11051 | 3 => 83439 | 4 => 349802 | 5 => 1063440 | 6 => 2638653 | 7 => 5690741 | 8 => 11076004 | _ => 0
    | 8 => match n with | 0 => 0 | 1 => 549 | 2 => 14098 | 3 => 98247 | 4 => 395596 | 5 => 1173745 | 6 => 2865294 | 7 => 6107843 | 8 => 11783992 | _ => 0
    | 9 => match n with | 0 => 0 | 1 => 853 | 2 => 17781 | 3 => 115084 | 4 => 446062 | 5 => 1293015 | 6 => 3107243 | 7 => 6549046 | 8 => 12527724 | _ => 0
    | _ => 0

private theorem tabTail3x4N_eq (n i : ℕ) : (tabTail3x4N n i, 0) = toneAt 5 n [[(0, 0), (0, 0), (1277, 0), (14532, 0), (20142, 0), (4012, 0), (37, 0)], [(0, 0), (2, 0), (1842, 0), (16347, 0), (18787, 0), (3007, 0), (15, 0)], [(0, 0), (8, 0), (2573, 0), (18028, 0), (17198, 0), (2188, 0), (5, 0)], [(0, 0), (23, 0), (3484, 0), (19509, 0), (15439, 0), (1544, 0), (1, 0)], [(0, 0), (53, 0), (4588, 0), (20718, 0), (13588, 0), (1053, 0)], [(0, 0), (107, 0), (5887, 0), (21597, 0), (11717, 0), (692, 0)], [(0, 0), (197, 0), (7372, 0), (22102, 0), (9892, 0), (437, 0)], [(0, 0), (338, 0), (9023, 0), (22203, 0), (8173, 0), (263, 0)], [(0, 0), (549, 0), (10804, 0), (21894, 0), (6604, 0), (149, 0)], [(0, 0), (853, 0), (12663, 0), (21193, 0), (5213, 0), (78, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail3x4N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 0 1277 14532 20142 4012 37 0 0 40 3 39925608 23994181 5767035 692950 41625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 2 1842 16347 18787 3007 15 0 0 20 6 84766788 50337087 11954855 1419400 84250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 8 2573 18028 17198 2188 5 0 0 40 3 44960736 26385489 6192875 726650 42625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 23 3484 19509 15439 1544 1 0 0 20 6 95323890 55292069 12826875 1487600 86250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 53 4588 20718 13588 1053 0 0 0 40 3 50491431 28951209 6639175 761150 43625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 107 5887 21597 11717 692 0 0 0 20 6 106907418 60604107 13740295 1557400 88250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 197 7372 22102 9892 437 0 0 0 40 3 56553399 31699621 7106415 796450 44625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 338 9023 22203 8173 263 0 0 0 20 6 119590452 66289953 14696075 1628800 90250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 549 10804 21894 6604 149 0 0 0 40 3 63184023 34639197 7595075 832550 45625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 853 12663 21193 5213 78 0 0 0 20 6 133449462 72366743 15695175 1701800 92250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail3x5N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 180180 (Nat.mul (Nat.add 140274 (Nat.mul (Nat.add 43550 (Nat.mul (Nat.add 6740 (Nat.mul (Nat.add 520 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 1 => Nat.div (Nat.add 436170 (Nat.mul (Nat.add 326693 (Nat.mul (Nat.add 97605 (Nat.mul (Nat.add 14540 (Nat.mul (Nat.add 1080 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 2 => Nat.div (Nat.add 262080 (Nat.mul (Nat.add 189144 (Nat.mul (Nat.add 54460 (Nat.mul (Nat.add 7820 (Nat.mul (Nat.add 560 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 3 => Nat.div (Nat.add 625800 (Nat.mul (Nat.add 435753 (Nat.mul (Nat.add 121075 (Nat.mul (Nat.add 16780 (Nat.mul (Nat.add 1160 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 4 | 5 => 84 | 6 => 504 | 7 => 1848 | 8 => 5148 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 11 | 5 => 141 | 6 => 722 | 7 => 2438 | 8 => 6453 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 24 | 5 => 224 | 6 => 1008 | 7 => 3168 | 8 => 8008 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 47 | 5 => 342 | 6 => 1378 | 7 => 4063 | 8 => 9849 | _ => 0
    | _ => 0

private theorem tabTail3x5N_eq (n i : ℕ) : (0, tabTail3x5N n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (0, 60), (0, 60), (0, 4)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 11), (0, 75), (0, 41), (0, 1)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (0, 80), (0, 24)], [(0, 0), (0, 0), (0, 0), (0, 1), (0, 41), (0, 75), (0, 11)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail3x5N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 0 4 60 60 4 0 8 15 180180 140274 43550 6740 520 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 11 75 41 1 0 4 30 436170 326693 97605 14540 1080 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 24 80 24 0 0 8 15 262080 189144 54460 7820 560 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 1 41 75 11 0 0 4 30 625800 435753 121075 16780 1160 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalTail3 (n m : ℕ) : Note :=
  let p0 := tabTail3x0N (Nat.div m 4) (Nat.mod m 4)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (p0, 0)
  | true =>
    let d1 := Nat.sub m (Nat.mul 3 n)
    let n1 := tabTail3x1N (Nat.div d1 10) (Nat.mod d1 10)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (p0, n1)
    | true =>
      let d2 := Nat.sub m (Nat.mul 4 n)
      let p2 := tabTail3x2N (Nat.div d2 20) (Nat.mod d2 20)
      match Nat.ble (Nat.mul 8 n) m with
      | false => (Nat.add p0 p2, n1)
      | true =>
        let d3 := Nat.sub m (Nat.mul 8 n)
        let n3 := tabTail3x3N (Nat.div d3 20) (Nat.mod d3 20)
        match Nat.ble (Nat.mul 9 n) m with
        | false => (Nat.add p0 p2, Nat.add n1 n3)
        | true =>
          let d4 := Nat.sub m (Nat.mul 9 n)
          let p4 := tabTail3x4N (Nat.div d4 10) (Nat.mod d4 10)
          match Nat.ble (Nat.mul 12 n) m with
          | false => (Nat.add (Nat.add p0 p2) p4, Nat.add n1 n3)
          | true =>
            let d5 := Nat.sub m (Nat.mul 12 n)
            let n5 := tabTail3x5N (Nat.div d5 4) (Nat.mod d5 4)
            (Nat.add (Nat.add p0 p2) p4, Nat.add (Nat.add n1 n3) n5)

theorem evalTail3_eq (n m : ℕ) : evalTail3 n m = applyChannels n m tailLane3 := by
  have h0 := tabTail3x0N_eq (m / 4) (m % 4)
  have h1 := tabTail3x1N_eq ((m - 3 * n) / 10) ((m - 3 * n) % 10)
  have h2 := tabTail3x2N_eq ((m - 4 * n) / 20) ((m - 4 * n) % 20)
  have h3 := tabTail3x3N_eq ((m - 8 * n) / 20) ((m - 8 * n) % 20)
  have h4 := tabTail3x4N_eq ((m - 9 * n) / 10) ((m - 9 * n) % 10)
  have h5 := tabTail3x5N_eq ((m - 12 * n) / 4) ((m - 12 * n) % 4)
  dsimp only [evalTail3, applyChannels, tailLane3, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      cases hb3 : Nat.ble (8 * n) m
      · have hlt : ¬ 8 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb3; contradiction
        simp [hle1, hle2, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
      · have hle3 : 8 * n ≤ m := Nat.ble_eq.mp hb3
        cases hb4 : Nat.ble (9 * n) m
        · have hlt : ¬ 9 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb4; contradiction
          simp [hle1, hle2, hle3, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
        · have hle4 : 9 * n ≤ m := Nat.ble_eq.mp hb4
          cases hb5 : Nat.ble (12 * n) m
          · have hlt : ¬ 12 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb5; contradiction
            simp [hle1, hle2, hle3, hle4, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
          · have hle5 : 12 * n ≤ m := Nat.ble_eq.mp hb5
            simp [hle1, hle2, hle3, hle4, hle5, blend, amplify, quiet, Nat.add_assoc]

private def tabTail4x0N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 2782530 (Nat.mul (Nat.add 1434503 (Nat.mul (Nat.add 295425 (Nat.mul (Nat.add 30380 (Nat.mul (Nat.add 1560 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 1 => Nat.div (Nat.add 1580040 (Nat.mul (Nat.add 794004 (Nat.mul (Nat.add 159400 (Nat.mul (Nat.add 15980 (Nat.mul (Nat.add 800 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 2 => Nat.div (Nat.add 3577530 (Nat.mul (Nat.add 1753503 (Nat.mul (Nat.add 343375 (Nat.mul (Nat.add 33580 (Nat.mul (Nat.add 1640 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 3 => Nat.div (Nat.add 2018940 (Nat.mul (Nat.add 965794 (Nat.mul (Nat.add 184590 (Nat.mul (Nat.add 17620 (Nat.mul (Nat.add 840 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 11 | 2 => 141 | 3 => 722 | 4 => 2438 | 5 => 6453 | 6 => 14539 | 7 => 29204 | 8 => 53820 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 24 | 2 => 224 | 3 => 1008 | 4 => 3168 | 5 => 8008 | 6 => 17472 | 7 => 34272 | 8 => 62016 | _ => 0
    | 2 => match n with | 0 => 1 | 1 => 47 | 2 => 342 | 3 => 1378 | 4 => 4063 | 5 => 9849 | 6 => 20860 | 7 => 40020 | 8 => 71181 | _ => 0
    | 3 => match n with | 0 => 4 | 1 => 84 | 2 => 504 | 3 => 1848 | 4 => 5148 | 5 => 12012 | 6 => 24752 | 7 => 46512 | 8 => 81396 | _ => 0
    | _ => 0

private theorem tabTail4x0N_eq (n i : ℕ) : (tabTail4x0N n i, 0) = toneAt 5 n [[(0, 0), (11, 0), (75, 0), (41, 0), (1, 0)], [(0, 0), (24, 0), (80, 0), (24, 0)], [(1, 0), (41, 0), (75, 0), (11, 0)], [(4, 0), (60, 0), (60, 0), (4, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail4x0N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 0 0 4 30 2782530 1434503 295425 30380 1560 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 0 0 8 15 1580040 794004 159400 15980 800 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 0 0 4 30 3577530 1753503 343375 33580 1640 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 0 0 8 15 2018940 965794 184590 17620 840 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail4x1N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 56553399 (Nat.mul (Nat.add 31699621 (Nat.mul (Nat.add 7106415 (Nat.mul (Nat.add 796450 (Nat.mul (Nat.add 44625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 119590452 (Nat.mul (Nat.add 66289953 (Nat.mul (Nat.add 14696075 (Nat.mul (Nat.add 1628800 (Nat.mul (Nat.add 90250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 63184023 (Nat.mul (Nat.add 34639197 (Nat.mul (Nat.add 7595075 (Nat.mul (Nat.add 832550 (Nat.mul (Nat.add 45625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 133449462 (Nat.mul (Nat.add 72366743 (Nat.mul (Nat.add 15695175 (Nat.mul (Nat.add 1701800 (Nat.mul (Nat.add 92250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 70422399 (Nat.mul (Nat.add 37778601 (Nat.mul (Nat.add 8105635 (Nat.mul (Nat.add 869450 (Nat.mul (Nat.add 46625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 148564380 (Nat.mul (Nat.add 78851997 (Nat.mul (Nat.add 16738555 (Nat.mul (Nat.add 1776400 (Nat.mul (Nat.add 94250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 78309375 (Nat.mul (Nat.add 41126689 (Nat.mul (Nat.add 8638575 (Nat.mul (Nat.add 907150 (Nat.mul (Nat.add 47625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 165018684 (Nat.mul (Nat.add 85763619 (Nat.mul (Nat.add 17827175 (Nat.mul (Nat.add 1852600 (Nat.mul (Nat.add 96250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 86887590 (Nat.mul (Nat.add 44692509 (Nat.mul (Nat.add 9194375 (Nat.mul (Nat.add 945650 (Nat.mul (Nat.add 48625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 182899470 (Nat.mul (Nat.add 93119897 (Nat.mul (Nat.add 18961995 (Nat.mul (Nat.add 1930400 (Nat.mul (Nat.add 98250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 197 | 2 => 8554 | 3 => 70471 | 4 => 308348 | 5 => 961585 | 6 => 2426582 | 7 => 5296739 | 8 => 10402456 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 338 | 2 => 11051 | 3 => 83439 | 4 => 349802 | 5 => 1063440 | 6 => 2638653 | 7 => 5690741 | 8 => 11076004 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 549 | 2 => 14098 | 3 => 98247 | 4 => 395596 | 5 => 1173745 | 6 => 2865294 | 7 => 6107843 | 8 => 11783992 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 853 | 2 => 17781 | 3 => 115084 | 4 => 446062 | 5 => 1293015 | 6 => 3107243 | 7 => 6549046 | 8 => 12527724 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 1277 | 2 => 22194 | 3 => 134151 | 4 => 501548 | 5 => 1421785 | 6 => 3365262 | 7 => 7015379 | 8 => 13308536 | _ => 0
    | 5 => match n with | 0 => 2 | 1 => 1854 | 2 => 27441 | 3 => 155663 | 4 => 562420 | 5 => 1560612 | 6 => 3640139 | 7 => 7507901 | 8 => 14127798 | _ => 0
    | 6 => match n with | 0 => 8 | 1 => 2621 | 2 => 33634 | 3 => 179847 | 4 => 629060 | 5 => 1710073 | 6 => 3932686 | 7 => 8027699 | 8 => 14986912 | _ => 0
    | 7 => match n with | 0 => 23 | 1 => 3622 | 2 => 40896 | 3 => 206945 | 4 => 701869 | 5 => 1870768 | 6 => 4243742 | 7 => 8575891 | 8 => 15887315 | _ => 0
    | 8 => match n with | 0 => 53 | 1 => 4906 | 2 => 49359 | 3 => 237212 | 4 => 781265 | 5 => 2043318 | 6 => 4574171 | 7 => 9153624 | 8 => 16830477 | _ => 0
    | 9 => match n with | 0 => 107 | 1 => 6529 | 2 => 59166 | 3 => 270918 | 4 => 867685 | 5 => 2228367 | 6 => 4924864 | 7 => 9762076 | 8 => 17817903 | _ => 0
    | _ => 0

private theorem tabTail4x1N_eq (n i : ℕ) : (0, tabTail4x1N n i) = toneAt 5 n [[(0, 0), (0, 197), (0, 7372), (0, 22102), (0, 9892), (0, 437)], [(0, 0), (0, 338), (0, 9023), (0, 22203), (0, 8173), (0, 263)], [(0, 0), (0, 549), (0, 10804), (0, 21894), (0, 6604), (0, 149)], [(0, 0), (0, 853), (0, 12663), (0, 21193), (0, 5213), (0, 78)], [(0, 0), (0, 1277), (0, 14532), (0, 20142), (0, 4012), (0, 37)], [(0, 2), (0, 1842), (0, 16347), (0, 18787), (0, 3007), (0, 15)], [(0, 8), (0, 2573), (0, 18028), (0, 17198), (0, 2188), (0, 5)], [(0, 23), (0, 3484), (0, 19509), (0, 15439), (0, 1544), (0, 1)], [(0, 53), (0, 4588), (0, 20718), (0, 13588), (0, 1053)], [(0, 107), (0, 5887), (0, 21597), (0, 11717), (0, 692)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail4x1N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 197 7372 22102 9892 437 0 0 0 40 3 56553399 31699621 7106415 796450 44625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 338 9023 22203 8173 263 0 0 0 20 6 119590452 66289953 14696075 1628800 90250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 549 10804 21894 6604 149 0 0 0 40 3 63184023 34639197 7595075 832550 45625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 853 12663 21193 5213 78 0 0 0 20 6 133449462 72366743 15695175 1701800 92250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1277 14532 20142 4012 37 0 0 0 40 3 70422399 37778601 8105635 869450 46625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 2 1842 16347 18787 3007 15 0 0 0 20 6 148564380 78851997 16738555 1776400 94250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 8 2573 18028 17198 2188 5 0 0 0 40 3 78309375 41126689 8638575 907150 47625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 23 3484 19509 15439 1544 1 0 0 0 20 6 165018684 85763619 17827175 1852600 96250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 53 4588 20718 13588 1053 0 0 0 0 40 3 86887590 44692509 9194375 945650 48625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 107 5887 21597 11717 692 0 0 0 0 20 6 182899470 93119897 18961995 1930400 98250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail4x2N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 1004848722 (Nat.mul (Nat.add 564585118 (Nat.mul (Nat.add 126883740 (Nat.mul (Nat.add 14257400 (Nat.mul (Nat.add 801000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 2066793966 (Nat.mul (Nat.add 1154761649 (Nat.mul (Nat.add 258068775 (Nat.mul (Nat.add 28836100 (Nat.mul (Nat.add 1611000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 1062590409 (Nat.mul (Nat.add 590392801 (Nat.mul (Nat.add 131209200 (Nat.mul (Nat.add 14579600 (Nat.mul (Nat.add 810000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 2184879816 (Nat.mul (Nat.add 1207246949 (Nat.mul (Nat.add 266816625 (Nat.mul (Nat.add 29484100 (Nat.mul (Nat.add 1629000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 1122956442 (Nat.mul (Nat.add 617075278 (Nat.mul (Nat.add 135631860 (Nat.mul (Nat.add 14905400 (Nat.mul (Nat.add 819000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 2308302324 (Nat.mul (Nat.add 1261501331 (Nat.mul (Nat.add 275759955 (Nat.mul (Nat.add 30139300 (Nat.mul (Nat.add 1647000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 1186035276 (Nat.mul (Nat.add 644652097 (Nat.mul (Nat.add 140152800 (Nat.mul (Nat.add 15234800 (Nat.mul (Nat.add 828000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 2437240362 (Nat.mul (Nat.add 1317564107 (Nat.mul (Nat.add 284900925 (Nat.mul (Nat.add 30801700 (Nat.mul (Nat.add 1665000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 1251917331 (Nat.mul (Nat.add 673143022 (Nat.mul (Nat.add 144773100 (Nat.mul (Nat.add 15567800 (Nat.mul (Nat.add 837000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 2571876750 (Nat.mul (Nat.add 1375475021 (Nat.mul (Nat.add 294241695 (Nat.mul (Nat.add 31471300 (Nat.mul (Nat.add 1683000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 10 => Nat.div (Nat.add 1320695016 (Nat.mul (Nat.add 702568033 (Nat.mul (Nat.add 149493840 (Nat.mul (Nat.add 15904400 (Nat.mul (Nat.add 846000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 11 => Nat.div (Nat.add 2712398310 (Nat.mul (Nat.add 1435274249 (Nat.mul (Nat.add 303784425 (Nat.mul (Nat.add 32148100 (Nat.mul (Nat.add 1701000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 12 => Nat.div (Nat.add 1392462747 (Nat.mul (Nat.add 732947326 (Nat.mul (Nat.add 154316100 (Nat.mul (Nat.add 16244600 (Nat.mul (Nat.add 855000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 13 => Nat.div (Nat.add 2858995896 (Nat.mul (Nat.add 1497002399 (Nat.mul (Nat.add 313531275 (Nat.mul (Nat.add 32832100 (Nat.mul (Nat.add 1719000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 14 => Nat.div (Nat.add 1467316971 (Nat.mul (Nat.add 764301313 (Nat.mul (Nat.add 159240960 (Nat.mul (Nat.add 16588400 (Nat.mul (Nat.add 864000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 15 => Nat.div (Nat.add 3011864454 (Nat.mul (Nat.add 1560700511 (Nat.mul (Nat.add 323484405 (Nat.mul (Nat.add 33523300 (Nat.mul (Nat.add 1737000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 16 => Nat.div (Nat.add 1545356187 (Nat.mul (Nat.add 796650622 (Nat.mul (Nat.add 164269500 (Nat.mul (Nat.add 16935800 (Nat.mul (Nat.add 873000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 17 => Nat.div (Nat.add 3171203046 (Nat.mul (Nat.add 1626410057 (Nat.mul (Nat.add 333645975 (Nat.mul (Nat.add 34221700 (Nat.mul (Nat.add 1755000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 18 => Nat.div (Nat.add 1626680967 (Nat.mul (Nat.add 830016097 (Nat.mul (Nat.add 169402800 (Nat.mul (Nat.add 17286800 (Nat.mul (Nat.add 882000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 19 => Nat.div (Nat.add 3337214910 (Nat.mul (Nat.add 1694172941 (Nat.mul (Nat.add 344018145 (Nat.mul (Nat.add 34927300 (Nat.mul (Nat.add 1773000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 3446 | 2 => 147652 | 3 => 1227418 | 4 => 5405544 | 5 => 16932830 | 6 => 42868076 | 7 => 93798082 | 8 => 184557648 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 4529 | 2 => 168183 | 3 => 1337062 | 4 => 5761266 | 5 => 17814895 | 6 => 44716049 | 7 => 97246828 | 8 => 190473332 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 5867 | 2 => 190934 | 3 => 1454401 | 4 => 6135468 | 5 => 18733335 | 6 => 46627202 | 7 => 100796269 | 8 => 196539736 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 7504 | 2 => 216083 | 3 => 1579837 | 4 => 6528866 | 5 => 19689270 | 6 => 48603149 | 7 => 104448603 | 8 => 202759732 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 9486 | 2 => 243812 | 3 => 1713778 | 4 => 6942184 | 5 => 20683830 | 6 => 50645516 | 7 => 108206042 | 8 => 209136208 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 11866 | 2 => 274317 | 3 => 1856653 | 4 => 7376174 | 5 => 21718180 | 6 => 52755971 | 7 => 112070847 | 8 => 215672108 | _ => 0
    | 6 => match n with | 0 => 1 | 1 => 14700 | 2 => 307799 | 3 => 2008898 | 4 => 7831597 | 5 => 22793496 | 6 => 54936195 | 7 => 116045294 | 8 => 222370393 | _ => 0
    | 7 => match n with | 0 => 4 | 1 => 18051 | 2 => 344473 | 3 => 2170970 | 4 => 8309242 | 5 => 23910989 | 6 => 57187911 | 7 => 120131708 | 8 => 229234080 | _ => 0
    | 8 => match n with | 0 => 11 | 1 => 21985 | 2 => 384559 | 3 => 2343333 | 4 => 8809907 | 5 => 25071881 | 6 => 59512855 | 7 => 124332429 | 8 => 236266203 | _ => 0
    | 9 => match n with | 0 => 26 | 1 => 26577 | 2 => 428293 | 3 => 2526474 | 4 => 9334420 | 5 => 26277431 | 6 => 61912807 | 7 => 128649848 | 8 => 243469854 | _ => 0
    | 10 => match n with | 0 => 53 | 1 => 31904 | 2 => 475915 | 3 => 2720886 | 4 => 9883617 | 5 => 27528908 | 6 => 64389559 | 7 => 133086370 | 8 => 250848141 | _ => 0
    | 11 => match n with | 0 => 99 | 1 => 38053 | 2 => 527682 | 3 => 2927086 | 4 => 10458365 | 5 => 28827619 | 6 => 66944948 | 7 => 137644452 | 8 => 258404231 | _ => 0
    | 12 => match n with | 0 => 171 | 1 => 45113 | 2 => 583855 | 3 => 3145597 | 4 => 11059539 | 5 => 30174881 | 6 => 69580823 | 7 => 142326565 | 8 => 266141307 | _ => 0
    | 13 => match n with | 0 => 280 | 1 => 53184 | 2 => 644713 | 3 => 3376967 | 4 => 11688046 | 5 => 31572050 | 6 => 72299079 | 7 => 147135233 | 8 => 274062612 | _ => 0
    | 14 => match n with | 0 => 438 | 1 => 62369 | 2 => 710540 | 3 => 3621751 | 4 => 12344802 | 5 => 33020493 | 6 => 75101624 | 7 => 152072995 | 8 => 282171406 | _ => 0
    | 15 => match n with | 0 => 660 | 1 => 72781 | 2 => 781637 | 3 => 3880528 | 4 => 13030754 | 5 => 34521615 | 6 => 77990411 | 7 => 157142442 | 8 => 290471008 | _ => 0
    | 16 => match n with | 0 => 963 | 1 => 84537 | 2 => 858311 | 3 => 4153885 | 4 => 13746859 | 5 => 36076833 | 6 => 80967407 | 7 => 162346181 | 8 => 298964755 | _ => 0
    | 17 => match n with | 0 => 1368 | 1 => 97765 | 2 => 940887 | 3 => 4442434 | 4 => 14494106 | 5 => 37687603 | 6 => 84034625 | 7 => 167686872 | 8 => 307656044 | _ => 0
    | 18 => match n with | 0 => 1898 | 1 => 112597 | 2 => 1029696 | 3 => 4746795 | 4 => 15273494 | 5 => 39355393 | 6 => 87194092 | 7 => 173167191 | 8 => 316548290 | _ => 0
    | 19 => match n with | 0 => 2581 | 1 => 129177 | 2 => 1125088 | 3 => 5067614 | 4 => 16086055 | 5 => 41081711 | 6 => 90447882 | 7 => 178789868 | 8 => 325644969 | _ => 0
    | _ => 0

private theorem tabTail4x2N_eq (n i : ℕ) : (tabTail4x2N n i, 0) = toneAt 5 n [[(0, 0), (3446, 0), (126976, 0), (393196, 0), (186896, 0), (9486, 0)], [(0, 0), (4529, 0), (141009, 0), (395899, 0), (171059, 0), (7504, 0)], [(0, 0), (5867, 0), (155732, 0), (396802, 0), (155732, 0), (5867, 0)], [(0, 0), (7504, 0), (171059, 0), (395899, 0), (141009, 0), (4529, 0)], [(0, 0), (9486, 0), (186896, 0), (393196, 0), (126976, 0), (3446, 0)], [(0, 0), (11866, 0), (203121, 0), (388741, 0), (113691, 0), (2581, 0)], [(1, 0), (14694, 0), (219614, 0), (382584, 0), (101209, 0), (1898, 0)], [(4, 0), (18027, 0), (236227, 0), (374817, 0), (89557, 0), (1368, 0)], [(11, 0), (21919, 0), (252814, 0), (365534, 0), (78759, 0), (963, 0)], [(26, 0), (26421, 0), (269221, 0), (354851, 0), (68821, 0), (660, 0)], [(53, 0), (31586, 0), (285286, 0), (342896, 0), (59741, 0), (438, 0)], [(99, 0), (37459, 0), (300849, 0), (329809, 0), (51504, 0), (280, 0)], [(171, 0), (44087, 0), (315742, 0), (315742, 0), (44087, 0), (171, 0)], [(280, 0), (51504, 0), (329809, 0), (300849, 0), (37459, 0), (99, 0)], [(438, 0), (59741, 0), (342896, 0), (285286, 0), (31586, 0), (53, 0)], [(660, 0), (68821, 0), (354851, 0), (269221, 0), (26421, 0), (26, 0)], [(963, 0), (78759, 0), (365534, 0), (252814, 0), (21919, 0), (11, 0)], [(1368, 0), (89557, 0), (374817, 0), (236227, 0), (18027, 0), (4, 0)], [(1898, 0), (101209, 0), (382584, 0), (219614, 0), (14694, 0), (1, 0)], [(2581, 0), (113691, 0), (388741, 0), (203121, 0), (11866, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail4x2N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 3446 126976 393196 186896 9486 0 0 0 40 3 1004848722 564585118 126883740 14257400 801000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 4529 141009 395899 171059 7504 0 0 0 20 6 2066793966 1154761649 258068775 28836100 1611000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 5867 155732 396802 155732 5867 0 0 0 40 3 1062590409 590392801 131209200 14579600 810000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 7504 171059 395899 141009 4529 0 0 0 20 6 2184879816 1207246949 266816625 29484100 1629000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 9486 186896 393196 126976 3446 0 0 0 40 3 1122956442 617075278 135631860 14905400 819000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 11866 203121 388741 113691 2581 0 0 0 20 6 2308302324 1261501331 275759955 30139300 1647000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 14694 219614 382584 101209 1898 0 0 0 40 3 1186035276 644652097 140152800 15234800 828000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 18027 236227 374817 89557 1368 0 0 0 20 6 2437240362 1317564107 284900925 30801700 1665000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 11 21919 252814 365534 78759 963 0 0 0 40 3 1251917331 673143022 144773100 15567800 837000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 26 26421 269221 354851 68821 660 0 0 0 20 6 2571876750 1375475021 294241695 31471300 1683000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 53 31586 285286 342896 59741 438 0 0 0 40 3 1320695016 702568033 149493840 15904400 846000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 99 37459 300849 329809 51504 280 0 0 0 20 6 2712398310 1435274249 303784425 32148100 1701000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 171 44087 315742 315742 44087 171 0 0 0 40 3 1392462747 732947326 154316100 16244600 855000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 280 51504 329809 300849 37459 99 0 0 0 20 6 2858995896 1497002399 313531275 32832100 1719000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 438 59741 342896 285286 31586 53 0 0 0 40 3 1467316971 764301313 159240960 16588400 864000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 660 68821 354851 269221 26421 26 0 0 0 20 6 3011864454 1560700511 323484405 33523300 1737000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 963 78759 365534 252814 21919 11 0 0 0 40 3 1545356187 796650622 164269500 16935800 873000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1368 89557 374817 236227 18027 4 0 0 0 20 6 3171203046 1626410057 333645975 34221700 1755000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1898 101209 382584 219614 14694 1 0 0 0 40 3 1626680967 830016097 169402800 17286800 882000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2581 113691 388741 203121 11866 0 0 0 0 20 6 3337214910 1694172941 344018145 34927300 1773000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail4x3N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 1742826048 (Nat.mul (Nat.add 1007533601 (Nat.mul (Nat.add 232976505 (Nat.mul (Nat.add 26935300 (Nat.mul (Nat.add 1557000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 896894265 (Nat.mul (Nat.add 515517022 (Nat.mul (Nat.add 118520100 (Nat.mul (Nat.add 13623800 (Nat.mul (Nat.add 783000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 1845936264 (Nat.mul (Nat.add 1054943207 (Nat.mul (Nat.add 241150875 (Nat.mul (Nat.add 27561700 (Nat.mul (Nat.add 1575000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 949644870 (Nat.mul (Nat.add 539632897 (Nat.mul (Nat.add 122654400 (Nat.mul (Nat.add 13938800 (Nat.mul (Nat.add 792000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 1953869814 (Nat.mul (Nat.add 1104006551 (Nat.mul (Nat.add 249514245 (Nat.mul (Nat.add 28195300 (Nat.mul (Nat.add 1593000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 1004848722 (Nat.mul (Nat.add 564585118 (Nat.mul (Nat.add 126883740 (Nat.mul (Nat.add 14257400 (Nat.mul (Nat.add 801000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 2066793966 (Nat.mul (Nat.add 1154761649 (Nat.mul (Nat.add 258068775 (Nat.mul (Nat.add 28836100 (Nat.mul (Nat.add 1611000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 1062590409 (Nat.mul (Nat.add 590392801 (Nat.mul (Nat.add 131209200 (Nat.mul (Nat.add 14579600 (Nat.mul (Nat.add 810000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 2184879816 (Nat.mul (Nat.add 1207246949 (Nat.mul (Nat.add 266816625 (Nat.mul (Nat.add 29484100 (Nat.mul (Nat.add 1629000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 1122956442 (Nat.mul (Nat.add 617075278 (Nat.mul (Nat.add 135631860 (Nat.mul (Nat.add 14905400 (Nat.mul (Nat.add 819000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 10 => Nat.div (Nat.add 2308302324 (Nat.mul (Nat.add 1261501331 (Nat.mul (Nat.add 275759955 (Nat.mul (Nat.add 30139300 (Nat.mul (Nat.add 1647000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 11 => Nat.div (Nat.add 1186035276 (Nat.mul (Nat.add 644652097 (Nat.mul (Nat.add 140152800 (Nat.mul (Nat.add 15234800 (Nat.mul (Nat.add 828000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 12 => Nat.div (Nat.add 2437240362 (Nat.mul (Nat.add 1317564107 (Nat.mul (Nat.add 284900925 (Nat.mul (Nat.add 30801700 (Nat.mul (Nat.add 1665000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 13 => Nat.div (Nat.add 1251917331 (Nat.mul (Nat.add 673143022 (Nat.mul (Nat.add 144773100 (Nat.mul (Nat.add 15567800 (Nat.mul (Nat.add 837000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 14 => Nat.div (Nat.add 2571876750 (Nat.mul (Nat.add 1375475021 (Nat.mul (Nat.add 294241695 (Nat.mul (Nat.add 31471300 (Nat.mul (Nat.add 1683000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 15 => Nat.div (Nat.add 1320695016 (Nat.mul (Nat.add 702568033 (Nat.mul (Nat.add 149493840 (Nat.mul (Nat.add 15904400 (Nat.mul (Nat.add 846000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 16 => Nat.div (Nat.add 2712398310 (Nat.mul (Nat.add 1435274249 (Nat.mul (Nat.add 303784425 (Nat.mul (Nat.add 32148100 (Nat.mul (Nat.add 1701000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 17 => Nat.div (Nat.add 1392462747 (Nat.mul (Nat.add 732947326 (Nat.mul (Nat.add 154316100 (Nat.mul (Nat.add 16244600 (Nat.mul (Nat.add 855000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 18 => Nat.div (Nat.add 2858995896 (Nat.mul (Nat.add 1497002399 (Nat.mul (Nat.add 313531275 (Nat.mul (Nat.add 32832100 (Nat.mul (Nat.add 1719000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 19 => Nat.div (Nat.add 1467316971 (Nat.mul (Nat.add 764301313 (Nat.mul (Nat.add 159240960 (Nat.mul (Nat.add 16588400 (Nat.mul (Nat.add 864000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 660 | 2 => 72781 | 3 => 781637 | 4 => 3880528 | 5 => 13030754 | 6 => 34521615 | 7 => 77990411 | 8 => 157142442 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 963 | 2 => 84537 | 3 => 858311 | 4 => 4153885 | 5 => 13746859 | 6 => 36076833 | 7 => 80967407 | 8 => 162346181 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 1368 | 2 => 97765 | 3 => 940887 | 4 => 4442434 | 5 => 14494106 | 6 => 37687603 | 7 => 84034625 | 8 => 167686872 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 1898 | 2 => 112597 | 3 => 1029696 | 4 => 4746795 | 5 => 15273494 | 6 => 39355393 | 7 => 87194092 | 8 => 173167191 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 2581 | 2 => 129177 | 3 => 1125088 | 4 => 5067614 | 5 => 16086055 | 6 => 41081711 | 7 => 90447882 | 8 => 178789868 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 3446 | 2 => 147652 | 3 => 1227418 | 4 => 5405544 | 5 => 16932830 | 6 => 42868076 | 7 => 93798082 | 8 => 184557648 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 4529 | 2 => 168183 | 3 => 1337062 | 4 => 5761266 | 5 => 17814895 | 6 => 44716049 | 7 => 97246828 | 8 => 190473332 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 5867 | 2 => 190934 | 3 => 1454401 | 4 => 6135468 | 5 => 18733335 | 6 => 46627202 | 7 => 100796269 | 8 => 196539736 | _ => 0
    | 8 => match n with | 0 => 0 | 1 => 7504 | 2 => 216083 | 3 => 1579837 | 4 => 6528866 | 5 => 19689270 | 6 => 48603149 | 7 => 104448603 | 8 => 202759732 | _ => 0
    | 9 => match n with | 0 => 0 | 1 => 9486 | 2 => 243812 | 3 => 1713778 | 4 => 6942184 | 5 => 20683830 | 6 => 50645516 | 7 => 108206042 | 8 => 209136208 | _ => 0
    | 10 => match n with | 0 => 0 | 1 => 11866 | 2 => 274317 | 3 => 1856653 | 4 => 7376174 | 5 => 21718180 | 6 => 52755971 | 7 => 112070847 | 8 => 215672108 | _ => 0
    | 11 => match n with | 0 => 1 | 1 => 14700 | 2 => 307799 | 3 => 2008898 | 4 => 7831597 | 5 => 22793496 | 6 => 54936195 | 7 => 116045294 | 8 => 222370393 | _ => 0
    | 12 => match n with | 0 => 4 | 1 => 18051 | 2 => 344473 | 3 => 2170970 | 4 => 8309242 | 5 => 23910989 | 6 => 57187911 | 7 => 120131708 | 8 => 229234080 | _ => 0
    | 13 => match n with | 0 => 11 | 1 => 21985 | 2 => 384559 | 3 => 2343333 | 4 => 8809907 | 5 => 25071881 | 6 => 59512855 | 7 => 124332429 | 8 => 236266203 | _ => 0
    | 14 => match n with | 0 => 26 | 1 => 26577 | 2 => 428293 | 3 => 2526474 | 4 => 9334420 | 5 => 26277431 | 6 => 61912807 | 7 => 128649848 | 8 => 243469854 | _ => 0
    | 15 => match n with | 0 => 53 | 1 => 31904 | 2 => 475915 | 3 => 2720886 | 4 => 9883617 | 5 => 27528908 | 6 => 64389559 | 7 => 133086370 | 8 => 250848141 | _ => 0
    | 16 => match n with | 0 => 99 | 1 => 38053 | 2 => 527682 | 3 => 2927086 | 4 => 10458365 | 5 => 28827619 | 6 => 66944948 | 7 => 137644452 | 8 => 258404231 | _ => 0
    | 17 => match n with | 0 => 171 | 1 => 45113 | 2 => 583855 | 3 => 3145597 | 4 => 11059539 | 5 => 30174881 | 6 => 69580823 | 7 => 142326565 | 8 => 266141307 | _ => 0
    | 18 => match n with | 0 => 280 | 1 => 53184 | 2 => 644713 | 3 => 3376967 | 4 => 11688046 | 5 => 31572050 | 6 => 72299079 | 7 => 147135233 | 8 => 274062612 | _ => 0
    | 19 => match n with | 0 => 438 | 1 => 62369 | 2 => 710540 | 3 => 3621751 | 4 => 12344802 | 5 => 33020493 | 6 => 75101624 | 7 => 152072995 | 8 => 282171406 | _ => 0
    | _ => 0

private theorem tabTail4x3N_eq (n i : ℕ) : (0, tabTail4x3N n i) = toneAt 5 n [[(0, 0), (0, 660), (0, 68821), (0, 354851), (0, 269221), (0, 26421), (0, 26)], [(0, 0), (0, 963), (0, 78759), (0, 365534), (0, 252814), (0, 21919), (0, 11)], [(0, 0), (0, 1368), (0, 89557), (0, 374817), (0, 236227), (0, 18027), (0, 4)], [(0, 0), (0, 1898), (0, 101209), (0, 382584), (0, 219614), (0, 14694), (0, 1)], [(0, 0), (0, 2581), (0, 113691), (0, 388741), (0, 203121), (0, 11866)], [(0, 0), (0, 3446), (0, 126976), (0, 393196), (0, 186896), (0, 9486)], [(0, 0), (0, 4529), (0, 141009), (0, 395899), (0, 171059), (0, 7504)], [(0, 0), (0, 5867), (0, 155732), (0, 396802), (0, 155732), (0, 5867)], [(0, 0), (0, 7504), (0, 171059), (0, 395899), (0, 141009), (0, 4529)], [(0, 0), (0, 9486), (0, 186896), (0, 393196), (0, 126976), (0, 3446)], [(0, 0), (0, 11866), (0, 203121), (0, 388741), (0, 113691), (0, 2581)], [(0, 1), (0, 14694), (0, 219614), (0, 382584), (0, 101209), (0, 1898)], [(0, 4), (0, 18027), (0, 236227), (0, 374817), (0, 89557), (0, 1368)], [(0, 11), (0, 21919), (0, 252814), (0, 365534), (0, 78759), (0, 963)], [(0, 26), (0, 26421), (0, 269221), (0, 354851), (0, 68821), (0, 660)], [(0, 53), (0, 31586), (0, 285286), (0, 342896), (0, 59741), (0, 438)], [(0, 99), (0, 37459), (0, 300849), (0, 329809), (0, 51504), (0, 280)], [(0, 171), (0, 44087), (0, 315742), (0, 315742), (0, 44087), (0, 171)], [(0, 280), (0, 51504), (0, 329809), (0, 300849), (0, 37459), (0, 99)], [(0, 438), (0, 59741), (0, 342896), (0, 285286), (0, 31586), (0, 53)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail4x3N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 660 68821 354851 269221 26421 26 0 0 20 6 1742826048 1007533601 232976505 26935300 1557000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 963 78759 365534 252814 21919 11 0 0 40 3 896894265 515517022 118520100 13623800 783000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1368 89557 374817 236227 18027 4 0 0 20 6 1845936264 1054943207 241150875 27561700 1575000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1898 101209 382584 219614 14694 1 0 0 40 3 949644870 539632897 122654400 13938800 792000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 2581 113691 388741 203121 11866 0 0 0 20 6 1953869814 1104006551 249514245 28195300 1593000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 3446 126976 393196 186896 9486 0 0 0 40 3 1004848722 564585118 126883740 14257400 801000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4529 141009 395899 171059 7504 0 0 0 20 6 2066793966 1154761649 258068775 28836100 1611000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 5867 155732 396802 155732 5867 0 0 0 40 3 1062590409 590392801 131209200 14579600 810000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 7504 171059 395899 141009 4529 0 0 0 20 6 2184879816 1207246949 266816625 29484100 1629000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 9486 186896 393196 126976 3446 0 0 0 40 3 1122956442 617075278 135631860 14905400 819000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 11866 203121 388741 113691 2581 0 0 0 20 6 2308302324 1261501331 275759955 30139300 1647000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 14694 219614 382584 101209 1898 0 0 0 40 3 1186035276 644652097 140152800 15234800 828000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 4 18027 236227 374817 89557 1368 0 0 0 20 6 2437240362 1317564107 284900925 30801700 1665000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 11 21919 252814 365534 78759 963 0 0 0 40 3 1251917331 673143022 144773100 15567800 837000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 26 26421 269221 354851 68821 660 0 0 0 20 6 2571876750 1375475021 294241695 31471300 1683000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 53 31586 285286 342896 59741 438 0 0 0 40 3 1320695016 702568033 149493840 15904400 846000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 99 37459 300849 329809 51504 280 0 0 0 20 6 2712398310 1435274249 303784425 32148100 1701000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 171 44087 315742 315742 44087 171 0 0 0 40 3 1392462747 732947326 154316100 16244600 855000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 280 51504 329809 300849 37459 99 0 0 0 20 6 2858995896 1497002399 313531275 32832100 1719000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 438 59741 342896 285286 31586 53 0 0 0 40 3 1467316971 764301313 159240960 16588400 864000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail4x4N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 72909096 (Nat.mul (Nat.add 44620877 (Nat.mul (Nat.add 10921605 (Nat.mul (Nat.add 1336400 (Nat.mul (Nat.add 81750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 38740872 (Nat.mul (Nat.add 23422809 (Nat.mul (Nat.add 5663725 (Nat.mul (Nat.add 684650 (Nat.mul (Nat.add 41375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 82280958 (Nat.mul (Nat.add 49152519 (Nat.mul (Nat.add 11743225 (Nat.mul (Nat.add 1402600 (Nat.mul (Nat.add 83750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 43657527 (Nat.mul (Nat.add 25771789 (Nat.mul (Nat.add 6084525 (Nat.mul (Nat.add 718150 (Nat.mul (Nat.add 42375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 92592546 (Nat.mul (Nat.add 54020817 (Nat.mul (Nat.add 12605045 (Nat.mul (Nat.add 1470400 (Nat.mul (Nat.add 85750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 49061079 (Nat.mul (Nat.add 28293141 (Nat.mul (Nat.add 6525665 (Nat.mul (Nat.add 752450 (Nat.mul (Nat.add 43375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 103912812 (Nat.mul (Nat.add 59242043 (Nat.mul (Nat.add 13508025 (Nat.mul (Nat.add 1539800 (Nat.mul (Nat.add 87750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 54986823 (Nat.mul (Nat.add 30995097 (Nat.mul (Nat.add 6987625 (Nat.mul (Nat.add 787550 (Nat.mul (Nat.add 44375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 116314002 (Nat.mul (Nat.add 64832853 (Nat.mul (Nat.add 14453125 (Nat.mul (Nat.add 1610800 (Nat.mul (Nat.add 89750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 61471719 (Nat.mul (Nat.add 33886081 (Nat.mul (Nat.add 7470885 (Nat.mul (Nat.add 823450 (Nat.mul (Nat.add 45375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 692 | 3 => 15869 | 4 => 106431 | 5 => 420278 | 6 => 1232310 | 7 => 2984427 | 8 => 6325529 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 1053 | 3 => 19906 | 4 => 124359 | 5 => 473212 | 6 => 1356265 | 7 => 3234318 | 8 => 6779171 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 1 | 2 => 1550 | 3 => 24724 | 4 => 144623 | 5 => 531347 | 6 => 1489996 | 7 => 3500670 | 8 => 7258469 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 5 | 2 => 2218 | 3 => 30431 | 4 => 167444 | 5 => 595057 | 6 => 1634070 | 7 => 3784283 | 8 => 7764496 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 15 | 2 => 3097 | 3 => 37144 | 4 => 193056 | 5 => 664733 | 6 => 1789075 | 7 => 4085982 | 8 => 8298354 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 37 | 2 => 4234 | 3 => 44991 | 4 => 221708 | 5 => 740785 | 6 => 1955622 | 7 => 4406619 | 8 => 8861176 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 78 | 2 => 5681 | 3 => 54109 | 4 => 253662 | 5 => 823640 | 6 => 2134343 | 7 => 4747071 | 8 => 9454124 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 149 | 2 => 7498 | 3 => 64647 | 4 => 289196 | 5 => 913745 | 6 => 2325894 | 7 => 5108243 | 8 => 10078392 | _ => 0
    | 8 => match n with | 0 => 0 | 1 => 263 | 2 => 9751 | 3 => 76764 | 4 => 328602 | 5 => 1011565 | 6 => 2530953 | 7 => 5491066 | 8 => 10735204 | _ => 0
    | 9 => match n with | 0 => 0 | 1 => 437 | 2 => 12514 | 3 => 90631 | 4 => 372188 | 5 => 1117585 | 6 => 2750222 | 7 => 5896499 | 8 => 11425816 | _ => 0
    | _ => 0

private theorem tabTail4x4N_eq (n i : ℕ) : (tabTail4x4N n i, 0) = toneAt 5 n [[(0, 0), (0, 0), (692, 0), (11717, 0), (21597, 0), (5887, 0), (107, 0)], [(0, 0), (0, 0), (1053, 0), (13588, 0), (20718, 0), (4588, 0), (53, 0)], [(0, 0), (1, 0), (1544, 0), (15439, 0), (19509, 0), (3484, 0), (23, 0)], [(0, 0), (5, 0), (2188, 0), (17198, 0), (18028, 0), (2573, 0), (8, 0)], [(0, 0), (15, 0), (3007, 0), (18787, 0), (16347, 0), (1842, 0), (2, 0)], [(0, 0), (37, 0), (4012, 0), (20142, 0), (14532, 0), (1277, 0)], [(0, 0), (78, 0), (5213, 0), (21193, 0), (12663, 0), (853, 0)], [(0, 0), (149, 0), (6604, 0), (21894, 0), (10804, 0), (549, 0)], [(0, 0), (263, 0), (8173, 0), (22203, 0), (9023, 0), (338, 0)], [(0, 0), (437, 0), (9892, 0), (22102, 0), (7372, 0), (197, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail4x4N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 0 692 11717 21597 5887 107 0 0 20 6 72909096 44620877 10921605 1336400 81750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 0 1053 13588 20718 4588 53 0 0 40 3 38740872 23422809 5663725 684650 41375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 1 1544 15439 19509 3484 23 0 0 20 6 82280958 49152519 11743225 1402600 83750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 5 2188 17198 18028 2573 8 0 0 40 3 43657527 25771789 6084525 718150 42375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 15 3007 18787 16347 1842 2 0 0 20 6 92592546 54020817 12605045 1470400 85750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 37 4012 20142 14532 1277 0 0 0 40 3 49061079 28293141 6525665 752450 43375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 78 5213 21193 12663 853 0 0 0 20 6 103912812 59242043 13508025 1539800 87750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 149 6604 21894 10804 549 0 0 0 40 3 54986823 30995097 6987625 787550 44375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 263 8173 22203 9023 338 0 0 0 20 6 116314002 64832853 14453125 1610800 89750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 437 9892 22102 7372 197 0 0 0 40 3 61471719 33886081 7470885 823450 45375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail4x5N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 120120 (Nat.mul (Nat.add 101524 (Nat.mul (Nat.add 34200 (Nat.mul (Nat.add 5740 (Nat.mul (Nat.add 480 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 1 => Nat.div (Nat.add 295470 (Nat.mul (Nat.add 239463 (Nat.mul (Nat.add 77375 (Nat.mul (Nat.add 12460 (Nat.mul (Nat.add 1000 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 2 => Nat.div (Nat.add 180180 (Nat.mul (Nat.add 140274 (Nat.mul (Nat.add 43550 (Nat.mul (Nat.add 6740 (Nat.mul (Nat.add 520 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 3 => Nat.div (Nat.add 436170 (Nat.mul (Nat.add 326693 (Nat.mul (Nat.add 97605 (Nat.mul (Nat.add 14540 (Nat.mul (Nat.add 1080 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 24 | 6 => 224 | 7 => 1008 | 8 => 3168 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 47 | 6 => 342 | 7 => 1378 | 8 => 4063 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 4 | 5 => 84 | 6 => 504 | 7 => 1848 | 8 => 5148 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 11 | 5 => 141 | 6 => 722 | 7 => 2438 | 8 => 6453 | _ => 0
    | _ => 0

private theorem tabTail4x5N_eq (n i : ℕ) : (0, tabTail4x5N n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (0, 80), (0, 24)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 41), (0, 75), (0, 11)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (0, 60), (0, 60), (0, 4)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 11), (0, 75), (0, 41), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail4x5N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 0 0 24 80 24 0 8 15 120120 101524 34200 5740 480 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 1 41 75 11 0 4 30 295470 239463 77375 12460 1000 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 4 60 60 4 0 8 15 180180 140274 43550 6740 520 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 11 75 41 1 0 4 30 436170 326693 97605 14540 1080 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalTail4 (n m : ℕ) : Note :=
  let p0 := tabTail4x0N (Nat.div m 4) (Nat.mod m 4)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (p0, 0)
  | true =>
    let d1 := Nat.sub m (Nat.mul 3 n)
    let n1 := tabTail4x1N (Nat.div d1 10) (Nat.mod d1 10)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (p0, n1)
    | true =>
      let d2 := Nat.sub m (Nat.mul 4 n)
      let p2 := tabTail4x2N (Nat.div d2 20) (Nat.mod d2 20)
      match Nat.ble (Nat.mul 8 n) m with
      | false => (Nat.add p0 p2, n1)
      | true =>
        let d3 := Nat.sub m (Nat.mul 8 n)
        let n3 := tabTail4x3N (Nat.div d3 20) (Nat.mod d3 20)
        match Nat.ble (Nat.mul 9 n) m with
        | false => (Nat.add p0 p2, Nat.add n1 n3)
        | true =>
          let d4 := Nat.sub m (Nat.mul 9 n)
          let p4 := tabTail4x4N (Nat.div d4 10) (Nat.mod d4 10)
          match Nat.ble (Nat.mul 12 n) m with
          | false => (Nat.add (Nat.add p0 p2) p4, Nat.add n1 n3)
          | true =>
            let d5 := Nat.sub m (Nat.mul 12 n)
            let n5 := tabTail4x5N (Nat.div d5 4) (Nat.mod d5 4)
            (Nat.add (Nat.add p0 p2) p4, Nat.add (Nat.add n1 n3) n5)

theorem evalTail4_eq (n m : ℕ) : evalTail4 n m = applyChannels n m tailLane4 := by
  have h0 := tabTail4x0N_eq (m / 4) (m % 4)
  have h1 := tabTail4x1N_eq ((m - 3 * n) / 10) ((m - 3 * n) % 10)
  have h2 := tabTail4x2N_eq ((m - 4 * n) / 20) ((m - 4 * n) % 20)
  have h3 := tabTail4x3N_eq ((m - 8 * n) / 20) ((m - 8 * n) % 20)
  have h4 := tabTail4x4N_eq ((m - 9 * n) / 10) ((m - 9 * n) % 10)
  have h5 := tabTail4x5N_eq ((m - 12 * n) / 4) ((m - 12 * n) % 4)
  dsimp only [evalTail4, applyChannels, tailLane4, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      cases hb3 : Nat.ble (8 * n) m
      · have hlt : ¬ 8 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb3; contradiction
        simp [hle1, hle2, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
      · have hle3 : 8 * n ≤ m := Nat.ble_eq.mp hb3
        cases hb4 : Nat.ble (9 * n) m
        · have hlt : ¬ 9 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb4; contradiction
          simp [hle1, hle2, hle3, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
        · have hle4 : 9 * n ≤ m := Nat.ble_eq.mp hb4
          cases hb5 : Nat.ble (12 * n) m
          · have hlt : ¬ 12 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb5; contradiction
            simp [hle1, hle2, hle3, hle4, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
          · have hle5 : 12 * n ≤ m := Nat.ble_eq.mp hb5
            simp [hle1, hle2, hle3, hle4, hle5, blend, amplify, quiet, Nat.add_assoc]

private def tabTail5x0N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 2782530 (Nat.mul (Nat.add 1434503 (Nat.mul (Nat.add 295425 (Nat.mul (Nat.add 30380 (Nat.mul (Nat.add 1560 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 1 => Nat.div (Nat.add 1580040 (Nat.mul (Nat.add 794004 (Nat.mul (Nat.add 159400 (Nat.mul (Nat.add 15980 (Nat.mul (Nat.add 800 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 2 => Nat.div (Nat.add 3577530 (Nat.mul (Nat.add 1753503 (Nat.mul (Nat.add 343375 (Nat.mul (Nat.add 33580 (Nat.mul (Nat.add 1640 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 3 => Nat.div (Nat.add 2018940 (Nat.mul (Nat.add 965794 (Nat.mul (Nat.add 184590 (Nat.mul (Nat.add 17620 (Nat.mul (Nat.add 840 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 11 | 2 => 141 | 3 => 722 | 4 => 2438 | 5 => 6453 | 6 => 14539 | 7 => 29204 | 8 => 53820 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 24 | 2 => 224 | 3 => 1008 | 4 => 3168 | 5 => 8008 | 6 => 17472 | 7 => 34272 | 8 => 62016 | _ => 0
    | 2 => match n with | 0 => 1 | 1 => 47 | 2 => 342 | 3 => 1378 | 4 => 4063 | 5 => 9849 | 6 => 20860 | 7 => 40020 | 8 => 71181 | _ => 0
    | 3 => match n with | 0 => 4 | 1 => 84 | 2 => 504 | 3 => 1848 | 4 => 5148 | 5 => 12012 | 6 => 24752 | 7 => 46512 | 8 => 81396 | _ => 0
    | _ => 0

private theorem tabTail5x0N_eq (n i : ℕ) : (tabTail5x0N n i, 0) = toneAt 5 n [[(0, 0), (11, 0), (75, 0), (41, 0), (1, 0)], [(0, 0), (24, 0), (80, 0), (24, 0)], [(1, 0), (41, 0), (75, 0), (11, 0)], [(4, 0), (60, 0), (60, 0), (4, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail5x0N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 0 0 4 30 2782530 1434503 295425 30380 1560 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 0 0 8 15 1580040 794004 159400 15980 800 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 0 0 4 30 3577530 1753503 343375 33580 1640 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 0 0 8 15 2018940 965794 184590 17620 840 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail5x1N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 54986823 (Nat.mul (Nat.add 30995097 (Nat.mul (Nat.add 6987625 (Nat.mul (Nat.add 787550 (Nat.mul (Nat.add 44375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 116314002 (Nat.mul (Nat.add 64832853 (Nat.mul (Nat.add 14453125 (Nat.mul (Nat.add 1610800 (Nat.mul (Nat.add 89750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 61471719 (Nat.mul (Nat.add 33886081 (Nat.mul (Nat.add 7470885 (Nat.mul (Nat.add 823450 (Nat.mul (Nat.add 45375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 129871728 (Nat.mul (Nat.add 70810287 (Nat.mul (Nat.add 15441305 (Nat.mul (Nat.add 1683400 (Nat.mul (Nat.add 91750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 68554431 (Nat.mul (Nat.add 36974709 (Nat.mul (Nat.add 7975925 (Nat.mul (Nat.add 860150 (Nat.mul (Nat.add 46375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 144665052 (Nat.mul (Nat.add 77191769 (Nat.mul (Nat.add 16473525 (Nat.mul (Nat.add 1757600 (Nat.mul (Nat.add 93750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 76275366 (Nat.mul (Nat.add 40269789 (Nat.mul (Nat.add 8503225 (Nat.mul (Nat.add 897650 (Nat.mul (Nat.add 47375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 160776558 (Nat.mul (Nat.add 83995107 (Nat.mul (Nat.add 17550745 (Nat.mul (Nat.add 1833400 (Nat.mul (Nat.add 95750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 84676710 (Nat.mul (Nat.add 43780321 (Nat.mul (Nat.add 9053265 (Nat.mul (Nat.add 935950 (Nat.mul (Nat.add 48375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 178292430 (Nat.mul (Nat.add 91238493 (Nat.mul (Nat.add 18673925 (Nat.mul (Nat.add 1910800 (Nat.mul (Nat.add 97750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 149 | 2 => 7498 | 3 => 64647 | 4 => 289196 | 5 => 913745 | 6 => 2325894 | 7 => 5108243 | 8 => 10078392 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 263 | 2 => 9751 | 3 => 76764 | 4 => 328602 | 5 => 1011565 | 6 => 2530953 | 7 => 5491066 | 8 => 10735204 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 437 | 2 => 12514 | 3 => 90631 | 4 => 372188 | 5 => 1117585 | 6 => 2750222 | 7 => 5896499 | 8 => 11425816 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 692 | 2 => 15869 | 3 => 106431 | 4 => 420278 | 5 => 1232310 | 6 => 2984427 | 7 => 6325529 | 8 => 12151516 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 1053 | 2 => 19906 | 3 => 124359 | 4 => 473212 | 5 => 1356265 | 6 => 3234318 | 7 => 6779171 | 8 => 12913624 | _ => 0
    | 5 => match n with | 0 => 1 | 1 => 1550 | 2 => 24724 | 3 => 144623 | 4 => 531347 | 5 => 1489996 | 6 => 3500670 | 7 => 7258469 | 8 => 13713493 | _ => 0
    | 6 => match n with | 0 => 5 | 1 => 2218 | 2 => 30431 | 3 => 167444 | 4 => 595057 | 5 => 1634070 | 6 => 3784283 | 7 => 7764496 | 8 => 14552509 | _ => 0
    | 7 => match n with | 0 => 15 | 1 => 3097 | 2 => 37144 | 3 => 193056 | 4 => 664733 | 5 => 1789075 | 6 => 4085982 | 7 => 8298354 | 8 => 15432091 | _ => 0
    | 8 => match n with | 0 => 37 | 1 => 4234 | 2 => 44991 | 3 => 221708 | 4 => 740785 | 5 => 1955622 | 6 => 4406619 | 7 => 8861176 | 8 => 16353693 | _ => 0
    | 9 => match n with | 0 => 78 | 1 => 5681 | 2 => 54109 | 3 => 253662 | 4 => 823640 | 5 => 2134343 | 6 => 4747071 | 7 => 9454124 | 8 => 17318802 | _ => 0
    | _ => 0

private theorem tabTail5x1N_eq (n i : ℕ) : (0, tabTail5x1N n i) = toneAt 5 n [[(0, 0), (0, 149), (0, 6604), (0, 21894), (0, 10804), (0, 549)], [(0, 0), (0, 263), (0, 8173), (0, 22203), (0, 9023), (0, 338)], [(0, 0), (0, 437), (0, 9892), (0, 22102), (0, 7372), (0, 197)], [(0, 0), (0, 692), (0, 11717), (0, 21597), (0, 5887), (0, 107)], [(0, 0), (0, 1053), (0, 13588), (0, 20718), (0, 4588), (0, 53)], [(0, 1), (0, 1544), (0, 15439), (0, 19509), (0, 3484), (0, 23)], [(0, 5), (0, 2188), (0, 17198), (0, 18028), (0, 2573), (0, 8)], [(0, 15), (0, 3007), (0, 18787), (0, 16347), (0, 1842), (0, 2)], [(0, 37), (0, 4012), (0, 20142), (0, 14532), (0, 1277)], [(0, 78), (0, 5213), (0, 21193), (0, 12663), (0, 853)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail5x1N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 149 6604 21894 10804 549 0 0 0 40 3 54986823 30995097 6987625 787550 44375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 263 8173 22203 9023 338 0 0 0 20 6 116314002 64832853 14453125 1610800 89750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 437 9892 22102 7372 197 0 0 0 40 3 61471719 33886081 7470885 823450 45375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 692 11717 21597 5887 107 0 0 0 20 6 129871728 70810287 15441305 1683400 91750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1053 13588 20718 4588 53 0 0 0 40 3 68554431 36974709 7975925 860150 46375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 1544 15439 19509 3484 23 0 0 0 20 6 144665052 77191769 16473525 1757600 93750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 5 2188 17198 18028 2573 8 0 0 0 40 3 76275366 40269789 8503225 897650 47375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 15 3007 18787 16347 1842 2 0 0 0 20 6 160776558 83995107 17550745 1833400 95750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 37 4012 20142 14532 1277 0 0 0 0 40 3 84676710 43780321 9053265 935950 48375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 78 5213 21193 12663 853 0 0 0 0 20 6 178292430 91238493 18673925 1910800 97750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail5x2N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 986167053 (Nat.mul (Nat.add 556173017 (Nat.mul (Nat.add 125463300 (Nat.mul (Nat.add 14150800 (Nat.mul (Nat.add 798000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 2028582288 (Nat.mul (Nat.add 1137651757 (Nat.mul (Nat.add 255195825 (Nat.mul (Nat.add 28621700 (Nat.mul (Nat.add 1605000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 1043053218 (Nat.mul (Nat.add 581693402 (Nat.mul (Nat.add 129756600 (Nat.mul (Nat.add 14471800 (Nat.mul (Nat.add 807000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 2144928204 (Nat.mul (Nat.add 1189556011 (Nat.mul (Nat.add 263878995 (Nat.mul (Nat.add 29267300 (Nat.mul (Nat.add 1623000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 1102534677 (Nat.mul (Nat.add 608082113 (Nat.mul (Nat.add 134146740 (Nat.mul (Nat.add 14796400 (Nat.mul (Nat.add 816000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 2266552026 (Nat.mul (Nat.add 1243216339 (Nat.mul (Nat.add 272756925 (Nat.mul (Nat.add 29920100 (Nat.mul (Nat.add 1641000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 1164699234 (Nat.mul (Nat.add 635358626 (Nat.mul (Nat.add 138634800 (Nat.mul (Nat.add 15124600 (Nat.mul (Nat.add 825000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 2393631312 (Nat.mul (Nat.add 1298671909 (Nat.mul (Nat.add 281831775 (Nat.mul (Nat.add 30580100 (Nat.mul (Nat.add 1659000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 1229636652 (Nat.mul (Nat.add 663542633 (Nat.mul (Nat.add 143221860 (Nat.mul (Nat.add 15456400 (Nat.mul (Nat.add 834000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 2526347568 (Nat.mul (Nat.add 1355962321 (Nat.mul (Nat.add 291105705 (Nat.mul (Nat.add 31247300 (Nat.mul (Nat.add 1677000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 10 => Nat.div (Nat.add 1297438674 (Nat.mul (Nat.add 692654042 (Nat.mul (Nat.add 147909000 (Nat.mul (Nat.add 15791800 (Nat.mul (Nat.add 843000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 11 => Nat.div (Nat.add 2664886272 (Nat.mul (Nat.add 1415127607 (Nat.mul (Nat.add 300580875 (Nat.mul (Nat.add 31921700 (Nat.mul (Nat.add 1695000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 12 => Nat.div (Nat.add 1368199044 (Nat.mul (Nat.add 722712977 (Nat.mul (Nat.add 152697300 (Nat.mul (Nat.add 16130800 (Nat.mul (Nat.add 852000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 13 => Nat.div (Nat.add 2809436934 (Nat.mul (Nat.add 1476208231 (Nat.mul (Nat.add 310259445 (Nat.mul (Nat.add 32603300 (Nat.mul (Nat.add 1713000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 14 => Nat.div (Nat.add 1442013531 (Nat.mul (Nat.add 753739778 (Nat.mul (Nat.add 157587840 (Nat.mul (Nat.add 16473400 (Nat.mul (Nat.add 861000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 15 => Nat.div (Nat.add 2960193126 (Nat.mul (Nat.add 1539245089 (Nat.mul (Nat.add 320143575 (Nat.mul (Nat.add 33292100 (Nat.mul (Nat.add 1731000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 16 => Nat.div (Nat.add 1518979947 (Nat.mul (Nat.add 785755001 (Nat.mul (Nat.add 162581700 (Nat.mul (Nat.add 16819600 (Nat.mul (Nat.add 870000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 17 => Nat.div (Nat.add 3117352536 (Nat.mul (Nat.add 1604279509 (Nat.mul (Nat.add 330235425 (Nat.mul (Nat.add 33988100 (Nat.mul (Nat.add 1749000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 18 => Nat.div (Nat.add 1599198171 (Nat.mul (Nat.add 818779418 (Nat.mul (Nat.add 167679960 (Nat.mul (Nat.add 17169400 (Nat.mul (Nat.add 879000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 19 => Nat.div (Nat.add 3281117004 (Nat.mul (Nat.add 1671353251 (Nat.mul (Nat.add 340537155 (Nat.mul (Nat.add 34691300 (Nat.mul (Nat.add 1767000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 2839 | 2 => 135078 | 3 => 1158317 | 4 => 5178156 | 5 => 16364195 | 6 => 41670034 | 7 => 91553273 | 8 => 180695512 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 3772 | 2 => 154219 | 3 => 1263041 | 4 => 5521938 | 5 => 17222610 | 6 => 43476757 | 7 => 94936079 | 8 => 186512276 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 4934 | 2 => 175468 | 3 => 1375202 | 4 => 5883736 | 5 => 18116670 | 6 => 45345604 | 7 => 98418138 | 8 => 192477872 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 6366 | 2 => 198997 | 3 => 1495193 | 4 => 6264254 | 5 => 19047480 | 6 => 47278171 | 7 => 102001627 | 8 => 198595148 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 8111 | 2 => 224982 | 3 => 1623413 | 4 => 6664204 | 5 => 20016155 | 6 => 49276066 | 7 => 105688737 | 8 => 204866968 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 10219 | 2 => 253613 | 3 => 1760282 | 4 => 7084326 | 5 => 21023845 | 6 => 51340939 | 7 => 109481708 | 8 => 211296252 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 12742 | 2 => 285084 | 3 => 1906226 | 4 => 7525368 | 5 => 22071710 | 6 => 53474452 | 7 => 113382794 | 8 => 217885936 | _ => 0
    | 7 => match n with | 0 => 1 | 1 => 15740 | 2 => 319604 | 3 => 2061693 | 4 => 7988107 | 5 => 23160946 | 6 => 55678310 | 7 => 117394299 | 8 => 224639013 | _ => 0
    | 8 => match n with | 0 => 5 | 1 => 19276 | 2 => 357387 | 3 => 2227138 | 4 => 8473329 | 5 => 24292760 | 6 => 57954231 | 7 => 121518542 | 8 => 231558493 | _ => 0
    | 9 => match n with | 0 => 14 | 1 => 23420 | 2 => 398661 | 3 => 2403037 | 4 => 8981848 | 5 => 25468394 | 6 => 60303975 | 7 => 125757891 | 8 => 238647442 | _ => 0
    | 10 => match n with | 0 => 32 | 1 => 28246 | 2 => 443660 | 3 => 2589874 | 4 => 9514488 | 5 => 26689102 | 6 => 62729316 | 7 => 130114730 | 8 => 245908944 | _ => 0
    | 11 => match n with | 0 => 64 | 1 => 33836 | 2 => 492633 | 3 => 2788155 | 4 => 10072102 | 5 => 27956174 | 6 => 65232071 | 7 => 134591493 | 8 => 253346140 | _ => 0
    | 12 => match n with | 0 => 117 | 1 => 40276 | 2 => 545835 | 3 => 2998394 | 4 => 10655553 | 5 => 29270912 | 6 => 67814071 | 7 => 139190630 | 8 => 260962189 | _ => 0
    | 13 => match n with | 0 => 200 | 1 => 47661 | 2 => 603537 | 3 => 3221128 | 4 => 11265734 | 5 => 30634655 | 6 => 70477191 | 7 => 143914642 | 8 => 268760308 | _ => 0
    | 14 => match n with | 0 => 323 | 1 => 56089 | 2 => 666015 | 3 => 3456901 | 4 => 11903547 | 5 => 32048753 | 6 => 73223319 | 7 => 148766045 | 8 => 276743731 | _ => 0
    | 15 => match n with | 0 => 500 | 1 => 65669 | 2 => 733563 | 3 => 3706282 | 4 => 12569926 | 5 => 33514595 | 6 => 76054389 | 7 => 153747408 | 8 => 284915752 | _ => 0
    | 16 => match n with | 0 => 746 | 1 => 76513 | 2 => 806480 | 3 => 3969847 | 4 => 13265814 | 5 => 35033581 | 6 => 78972348 | 7 => 158861315 | 8 => 293279682 | _ => 0
    | 17 => match n with | 0 => 1080 | 1 => 88744 | 2 => 885083 | 3 => 4248197 | 4 => 13992186 | 5 => 36607150 | 6 => 81979189 | 7 => 164110403 | 8 => 301838892 | _ => 0
    | 18 => match n with | 0 => 1523 | 1 => 102489 | 2 => 969695 | 3 => 4541941 | 4 => 14750027 | 5 => 38236753 | 6 => 85076919 | 7 => 169497325 | 8 => 310596771 | _ => 0
    | 19 => match n with | 0 => 2100 | 1 => 117886 | 2 => 1060657 | 3 => 4851713 | 4 => 15540354 | 5 => 39923880 | 6 => 88267591 | 7 => 175024787 | 8 => 319556768 | _ => 0
    | _ => 0

private theorem tabTail5x2N_eq (n i : ℕ) : (tabTail5x2N n i, 0) = toneAt 5 n [[(0, 0), (2839, 0), (118044, 0), (390434, 0), (197644, 0), (11039, 0)], [(0, 0), (3772, 0), (131587, 0), (394307, 0), (181537, 0), (8797, 0)], [(0, 0), (4934, 0), (145864, 0), (396404, 0), (165864, 0), (6934, 0)], [(0, 0), (6366, 0), (160801, 0), (396701, 0), (150731, 0), (5401, 0)], [(0, 0), (8111, 0), (176316, 0), (395186, 0), (136236, 0), (4151, 0)], [(0, 0), (10219, 0), (192299, 0), (391889, 0), (122449, 0), (3144, 0)], [(0, 0), (12742, 0), (208632, 0), (386852, 0), (109432, 0), (2342, 0)], [(1, 0), (15734, 0), (225179, 0), (380149, 0), (97224, 0), (1713, 0)], [(5, 0), (19246, 0), (241806, 0), (371856, 0), (85861, 0), (1226, 0)], [(14, 0), (23336, 0), (258351, 0), (362091, 0), (75351, 0), (857, 0)], [(32, 0), (28054, 0), (274664, 0), (350964, 0), (65704, 0), (582, 0)], [(64, 0), (33452, 0), (290577, 0), (338617, 0), (56907, 0), (383, 0)], [(117, 0), (39574, 0), (305934, 0), (325184, 0), (48949, 0), (242, 0)], [(200, 0), (46461, 0), (320571, 0), (310821, 0), (41801, 0), (146, 0)], [(323, 0), (54151, 0), (334326, 0), (295686, 0), (35431, 0), (83, 0)], [(500, 0), (62669, 0), (347049, 0), (279939, 0), (29799, 0), (44, 0)], [(746, 0), (72037, 0), (358592, 0), (263742, 0), (24862, 0), (21, 0)], [(1080, 0), (82264, 0), (368819, 0), (247259, 0), (20569, 0), (9, 0)], [(1523, 0), (93351, 0), (377606, 0), (230646, 0), (16871, 0), (3, 0)], [(2100, 0), (105286, 0), (384841, 0), (214061, 0), (13711, 0), (1, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail5x2N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 2839 118044 390434 197644 11039 0 0 0 40 3 986167053 556173017 125463300 14150800 798000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 3772 131587 394307 181537 8797 0 0 0 20 6 2028582288 1137651757 255195825 28621700 1605000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 4934 145864 396404 165864 6934 0 0 0 40 3 1043053218 581693402 129756600 14471800 807000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 6366 160801 396701 150731 5401 0 0 0 20 6 2144928204 1189556011 263878995 29267300 1623000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 8111 176316 395186 136236 4151 0 0 0 40 3 1102534677 608082113 134146740 14796400 816000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 10219 192299 391889 122449 3144 0 0 0 20 6 2266552026 1243216339 272756925 29920100 1641000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 12742 208632 386852 109432 2342 0 0 0 40 3 1164699234 635358626 138634800 15124600 825000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 15734 225179 380149 97224 1713 0 0 0 20 6 2393631312 1298671909 281831775 30580100 1659000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 5 19246 241806 371856 85861 1226 0 0 0 40 3 1229636652 663542633 143221860 15456400 834000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 14 23336 258351 362091 75351 857 0 0 0 20 6 2526347568 1355962321 291105705 31247300 1677000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 32 28054 274664 350964 65704 582 0 0 0 40 3 1297438674 692654042 147909000 15791800 843000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 64 33452 290577 338617 56907 383 0 0 0 20 6 2664886272 1415127607 300580875 31921700 1695000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 117 39574 305934 325184 48949 242 0 0 0 40 3 1368199044 722712977 152697300 16130800 852000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 200 46461 320571 310821 41801 146 0 0 0 20 6 2809436934 1476208231 310259445 32603300 1713000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 323 54151 334326 295686 35431 83 0 0 0 40 3 1442013531 753739778 157587840 16473400 861000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 500 62669 347049 279939 29799 44 0 0 0 20 6 2960193126 1539245089 320143575 33292100 1731000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 746 72037 358592 263742 24862 21 0 0 0 40 3 1518979947 785755001 162581700 16819600 870000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1080 82264 368819 247259 20569 9 0 0 0 20 6 3117352536 1604279509 330235425 33988100 1749000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1523 93351 377606 230646 16871 3 0 0 0 40 3 1599198171 818779418 167679960 17169400 879000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2100 105286 384841 214061 13711 1 0 0 0 20 6 3281117004 1671353251 340537155 34691300 1767000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail5x3N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 1676689554 (Nat.mul (Nat.add 976828507 (Nat.mul (Nat.add 227630925 (Nat.mul (Nat.add 26521700 (Nat.mul (Nat.add 1545000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 863051682 (Nat.mul (Nat.add 499895642 (Nat.mul (Nat.add 115816200 (Nat.mul (Nat.add 13415800 (Nat.mul (Nat.add 777000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 1776675390 (Nat.mul (Nat.add 1023156541 (Nat.mul (Nat.add 235680495 (Nat.mul (Nat.add 27143300 (Nat.mul (Nat.add 1563000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 914212902 (Nat.mul (Nat.add 523464473 (Nat.mul (Nat.add 119887740 (Nat.mul (Nat.add 13728400 (Nat.mul (Nat.add 786000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 1881375150 (Nat.mul (Nat.add 1071113209 (Nat.mul (Nat.add 243917625 (Nat.mul (Nat.add 27772100 (Nat.mul (Nat.add 1581000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 967772034 (Nat.mul (Nat.add 547857026 (Nat.mul (Nat.add 124053600 (Nat.mul (Nat.add 14044600 (Nat.mul (Nat.add 795000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 1990953576 (Nat.mul (Nat.add 1120736239 (Nat.mul (Nat.add 252344475 (Nat.mul (Nat.add 28408100 (Nat.mul (Nat.add 1599000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 1023812397 (Nat.mul (Nat.add 573092273 (Nat.mul (Nat.add 128314860 (Nat.mul (Nat.add 14364400 (Nat.mul (Nat.add 804000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 2105579214 (Nat.mul (Nat.add 1172063791 (Nat.mul (Nat.add 260963205 (Nat.mul (Nat.add 29051300 (Nat.mul (Nat.add 1617000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 1082419218 (Nat.mul (Nat.add 599189402 (Nat.mul (Nat.add 132672600 (Nat.mul (Nat.add 14687800 (Nat.mul (Nat.add 813000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 10 => Nat.div (Nat.add 2225424438 (Nat.mul (Nat.add 1225134457 (Nat.mul (Nat.add 269775975 (Nat.mul (Nat.add 29701700 (Nat.mul (Nat.add 1635000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 11 => Nat.div (Nat.add 1143679653 (Nat.mul (Nat.add 626167817 (Nat.mul (Nat.add 137127900 (Nat.mul (Nat.add 15014800 (Nat.mul (Nat.add 822000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 12 => Nat.div (Nat.add 2350665510 (Nat.mul (Nat.add 1279987261 (Nat.mul (Nat.add 278784945 (Nat.mul (Nat.add 30359300 (Nat.mul (Nat.add 1653000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 13 => Nat.div (Nat.add 1207682811 (Nat.mul (Nat.add 654047138 (Nat.mul (Nat.add 141681840 (Nat.mul (Nat.add 15345400 (Nat.mul (Nat.add 831000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 14 => Nat.div (Nat.add 2481482610 (Nat.mul (Nat.add 1336661659 (Nat.mul (Nat.add 287992275 (Nat.mul (Nat.add 31024100 (Nat.mul (Nat.add 1671000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 15 => Nat.div (Nat.add 1274519772 (Nat.mul (Nat.add 682847201 (Nat.mul (Nat.add 146335500 (Nat.mul (Nat.add 15679600 (Nat.mul (Nat.add 840000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 16 => Nat.div (Nat.add 2618059890 (Nat.mul (Nat.add 1395197539 (Nat.mul (Nat.add 297400125 (Nat.mul (Nat.add 31696100 (Nat.mul (Nat.add 1689000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 17 => Nat.div (Nat.add 1344283611 (Nat.mul (Nat.add 712588058 (Nat.mul (Nat.add 151089960 (Nat.mul (Nat.add 16017400 (Nat.mul (Nat.add 849000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 18 => Nat.div (Nat.add 2760585510 (Nat.mul (Nat.add 1455635221 (Nat.mul (Nat.add 307010655 (Nat.mul (Nat.add 32375300 (Nat.mul (Nat.add 1707000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 19 => Nat.div (Nat.add 1417069419 (Nat.mul (Nat.add 743289977 (Nat.mul (Nat.add 155946300 (Nat.mul (Nat.add 16358800 (Nat.mul (Nat.add 858000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 383 | 2 => 59205 | 3 => 688102 | 4 => 3538774 | 5 => 12122921 | 6 => 32532243 | 7 => 74158440 | 8 => 150413212 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 582 | 2 => 69196 | 3 => 757410 | 4 => 3792824 | 5 => 12799038 | 6 => 34015652 | 7 => 77018266 | 8 => 155438480 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 857 | 2 => 80493 | 3 => 832194 | 4 => 4061260 | 5 => 13504991 | 6 => 35552687 | 7 => 79965648 | 8 => 160597174 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 1226 | 2 => 93217 | 3 => 912768 | 4 => 4344679 | 5 => 14241750 | 6 => 37144781 | 7 => 83002572 | 8 => 165891923 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 1713 | 2 => 107502 | 3 => 999466 | 4 => 4643705 | 5 => 15010319 | 6 => 38793408 | 7 => 86131072 | 8 => 171325411 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 2342 | 2 => 123484 | 3 => 1092626 | 4 => 4958968 | 5 => 15811710 | 6 => 40500052 | 7 => 89353194 | 8 => 176900336 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 3144 | 2 => 141313 | 3 => 1192607 | 4 => 5291126 | 5 => 16646970 | 6 => 42266239 | 7 => 92671033 | 8 => 182619452 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 4151 | 2 => 161142 | 3 => 1299773 | 4 => 5640844 | 5 => 17517155 | 6 => 44093506 | 7 => 96086697 | 8 => 188485528 | _ => 0
    | 8 => match n with | 0 => 0 | 1 => 5401 | 2 => 183137 | 3 => 1414508 | 4 => 6008814 | 5 => 18423355 | 6 => 45983431 | 7 => 99602342 | 8 => 194501388 | _ => 0
    | 9 => match n with | 0 => 0 | 1 => 6934 | 2 => 207468 | 3 => 1537202 | 4 => 6395736 | 5 => 19366670 | 6 => 47937604 | 7 => 103220138 | 8 => 200669872 | _ => 0
    | 10 => match n with | 0 => 0 | 1 => 8797 | 2 => 234319 | 3 => 1668266 | 4 => 6802338 | 5 => 20348235 | 6 => 49957657 | 7 => 106942304 | 8 => 206993876 | _ => 0
    | 11 => match n with | 0 => 0 | 1 => 11039 | 2 => 263878 | 3 => 1808117 | 4 => 7229356 | 5 => 21369195 | 6 => 52045234 | 7 => 110771073 | 8 => 213476312 | _ => 0
    | 12 => match n with | 0 => 1 | 1 => 13717 | 2 => 296348 | 3 => 1957194 | 4 => 7677555 | 5 => 22430731 | 6 => 54202022 | 7 => 114708728 | 8 => 220120149 | _ => 0
    | 13 => match n with | 0 => 3 | 1 => 16889 | 2 => 331935 | 3 => 2115941 | 4 => 8147707 | 5 => 23534033 | 6 => 56429719 | 7 => 118757565 | 8 => 226928371 | _ => 0
    | 14 => match n with | 0 => 9 | 1 => 20623 | 2 => 370862 | 3 => 2284826 | 4 => 8640615 | 5 => 24680329 | 6 => 58730068 | 7 => 122919932 | 8 => 233904021 | _ => 0
    | 15 => match n with | 0 => 21 | 1 => 24988 | 2 => 413355 | 3 => 2464322 | 4 => 9157089 | 5 => 25870856 | 6 => 61104823 | 7 => 127198190 | 8 => 241050157 | _ => 0
    | 16 => match n with | 0 => 44 | 1 => 30063 | 2 => 459657 | 3 => 2654926 | 4 => 9697970 | 5 => 27106889 | 6 => 63555783 | 7 => 131594752 | 8 => 248369896 | _ => 0
    | 17 => match n with | 0 => 83 | 1 => 35929 | 2 => 510015 | 3 => 2857141 | 4 => 10264107 | 5 => 28389713 | 6 => 66084759 | 7 => 136112045 | 8 => 255866371 | _ => 0
    | 18 => match n with | 0 => 146 | 1 => 42677 | 2 => 564693 | 3 => 3071494 | 4 => 10856380 | 5 => 29720651 | 6 => 68693607 | 7 => 140752548 | 8 => 263542774 | _ => 0
    | 19 => match n with | 0 => 242 | 1 => 50401 | 2 => 623960 | 3 => 3298519 | 4 => 11475678 | 5 => 31101037 | 6 => 71384196 | 7 => 145518755 | 8 => 271402314 | _ => 0
    | _ => 0

private theorem tabTail5x3N_eq (n i : ℕ) : (0, tabTail5x3N n i) = toneAt 5 n [[(0, 0), (0, 383), (0, 56907), (0, 338617), (0, 290577), (0, 33452), (0, 64)], [(0, 0), (0, 582), (0, 65704), (0, 350964), (0, 274664), (0, 28054), (0, 32)], [(0, 0), (0, 857), (0, 75351), (0, 362091), (0, 258351), (0, 23336), (0, 14)], [(0, 0), (0, 1226), (0, 85861), (0, 371856), (0, 241806), (0, 19246), (0, 5)], [(0, 0), (0, 1713), (0, 97224), (0, 380149), (0, 225179), (0, 15734), (0, 1)], [(0, 0), (0, 2342), (0, 109432), (0, 386852), (0, 208632), (0, 12742)], [(0, 0), (0, 3144), (0, 122449), (0, 391889), (0, 192299), (0, 10219)], [(0, 0), (0, 4151), (0, 136236), (0, 395186), (0, 176316), (0, 8111)], [(0, 0), (0, 5401), (0, 150731), (0, 396701), (0, 160801), (0, 6366)], [(0, 0), (0, 6934), (0, 165864), (0, 396404), (0, 145864), (0, 4934)], [(0, 0), (0, 8797), (0, 181537), (0, 394307), (0, 131587), (0, 3772)], [(0, 0), (0, 11039), (0, 197644), (0, 390434), (0, 118044), (0, 2839)], [(0, 1), (0, 13711), (0, 214061), (0, 384841), (0, 105286), (0, 2100)], [(0, 3), (0, 16871), (0, 230646), (0, 377606), (0, 93351), (0, 1523)], [(0, 9), (0, 20569), (0, 247259), (0, 368819), (0, 82264), (0, 1080)], [(0, 21), (0, 24862), (0, 263742), (0, 358592), (0, 72037), (0, 746)], [(0, 44), (0, 29799), (0, 279939), (0, 347049), (0, 62669), (0, 500)], [(0, 83), (0, 35431), (0, 295686), (0, 334326), (0, 54151), (0, 323)], [(0, 146), (0, 41801), (0, 310821), (0, 320571), (0, 46461), (0, 200)], [(0, 242), (0, 48949), (0, 325184), (0, 305934), (0, 39574), (0, 117)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail5x3N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 383 56907 338617 290577 33452 64 0 0 20 6 1676689554 976828507 227630925 26521700 1545000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 582 65704 350964 274664 28054 32 0 0 40 3 863051682 499895642 115816200 13415800 777000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 857 75351 362091 258351 23336 14 0 0 20 6 1776675390 1023156541 235680495 27143300 1563000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1226 85861 371856 241806 19246 5 0 0 40 3 914212902 523464473 119887740 13728400 786000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1713 97224 380149 225179 15734 1 0 0 20 6 1881375150 1071113209 243917625 27772100 1581000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 2342 109432 386852 208632 12742 0 0 0 40 3 967772034 547857026 124053600 14044600 795000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 3144 122449 391889 192299 10219 0 0 0 20 6 1990953576 1120736239 252344475 28408100 1599000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4151 136236 395186 176316 8111 0 0 0 40 3 1023812397 573092273 128314860 14364400 804000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 5401 150731 396701 160801 6366 0 0 0 20 6 2105579214 1172063791 260963205 29051300 1617000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 6934 165864 396404 145864 4934 0 0 0 40 3 1082419218 599189402 132672600 14687800 813000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 8797 181537 394307 131587 3772 0 0 0 20 6 2225424438 1225134457 269775975 29701700 1635000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 11039 197644 390434 118044 2839 0 0 0 40 3 1143679653 626167817 137127900 15014800 822000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 13711 214061 384841 105286 2100 0 0 0 20 6 2350665510 1279987261 278784945 30359300 1653000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 3 16871 230646 377606 93351 1523 0 0 0 40 3 1207682811 654047138 141681840 15345400 831000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 9 20569 247259 368819 82264 1080 0 0 0 20 6 2481482610 1336661659 287992275 31024100 1671000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 21 24862 263742 358592 72037 746 0 0 0 40 3 1274519772 682847201 146335500 15679600 840000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 44 29799 279939 347049 62669 500 0 0 0 20 6 2618059890 1395197539 297400125 31696100 1689000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 83 35431 295686 334326 54151 323 0 0 0 40 3 1344283611 712588058 151089960 16017400 849000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 146 41801 310821 320571 46461 200 0 0 0 20 6 2760585510 1455635221 307010655 32375300 1707000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 242 48949 325184 305934 39574 117 0 0 0 40 3 1417069419 743289977 155946300 16358800 858000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail5x4N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 66456024 (Nat.mul (Nat.add 41433203 (Nat.mul (Nat.add 10331175 (Nat.mul (Nat.add 1287800 (Nat.mul (Nat.add 80250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 35351976 (Nat.mul (Nat.add 21769197 (Nat.mul (Nat.add 5361175 (Nat.mul (Nat.add 660050 (Nat.mul (Nat.add 40625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 75166344 (Nat.mul (Nat.add 45722793 (Nat.mul (Nat.add 11123275 (Nat.mul (Nat.add 1352800 (Nat.mul (Nat.add 82250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 39925608 (Nat.mul (Nat.add 23994181 (Nat.mul (Nat.add 5767035 (Nat.mul (Nat.add 692950 (Nat.mul (Nat.add 41625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 84766788 (Nat.mul (Nat.add 50337087 (Nat.mul (Nat.add 11954855 (Nat.mul (Nat.add 1419400 (Nat.mul (Nat.add 84250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 44960736 (Nat.mul (Nat.add 26385489 (Nat.mul (Nat.add 6192875 (Nat.mul (Nat.add 726650 (Nat.mul (Nat.add 42625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 95323890 (Nat.mul (Nat.add 55292069 (Nat.mul (Nat.add 12826875 (Nat.mul (Nat.add 1487600 (Nat.mul (Nat.add 86250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 50491431 (Nat.mul (Nat.add 28951209 (Nat.mul (Nat.add 6639175 (Nat.mul (Nat.add 761150 (Nat.mul (Nat.add 43625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 106907418 (Nat.mul (Nat.add 60604107 (Nat.mul (Nat.add 13740295 (Nat.mul (Nat.add 1557400 (Nat.mul (Nat.add 88250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 56553399 (Nat.mul (Nat.add 31699621 (Nat.mul (Nat.add 7106415 (Nat.mul (Nat.add 796450 (Nat.mul (Nat.add 44625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 338 | 3 => 11051 | 4 => 83439 | 5 => 349802 | 6 => 1063440 | 7 => 2638653 | 8 => 5690741 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 549 | 3 => 14098 | 4 => 98247 | 5 => 395596 | 6 => 1173745 | 7 => 2865294 | 8 => 6107843 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 0 | 2 => 853 | 3 => 17781 | 4 => 115084 | 5 => 446062 | 6 => 1293015 | 7 => 3107243 | 8 => 6549046 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 0 | 2 => 1277 | 3 => 22194 | 4 => 134151 | 5 => 501548 | 6 => 1421785 | 7 => 3365262 | 8 => 7015379 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 2 | 2 => 1854 | 3 => 27441 | 4 => 155663 | 5 => 562420 | 6 => 1560612 | 7 => 3640139 | 8 => 7507901 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 8 | 2 => 2621 | 3 => 33634 | 4 => 179847 | 5 => 629060 | 6 => 1710073 | 7 => 3932686 | 8 => 8027699 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 23 | 2 => 3622 | 3 => 40896 | 4 => 206945 | 5 => 701869 | 6 => 1870768 | 7 => 4243742 | 8 => 8575891 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 53 | 2 => 4906 | 3 => 49359 | 4 => 237212 | 5 => 781265 | 6 => 2043318 | 7 => 4574171 | 8 => 9153624 | _ => 0
    | 8 => match n with | 0 => 0 | 1 => 107 | 2 => 6529 | 3 => 59166 | 4 => 270918 | 5 => 867685 | 6 => 2228367 | 7 => 4924864 | 8 => 9762076 | _ => 0
    | 9 => match n with | 0 => 0 | 1 => 197 | 2 => 8554 | 3 => 70471 | 4 => 308348 | 5 => 961585 | 6 => 2426582 | 7 => 5296739 | 8 => 10402456 | _ => 0
    | _ => 0

private theorem tabTail5x4N_eq (n i : ℕ) : (tabTail5x4N n i, 0) = toneAt 5 n [[(0, 0), (0, 0), (338, 0), (9023, 0), (22203, 0), (8173, 0), (263, 0)], [(0, 0), (0, 0), (549, 0), (10804, 0), (21894, 0), (6604, 0), (149, 0)], [(0, 0), (0, 0), (853, 0), (12663, 0), (21193, 0), (5213, 0), (78, 0)], [(0, 0), (0, 0), (1277, 0), (14532, 0), (20142, 0), (4012, 0), (37, 0)], [(0, 0), (2, 0), (1842, 0), (16347, 0), (18787, 0), (3007, 0), (15, 0)], [(0, 0), (8, 0), (2573, 0), (18028, 0), (17198, 0), (2188, 0), (5, 0)], [(0, 0), (23, 0), (3484, 0), (19509, 0), (15439, 0), (1544, 0), (1, 0)], [(0, 0), (53, 0), (4588, 0), (20718, 0), (13588, 0), (1053, 0)], [(0, 0), (107, 0), (5887, 0), (21597, 0), (11717, 0), (692, 0)], [(0, 0), (197, 0), (7372, 0), (22102, 0), (9892, 0), (437, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail5x4N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 0 338 9023 22203 8173 263 0 0 20 6 66456024 41433203 10331175 1287800 80250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 0 549 10804 21894 6604 149 0 0 40 3 35351976 21769197 5361175 660050 40625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 0 853 12663 21193 5213 78 0 0 20 6 75166344 45722793 11123275 1352800 82250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 0 1277 14532 20142 4012 37 0 0 40 3 39925608 23994181 5767035 692950 41625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 2 1842 16347 18787 3007 15 0 0 20 6 84766788 50337087 11954855 1419400 84250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 8 2573 18028 17198 2188 5 0 0 40 3 44960736 26385489 6192875 726650 42625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 23 3484 19509 15439 1544 1 0 0 20 6 95323890 55292069 12826875 1487600 86250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 53 4588 20718 13588 1053 0 0 0 40 3 50491431 28951209 6639175 761150 43625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 107 5887 21597 11717 692 0 0 0 20 6 106907418 60604107 13740295 1557400 88250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 197 7372 22102 9892 437 0 0 0 40 3 56553399 31699621 7106415 796450 44625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail5x5N (n i : ℕ) : ℕ :=
  match Nat.ble 9 n with
  | true =>
    let q := Nat.sub n 9
    match i with
    | 0 => Nat.div (Nat.add 77220 (Nat.mul (Nat.add 71394 (Nat.mul (Nat.add 26290 (Nat.mul (Nat.add 4820 (Nat.mul (Nat.add 440 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 1 => Nat.div (Nat.add 193590 (Nat.mul (Nat.add 170943 (Nat.mul (Nat.add 60145 (Nat.mul (Nat.add 10540 (Nat.mul (Nat.add 920 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 2 => Nat.div (Nat.add 120120 (Nat.mul (Nat.add 101524 (Nat.mul (Nat.add 34200 (Nat.mul (Nat.add 5740 (Nat.mul (Nat.add 480 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 3 => Nat.div (Nat.add 295470 (Nat.mul (Nat.add 239463 (Nat.mul (Nat.add 77375 (Nat.mul (Nat.add 12460 (Nat.mul (Nat.add 1000 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 4 | 6 => 84 | 7 => 504 | 8 => 1848 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 11 | 6 => 141 | 7 => 722 | 8 => 2438 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 24 | 6 => 224 | 7 => 1008 | 8 => 3168 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 47 | 6 => 342 | 7 => 1378 | 8 => 4063 | _ => 0
    | _ => 0

private theorem tabTail5x5N_eq (n i : ℕ) : (0, tabTail5x5N n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (0, 60), (0, 60), (0, 4)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 11), (0, 75), (0, 41), (0, 1)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (0, 80), (0, 24)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 41), (0, 75), (0, 11)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail5x5N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 0 0 4 60 60 4 8 15 77220 71394 26290 4820 440 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 0 11 75 41 1 4 30 193590 170943 60145 10540 920 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 0 24 80 24 0 8 15 120120 101524 34200 5740 480 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 0 1 41 75 11 0 4 30 295470 239463 77375 12460 1000 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalTail5 (n m : ℕ) : Note :=
  let p0 := tabTail5x0N (Nat.div m 4) (Nat.mod m 4)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (p0, 0)
  | true =>
    let d1 := Nat.sub m (Nat.mul 3 n)
    let n1 := tabTail5x1N (Nat.div d1 10) (Nat.mod d1 10)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (p0, n1)
    | true =>
      let d2 := Nat.sub m (Nat.mul 4 n)
      let p2 := tabTail5x2N (Nat.div d2 20) (Nat.mod d2 20)
      match Nat.ble (Nat.mul 8 n) m with
      | false => (Nat.add p0 p2, n1)
      | true =>
        let d3 := Nat.sub m (Nat.mul 8 n)
        let n3 := tabTail5x3N (Nat.div d3 20) (Nat.mod d3 20)
        match Nat.ble (Nat.mul 9 n) m with
        | false => (Nat.add p0 p2, Nat.add n1 n3)
        | true =>
          let d4 := Nat.sub m (Nat.mul 9 n)
          let p4 := tabTail5x4N (Nat.div d4 10) (Nat.mod d4 10)
          match Nat.ble (Nat.mul 12 n) m with
          | false => (Nat.add (Nat.add p0 p2) p4, Nat.add n1 n3)
          | true =>
            let d5 := Nat.sub m (Nat.mul 12 n)
            let n5 := tabTail5x5N (Nat.div d5 4) (Nat.mod d5 4)
            (Nat.add (Nat.add p0 p2) p4, Nat.add (Nat.add n1 n3) n5)

theorem evalTail5_eq (n m : ℕ) : evalTail5 n m = applyChannels n m tailLane5 := by
  have h0 := tabTail5x0N_eq (m / 4) (m % 4)
  have h1 := tabTail5x1N_eq ((m - 3 * n) / 10) ((m - 3 * n) % 10)
  have h2 := tabTail5x2N_eq ((m - 4 * n) / 20) ((m - 4 * n) % 20)
  have h3 := tabTail5x3N_eq ((m - 8 * n) / 20) ((m - 8 * n) % 20)
  have h4 := tabTail5x4N_eq ((m - 9 * n) / 10) ((m - 9 * n) % 10)
  have h5 := tabTail5x5N_eq ((m - 12 * n) / 4) ((m - 12 * n) % 4)
  dsimp only [evalTail5, applyChannels, tailLane5, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      cases hb3 : Nat.ble (8 * n) m
      · have hlt : ¬ 8 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb3; contradiction
        simp [hle1, hle2, show ¬ 8 * n ≤ m by omega, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
      · have hle3 : 8 * n ≤ m := Nat.ble_eq.mp hb3
        cases hb4 : Nat.ble (9 * n) m
        · have hlt : ¬ 9 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb4; contradiction
          simp [hle1, hle2, hle3, show ¬ 9 * n ≤ m by omega, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet]
        · have hle4 : 9 * n ≤ m := Nat.ble_eq.mp hb4
          cases hb5 : Nat.ble (12 * n) m
          · have hlt : ¬ 12 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb5; contradiction
            simp [hle1, hle2, hle3, hle4, show ¬ 12 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
          · have hle5 : 12 * n ≤ m := Nat.ble_eq.mp hb5
            simp [hle1, hle2, hle3, hle4, hle5, blend, amplify, quiet, Nat.add_assoc]

end Aster71.Biv
end
end UnitRayTailB

section UnitRayReport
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
end UnitRayReport
