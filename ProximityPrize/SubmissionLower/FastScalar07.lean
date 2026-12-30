import ProximityPrize.SubmissionLower.FastScalar06
set_option Elab.async false
set_option linter.all false

/- RayTailA -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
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

private theorem rf_ble_B (q : ℕ) : Nat.ble 7 (q + 7) = true :=
  Nat.ble_eq.mpr (by omega)

private theorem rf_sub_B (q : ℕ) : Nat.sub (q + 7) 7 = q := by
  change (q + 7) - 7 = q; omega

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
private theorem rf_u5 (c0 c1 c2 c3 c4 c5 c6 g rD a0 a1 a2 a3 a4 a5 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 120)
    (h0 : 95040 * c0 + 55440 * c1 + 30240 * c2 + 15120 * c3 + 6720 * c4 + 2520 * c5 + 720 * c6 = g * a0)
    (h1 : 48504 * c0 + 31594 * c1 + 19524 * c2 + 11274 * c3 + 5944 * c4 + 2754 * c5 + 1044 * c6 = g * a1)
    (h2 : 9850 * c0 + 7155 * c1 + 5000 * c2 + 3325 * c3 + 2070 * c4 + 1175 * c5 + 580 * c6 = g * a2)
    (h3 : 995 * c0 + 805 * c1 + 635 * c2 + 485 * c3 + 355 * c4 + 245 * c5 + 155 * c6 = g * a3)
    (h4 : 50 * c0 + 45 * c1 + 40 * c2 + 35 * c3 + 30 * c4 + 25 * c5 + 20 * c6 = g * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 + c6 = g * a5)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q)) rD = (chooseFast 5 (q + 7) * c0 + (chooseFast 5 (q + 6) * c1 + (chooseFast 5 (q + 5) * c2 + (chooseFast 5 (q + 4) * c3 + (chooseFast 5 (q + 3) * c4 + (chooseFast 5 (q + 2) * c5 + (chooseFast 5 (q + 1) * c6 + 0))))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7, rf_s5_8]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (95040 * c0 + 55440 * c1 + 30240 * c2 + 15120 * c3 + 6720 * c4 + 2520 * c5 + 720 * c6) + (48504 * c0 + 31594 * c1 + 19524 * c2 + 11274 * c3 + 5944 * c4 + 2754 * c5 + 1044 * c6) * q + (9850 * c0 + 7155 * c1 + 5000 * c2 + 3325 * c3 + 2070 * c4 + 1175 * c5 + 580 * c6) * q ^ 2 + (995 * c0 + 805 * c1 + 635 * c2 + 485 * c3 + 355 * c4 + 245 * c5 + 155 * c6) * q ^ 3 + (50 * c0 + 45 * c1 + 40 * c2 + 35 * c3 + 30 * c4 + 25 * c5 + 20 * c6) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5 + c6) * q ^ 5 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 + (g * a4) * q ^ 4 + (g * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring

private theorem rf_u5_1 (c0 c1 c2 c3 c4 c5 c6 a0 a1 a2 a3 a4 a5 q : ℕ)
    (h0 : 95040 * c0 + 55440 * c1 + 30240 * c2 + 15120 * c3 + 6720 * c4 + 2520 * c5 + 720 * c6 = 120 * a0)
    (h1 : 48504 * c0 + 31594 * c1 + 19524 * c2 + 11274 * c3 + 5944 * c4 + 2754 * c5 + 1044 * c6 = 120 * a1)
    (h2 : 9850 * c0 + 7155 * c1 + 5000 * c2 + 3325 * c3 + 2070 * c4 + 1175 * c5 + 580 * c6 = 120 * a2)
    (h3 : 995 * c0 + 805 * c1 + 635 * c2 + 485 * c3 + 355 * c4 + 245 * c5 + 155 * c6 = 120 * a3)
    (h4 : 50 * c0 + 45 * c1 + 40 * c2 + 35 * c3 + 30 * c4 + 25 * c5 + 20 * c6 = 120 * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 + c6 = 120 * a5)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q) = (chooseFast 5 (q + 7) * c0 + (chooseFast 5 (q + 6) * c1 + (chooseFast 5 (q + 5) * c2 + (chooseFast 5 (q + 4) * c3 + (chooseFast 5 (q + 3) * c4 + (chooseFast 5 (q + 2) * c5 + (chooseFast 5 (q + 1) * c6 + 0))))))) := by
  apply rf_finish1 (g := 120) (Nat.succ_pos 119)
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7, rf_s5_8]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (95040 * c0 + 55440 * c1 + 30240 * c2 + 15120 * c3 + 6720 * c4 + 2520 * c5 + 720 * c6) + (48504 * c0 + 31594 * c1 + 19524 * c2 + 11274 * c3 + 5944 * c4 + 2754 * c5 + 1044 * c6) * q + (9850 * c0 + 7155 * c1 + 5000 * c2 + 3325 * c3 + 2070 * c4 + 1175 * c5 + 580 * c6) * q ^ 2 + (995 * c0 + 805 * c1 + 635 * c2 + 485 * c3 + 355 * c4 + 245 * c5 + 155 * c6) * q ^ 3 + (50 * c0 + 45 * c1 + 40 * c2 + 35 * c3 + 30 * c4 + 25 * c5 + 20 * c6) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5 + c6) * q ^ 5 := by ring
       _ = (120 * a0) + (120 * a1) * q + (120 * a2) * q ^ 2 + (120 * a3) * q ^ 3 + (120 * a4) * q ^ 4 + (120 * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring


private def tabTail0x0N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 876120 (Nat.mul (Nat.add 570003 (Nat.mul (Nat.add 148025 (Nat.mul (Nat.add 19180 (Nat.mul (Nat.add 1240 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 1 => Nat.div (Nat.add 514080 (Nat.mul (Nat.add 323844 (Nat.mul (Nat.add 81440 (Nat.mul (Nat.add 10220 (Nat.mul (Nat.add 640 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 2 => Nat.div (Nat.add 1200600 (Nat.mul (Nat.add 733043 (Nat.mul (Nat.add 178695 (Nat.mul (Nat.add 21740 (Nat.mul (Nat.add 1320 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 3 => Nat.div (Nat.add 697680 (Nat.mul (Nat.add 413274 (Nat.mul (Nat.add 97750 (Nat.mul (Nat.add 11540 (Nat.mul (Nat.add 680 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 11 | 2 => 141 | 3 => 722 | 4 => 2438 | 5 => 6453 | 6 => 14539 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 24 | 2 => 224 | 3 => 1008 | 4 => 3168 | 5 => 8008 | 6 => 17472 | _ => 0
    | 2 => match n with | 0 => 1 | 1 => 47 | 2 => 342 | 3 => 1378 | 4 => 4063 | 5 => 9849 | 6 => 20860 | _ => 0
    | 3 => match n with | 0 => 4 | 1 => 84 | 2 => 504 | 3 => 1848 | 4 => 5148 | 5 => 12012 | 6 => 24752 | _ => 0
    | _ => 0

private theorem tabTail0x0N_eq (n i : ℕ) : (tabTail0x0N n i, 0) = toneAt 5 n [[(0, 0), (11, 0), (75, 0), (41, 0), (1, 0)], [(0, 0), (24, 0), (80, 0), (24, 0)], [(1, 0), (41, 0), (75, 0), (11, 0)], [(4, 0), (60, 0), (60, 0), (4, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail0x0N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 4 30 876120 570003 148025 19180 1240 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 8 15 514080 323844 81440 10220 640 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 4 30 1200600 733043 178695 21740 1320 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 8 15 697680 413274 97750 11540 680 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail0x1N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 18323529 (Nat.mul (Nat.add 12869497 (Nat.mul (Nat.add 3614775 (Nat.mul (Nat.add 507550 (Nat.mul (Nat.add 35625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 39294276 (Nat.mul (Nat.add 27215643 (Nat.mul (Nat.add 7538375 (Nat.mul (Nat.add 1043800 (Nat.mul (Nat.add 72250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 21046137 (Nat.mul (Nat.add 14377461 (Nat.mul (Nat.add 3927935 (Nat.mul (Nat.add 536450 (Nat.mul (Nat.add 36625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 45047406 (Nat.mul (Nat.add 30358577 (Nat.mul (Nat.add 8182155 (Nat.mul (Nat.add 1102400 (Nat.mul (Nat.add 74250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 24083097 (Nat.mul (Nat.add 16014189 (Nat.mul (Nat.add 4258675 (Nat.mul (Nat.add 566150 (Nat.mul (Nat.add 37625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 51455346 (Nat.mul (Nat.add 33766119 (Nat.mul (Nat.add 8861575 (Nat.mul (Nat.add 1162600 (Nat.mul (Nat.add 76250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 27460872 (Nat.mul (Nat.add 17786809 (Nat.mul (Nat.add 4607475 (Nat.mul (Nat.add 596650 (Nat.mul (Nat.add 38625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 58572456 (Nat.mul (Nat.add 37452717 (Nat.mul (Nat.add 9577595 (Nat.mul (Nat.add 1224400 (Nat.mul (Nat.add 78250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 31207368 (Nat.mul (Nat.add 19702641 (Nat.mul (Nat.add 4974815 (Nat.mul (Nat.add 627950 (Nat.mul (Nat.add 39625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 66456024 (Nat.mul (Nat.add 41433203 (Nat.mul (Nat.add 10331175 (Nat.mul (Nat.add 1287800 (Nat.mul (Nat.add 80250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 549 | 2 => 14098 | 3 => 98247 | 4 => 395596 | 5 => 1173745 | 6 => 2865294 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 853 | 2 => 17781 | 3 => 115084 | 4 => 446062 | 5 => 1293015 | 6 => 3107243 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 1277 | 2 => 22194 | 3 => 134151 | 4 => 501548 | 5 => 1421785 | 6 => 3365262 | _ => 0
    | 3 => match n with | 0 => 2 | 1 => 1854 | 2 => 27441 | 3 => 155663 | 4 => 562420 | 5 => 1560612 | 6 => 3640139 | _ => 0
    | 4 => match n with | 0 => 8 | 1 => 2621 | 2 => 33634 | 3 => 179847 | 4 => 629060 | 5 => 1710073 | 6 => 3932686 | _ => 0
    | 5 => match n with | 0 => 23 | 1 => 3622 | 2 => 40896 | 3 => 206945 | 4 => 701869 | 5 => 1870768 | 6 => 4243742 | _ => 0
    | 6 => match n with | 0 => 53 | 1 => 4906 | 2 => 49359 | 3 => 237212 | 4 => 781265 | 5 => 2043318 | 6 => 4574171 | _ => 0
    | 7 => match n with | 0 => 107 | 1 => 6529 | 2 => 59166 | 3 => 270918 | 4 => 867685 | 5 => 2228367 | 6 => 4924864 | _ => 0
    | 8 => match n with | 0 => 197 | 1 => 8554 | 2 => 70471 | 3 => 308348 | 4 => 961585 | 5 => 2426582 | 6 => 5296739 | _ => 0
    | 9 => match n with | 0 => 338 | 1 => 11051 | 2 => 83439 | 3 => 349802 | 4 => 1063440 | 5 => 2638653 | 6 => 5690741 | _ => 0
    | _ => 0

private theorem tabTail0x1N_eq (n i : ℕ) : (0, tabTail0x1N n i) = toneAt 5 n [[(0, 0), (0, 549), (0, 10804), (0, 21894), (0, 6604), (0, 149)], [(0, 0), (0, 853), (0, 12663), (0, 21193), (0, 5213), (0, 78)], [(0, 0), (0, 1277), (0, 14532), (0, 20142), (0, 4012), (0, 37)], [(0, 2), (0, 1842), (0, 16347), (0, 18787), (0, 3007), (0, 15)], [(0, 8), (0, 2573), (0, 18028), (0, 17198), (0, 2188), (0, 5)], [(0, 23), (0, 3484), (0, 19509), (0, 15439), (0, 1544), (0, 1)], [(0, 53), (0, 4588), (0, 20718), (0, 13588), (0, 1053)], [(0, 107), (0, 5887), (0, 21597), (0, 11717), (0, 692)], [(0, 197), (0, 7372), (0, 22102), (0, 9892), (0, 437)], [(0, 338), (0, 9023), (0, 22203), (0, 8173), (0, 263)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail0x1N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 549 10804 21894 6604 149 0 40 3 18323529 12869497 3614775 507550 35625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 853 12663 21193 5213 78 0 20 6 39294276 27215643 7538375 1043800 72250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1277 14532 20142 4012 37 0 40 3 21046137 14377461 3927935 536450 36625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 2 1842 16347 18787 3007 15 0 20 6 45047406 30358577 8182155 1102400 74250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 8 2573 18028 17198 2188 5 0 40 3 24083097 16014189 4258675 566150 37625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 23 3484 19509 15439 1544 1 0 20 6 51455346 33766119 8861575 1162600 76250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 53 4588 20718 13588 1053 0 0 40 3 27460872 17786809 4607475 596650 38625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 107 5887 21597 11717 692 0 0 20 6 58572456 37452717 9577595 1224400 78250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 197 7372 22102 9892 437 0 0 40 3 31207368 19702641 4974815 627950 39625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 338 9023 22203 8173 263 0 0 20 6 66456024 41433203 10331175 1287800 80250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail0x2N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 309660414 (Nat.mul (Nat.add 220176602 (Nat.mul (Nat.add 62617800 (Nat.mul (Nat.add 8903800 (Nat.mul (Nat.add 633000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 641653824 (Nat.mul (Nat.add 453010957 (Nat.mul (Nat.add 127925775 (Nat.mul (Nat.add 18061700 (Nat.mul (Nat.add 1275000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 332313219 (Nat.mul (Nat.add 232969817 (Nat.mul (Nat.add 65327100 (Nat.mul (Nat.add 9158800 (Nat.mul (Nat.add 642000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 688252368 (Nat.mul (Nat.add 479143081 (Nat.mul (Nat.add 133421145 (Nat.mul (Nat.add 18575300 (Nat.mul (Nat.add 1293000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 356272695 (Nat.mul (Nat.add 246312578 (Nat.mul (Nat.add 68113440 (Nat.mul (Nat.add 9417400 (Nat.mul (Nat.add 651000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 737519592 (Nat.mul (Nat.add 506389759 (Nat.mul (Nat.add 139071675 (Nat.mul (Nat.add 19096100 (Nat.mul (Nat.add 1311000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 381594570 (Nat.mul (Nat.add 260220401 (Nat.mul (Nat.add 70977900 (Nat.mul (Nat.add 9679600 (Nat.mul (Nat.add 660000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 789568512 (Nat.mul (Nat.add 534782239 (Nat.mul (Nat.add 144879525 (Nat.mul (Nat.add 19624100 (Nat.mul (Nat.add 1329000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 408336135 (Nat.mul (Nat.add 274709018 (Nat.mul (Nat.add 73921560 (Nat.mul (Nat.add 9945400 (Nat.mul (Nat.add 669000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 844515288 (Nat.mul (Nat.add 564352201 (Nat.mul (Nat.add 150846855 (Nat.mul (Nat.add 20159300 (Nat.mul (Nat.add 1347000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 10 => Nat.div (Nat.add 436556265 (Nat.mul (Nat.add 289794377 (Nat.mul (Nat.add 76945500 (Nat.mul (Nat.add 10214800 (Nat.mul (Nat.add 678000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 11 => Nat.div (Nat.add 902479272 (Nat.mul (Nat.add 595131757 (Nat.mul (Nat.add 156975825 (Nat.mul (Nat.add 20701700 (Nat.mul (Nat.add 1365000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 12 => Nat.div (Nat.add 466315440 (Nat.mul (Nat.add 305492642 (Nat.mul (Nat.add 80050800 (Nat.mul (Nat.add 10487800 (Nat.mul (Nat.add 687000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 13 => Nat.div (Nat.add 963583044 (Nat.mul (Nat.add 627153451 (Nat.mul (Nat.add 163268595 (Nat.mul (Nat.add 21251300 (Nat.mul (Nat.add 1383000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 14 => Nat.div (Nat.add 497675769 (Nat.mul (Nat.add 321820193 (Nat.mul (Nat.add 83238540 (Nat.mul (Nat.add 10764400 (Nat.mul (Nat.add 696000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 15 => Nat.div (Nat.add 1027952466 (Nat.mul (Nat.add 660450259 (Nat.mul (Nat.add 169727325 (Nat.mul (Nat.add 21808100 (Nat.mul (Nat.add 1401000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 16 => Nat.div (Nat.add 530701008 (Nat.mul (Nat.add 338793626 (Nat.mul (Nat.add 86509800 (Nat.mul (Nat.add 11044600 (Nat.mul (Nat.add 705000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 17 => Nat.div (Nat.add 1095716712 (Nat.mul (Nat.add 695055589 (Nat.mul (Nat.add 176354175 (Nat.mul (Nat.add 22372100 (Nat.mul (Nat.add 1419000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 18 => Nat.div (Nat.add 565456584 (Nat.mul (Nat.add 356429753 (Nat.mul (Nat.add 89865660 (Nat.mul (Nat.add 11328400 (Nat.mul (Nat.add 714000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 19 => Nat.div (Nat.add 1167008328 (Nat.mul (Nat.add 731003281 (Nat.mul (Nat.add 183151305 (Nat.mul (Nat.add 22943300 (Nat.mul (Nat.add 1437000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 6934 | 2 => 207468 | 3 => 1537202 | 4 => 6395736 | 5 => 19366670 | 6 => 47937604 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 8797 | 2 => 234319 | 3 => 1668266 | 4 => 6802338 | 5 => 20348235 | 6 => 49957657 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 11039 | 2 => 263878 | 3 => 1808117 | 4 => 7229356 | 5 => 21369195 | 6 => 52045234 | _ => 0
    | 3 => match n with | 0 => 1 | 1 => 13717 | 2 => 296348 | 3 => 1957194 | 4 => 7677555 | 5 => 22430731 | 6 => 54202022 | _ => 0
    | 4 => match n with | 0 => 3 | 1 => 16889 | 2 => 331935 | 3 => 2115941 | 4 => 8147707 | 5 => 23534033 | 6 => 56429719 | _ => 0
    | 5 => match n with | 0 => 9 | 1 => 20623 | 2 => 370862 | 3 => 2284826 | 4 => 8640615 | 5 => 24680329 | 6 => 58730068 | _ => 0
    | 6 => match n with | 0 => 21 | 1 => 24988 | 2 => 413355 | 3 => 2464322 | 4 => 9157089 | 5 => 25870856 | 6 => 61104823 | _ => 0
    | 7 => match n with | 0 => 44 | 1 => 30063 | 2 => 459657 | 3 => 2654926 | 4 => 9697970 | 5 => 27106889 | 6 => 63555783 | _ => 0
    | 8 => match n with | 0 => 83 | 1 => 35929 | 2 => 510015 | 3 => 2857141 | 4 => 10264107 | 5 => 28389713 | 6 => 66084759 | _ => 0
    | 9 => match n with | 0 => 146 | 1 => 42677 | 2 => 564693 | 3 => 3071494 | 4 => 10856380 | 5 => 29720651 | 6 => 68693607 | _ => 0
    | 10 => match n with | 0 => 242 | 1 => 50401 | 2 => 623960 | 3 => 3298519 | 4 => 11475678 | 5 => 31101037 | 6 => 71384196 | _ => 0
    | 11 => match n with | 0 => 383 | 1 => 59205 | 2 => 688102 | 3 => 3538774 | 4 => 12122921 | 5 => 32532243 | 6 => 74158440 | _ => 0
    | 12 => match n with | 0 => 582 | 1 => 69196 | 2 => 757410 | 3 => 3792824 | 4 => 12799038 | 5 => 34015652 | 6 => 77018266 | _ => 0
    | 13 => match n with | 0 => 857 | 1 => 80493 | 2 => 832194 | 3 => 4061260 | 4 => 13504991 | 5 => 35552687 | 6 => 79965648 | _ => 0
    | 14 => match n with | 0 => 1226 | 1 => 93217 | 2 => 912768 | 3 => 4344679 | 4 => 14241750 | 5 => 37144781 | 6 => 83002572 | _ => 0
    | 15 => match n with | 0 => 1713 | 1 => 107502 | 2 => 999466 | 3 => 4643705 | 4 => 15010319 | 5 => 38793408 | 6 => 86131072 | _ => 0
    | 16 => match n with | 0 => 2342 | 1 => 123484 | 2 => 1092626 | 3 => 4958968 | 4 => 15811710 | 5 => 40500052 | 6 => 89353194 | _ => 0
    | 17 => match n with | 0 => 3144 | 1 => 141313 | 2 => 1192607 | 3 => 5291126 | 4 => 16646970 | 5 => 42266239 | 6 => 92671033 | _ => 0
    | 18 => match n with | 0 => 4151 | 1 => 161142 | 2 => 1299773 | 3 => 5640844 | 4 => 17517155 | 5 => 44093506 | 6 => 96086697 | _ => 0
    | 19 => match n with | 0 => 5401 | 1 => 183137 | 2 => 1414508 | 3 => 6008814 | 4 => 18423355 | 5 => 45983431 | 6 => 99602342 | _ => 0
    | _ => 0

private theorem tabTail0x2N_eq (n i : ℕ) : (tabTail0x2N n i, 0) = toneAt 5 n [[(0, 0), (6934, 0), (165864, 0), (396404, 0), (145864, 0), (4934, 0)], [(0, 0), (8797, 0), (181537, 0), (394307, 0), (131587, 0), (3772, 0)], [(0, 0), (11039, 0), (197644, 0), (390434, 0), (118044, 0), (2839, 0)], [(1, 0), (13711, 0), (214061, 0), (384841, 0), (105286, 0), (2100, 0)], [(3, 0), (16871, 0), (230646, 0), (377606, 0), (93351, 0), (1523, 0)], [(9, 0), (20569, 0), (247259, 0), (368819, 0), (82264, 0), (1080, 0)], [(21, 0), (24862, 0), (263742, 0), (358592, 0), (72037, 0), (746, 0)], [(44, 0), (29799, 0), (279939, 0), (347049, 0), (62669, 0), (500, 0)], [(83, 0), (35431, 0), (295686, 0), (334326, 0), (54151, 0), (323, 0)], [(146, 0), (41801, 0), (310821, 0), (320571, 0), (46461, 0), (200, 0)], [(242, 0), (48949, 0), (325184, 0), (305934, 0), (39574, 0), (117, 0)], [(383, 0), (56907, 0), (338617, 0), (290577, 0), (33452, 0), (64, 0)], [(582, 0), (65704, 0), (350964, 0), (274664, 0), (28054, 0), (32, 0)], [(857, 0), (75351, 0), (362091, 0), (258351, 0), (23336, 0), (14, 0)], [(1226, 0), (85861, 0), (371856, 0), (241806, 0), (19246, 0), (5, 0)], [(1713, 0), (97224, 0), (380149, 0), (225179, 0), (15734, 0), (1, 0)], [(2342, 0), (109432, 0), (386852, 0), (208632, 0), (12742, 0)], [(3144, 0), (122449, 0), (391889, 0), (192299, 0), (10219, 0)], [(4151, 0), (136236, 0), (395186, 0), (176316, 0), (8111, 0)], [(5401, 0), (150731, 0), (396701, 0), (160801, 0), (6366, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail0x2N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 6934 165864 396404 145864 4934 0 40 3 309660414 220176602 62617800 8903800 633000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 8797 181537 394307 131587 3772 0 20 6 641653824 453010957 127925775 18061700 1275000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 11039 197644 390434 118044 2839 0 40 3 332313219 232969817 65327100 9158800 642000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 13711 214061 384841 105286 2100 0 20 6 688252368 479143081 133421145 18575300 1293000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 3 16871 230646 377606 93351 1523 0 40 3 356272695 246312578 68113440 9417400 651000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 9 20569 247259 368819 82264 1080 0 20 6 737519592 506389759 139071675 19096100 1311000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 21 24862 263742 358592 72037 746 0 40 3 381594570 260220401 70977900 9679600 660000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 44 29799 279939 347049 62669 500 0 20 6 789568512 534782239 144879525 19624100 1329000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 83 35431 295686 334326 54151 323 0 40 3 408336135 274709018 73921560 9945400 669000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 146 41801 310821 320571 46461 200 0 20 6 844515288 564352201 150846855 20159300 1347000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 242 48949 325184 305934 39574 117 0 40 3 436556265 289794377 76945500 10214800 678000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 383 56907 338617 290577 33452 64 0 20 6 902479272 595131757 156975825 20701700 1365000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 582 65704 350964 274664 28054 32 0 40 3 466315440 305492642 80050800 10487800 687000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 857 75351 362091 258351 23336 14 0 20 6 963583044 627153451 163268595 21251300 1383000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1226 85861 371856 241806 19246 5 0 40 3 497675769 321820193 83238540 10764400 696000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1713 97224 380149 225179 15734 1 0 20 6 1027952466 660450259 169727325 21808100 1401000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2342 109432 386852 208632 12742 0 0 40 3 530701008 338793626 86509800 11044600 705000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 3144 122449 391889 192299 10219 0 0 20 6 1095716712 695055589 176354175 22372100 1419000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4151 136236 395186 176316 8111 0 0 40 3 565456584 356429753 89865660 11328400 714000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 5401 150731 396701 160801 6366 0 0 20 6 1167008328 731003281 183151305 22943300 1437000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail0x3N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 569616474 (Nat.mul (Nat.add 411848857 (Nat.mul (Nat.add 119105625 (Nat.mul (Nat.add 17221700 (Nat.mul (Nat.add 1245000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 295254414 (Nat.mul (Nat.add 211944602 (Nat.mul (Nat.add 60853800 (Nat.mul (Nat.add 8735800 (Nat.mul (Nat.add 627000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 612009762 (Nat.mul (Nat.add 436191631 (Nat.mul (Nat.add 124347195 (Nat.mul (Nat.add 17723300 (Nat.mul (Nat.add 1263000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 317066211 (Nat.mul (Nat.add 224379953 (Nat.mul (Nat.add 63512340 (Nat.mul (Nat.add 8988400 (Nat.mul (Nat.add 636000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 656890248 (Nat.mul (Nat.add 461597839 (Nat.mul (Nat.add 129740325 (Nat.mul (Nat.add 18232100 (Nat.mul (Nat.add 1281000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 340148382 (Nat.mul (Nat.add 237354626 (Nat.mul (Nat.add 66247200 (Nat.mul (Nat.add 9244600 (Nat.mul (Nat.add 645000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 704365794 (Nat.mul (Nat.add 488098009 (Nat.mul (Nat.add 135287175 (Nat.mul (Nat.add 18748100 (Nat.mul (Nat.add 1299000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 364555626 (Nat.mul (Nat.add 250883993 (Nat.mul (Nat.add 69059460 (Nat.mul (Nat.add 9504400 (Nat.mul (Nat.add 654000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 754547346 (Nat.mul (Nat.add 515723101 (Nat.mul (Nat.add 140989905 (Nat.mul (Nat.add 19271300 (Nat.mul (Nat.add 1317000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 390344190 (Nat.mul (Nat.add 264983642 (Nat.mul (Nat.add 71950200 (Nat.mul (Nat.add 9767800 (Nat.mul (Nat.add 663000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 10 => Nat.div (Nat.add 807548958 (Nat.mul (Nat.add 544504507 (Nat.mul (Nat.add 146850675 (Nat.mul (Nat.add 19801700 (Nat.mul (Nat.add 1335000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 11 => Nat.div (Nat.add 417571890 (Nat.mul (Nat.add 279669377 (Nat.mul (Nat.add 74920500 (Nat.mul (Nat.add 10034800 (Nat.mul (Nat.add 672000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 12 => Nat.div (Nat.add 863487852 (Nat.mul (Nat.add 574474051 (Nat.mul (Nat.add 152871645 (Nat.mul (Nat.add 20339300 (Nat.mul (Nat.add 1353000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 13 => Nat.div (Nat.add 446298135 (Nat.mul (Nat.add 294957218 (Nat.mul (Nat.add 77971440 (Nat.mul (Nat.add 10305400 (Nat.mul (Nat.add 681000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 14 => Nat.div (Nat.add 922484448 (Nat.mul (Nat.add 605663989 (Nat.mul (Nat.add 159054975 (Nat.mul (Nat.add 20884100 (Nat.mul (Nat.add 1371000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 15 => Nat.div (Nat.add 476583945 (Nat.mul (Nat.add 310863401 (Nat.mul (Nat.add 81104100 (Nat.mul (Nat.add 10579600 (Nat.mul (Nat.add 690000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 16 => Nat.div (Nat.add 984662418 (Nat.mul (Nat.add 638107009 (Nat.mul (Nat.add 165402825 (Nat.mul (Nat.add 21436100 (Nat.mul (Nat.add 1389000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 17 => Nat.div (Nat.add 508491975 (Nat.mul (Nat.add 327404378 (Nat.mul (Nat.add 84319560 (Nat.mul (Nat.add 10857400 (Nat.mul (Nat.add 699000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 18 => Nat.div (Nat.add 1050148722 (Nat.mul (Nat.add 671836231 (Nat.mul (Nat.add 171917355 (Nat.mul (Nat.add 21995300 (Nat.mul (Nat.add 1407000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 19 => Nat.div (Nat.add 542086536 (Nat.mul (Nat.add 344596817 (Nat.mul (Nat.add 87618900 (Nat.mul (Nat.add 11138800 (Nat.mul (Nat.add 708000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 3772 | 2 => 154219 | 3 => 1263041 | 4 => 5521938 | 5 => 17222610 | 6 => 43476757 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 4934 | 2 => 175468 | 3 => 1375202 | 4 => 5883736 | 5 => 18116670 | 6 => 45345604 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 6366 | 2 => 198997 | 3 => 1495193 | 4 => 6264254 | 5 => 19047480 | 6 => 47278171 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 8111 | 2 => 224982 | 3 => 1623413 | 4 => 6664204 | 5 => 20016155 | 6 => 49276066 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 10219 | 2 => 253613 | 3 => 1760282 | 4 => 7084326 | 5 => 21023845 | 6 => 51340939 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 12742 | 2 => 285084 | 3 => 1906226 | 4 => 7525368 | 5 => 22071710 | 6 => 53474452 | _ => 0
    | 6 => match n with | 0 => 1 | 1 => 15740 | 2 => 319604 | 3 => 2061693 | 4 => 7988107 | 5 => 23160946 | 6 => 55678310 | _ => 0
    | 7 => match n with | 0 => 5 | 1 => 19276 | 2 => 357387 | 3 => 2227138 | 4 => 8473329 | 5 => 24292760 | 6 => 57954231 | _ => 0
    | 8 => match n with | 0 => 14 | 1 => 23420 | 2 => 398661 | 3 => 2403037 | 4 => 8981848 | 5 => 25468394 | 6 => 60303975 | _ => 0
    | 9 => match n with | 0 => 32 | 1 => 28246 | 2 => 443660 | 3 => 2589874 | 4 => 9514488 | 5 => 26689102 | 6 => 62729316 | _ => 0
    | 10 => match n with | 0 => 64 | 1 => 33836 | 2 => 492633 | 3 => 2788155 | 4 => 10072102 | 5 => 27956174 | 6 => 65232071 | _ => 0
    | 11 => match n with | 0 => 117 | 1 => 40276 | 2 => 545835 | 3 => 2998394 | 4 => 10655553 | 5 => 29270912 | 6 => 67814071 | _ => 0
    | 12 => match n with | 0 => 200 | 1 => 47661 | 2 => 603537 | 3 => 3221128 | 4 => 11265734 | 5 => 30634655 | 6 => 70477191 | _ => 0
    | 13 => match n with | 0 => 323 | 1 => 56089 | 2 => 666015 | 3 => 3456901 | 4 => 11903547 | 5 => 32048753 | 6 => 73223319 | _ => 0
    | 14 => match n with | 0 => 500 | 1 => 65669 | 2 => 733563 | 3 => 3706282 | 4 => 12569926 | 5 => 33514595 | 6 => 76054389 | _ => 0
    | 15 => match n with | 0 => 746 | 1 => 76513 | 2 => 806480 | 3 => 3969847 | 4 => 13265814 | 5 => 35033581 | 6 => 78972348 | _ => 0
    | 16 => match n with | 0 => 1080 | 1 => 88744 | 2 => 885083 | 3 => 4248197 | 4 => 13992186 | 5 => 36607150 | 6 => 81979189 | _ => 0
    | 17 => match n with | 0 => 1523 | 1 => 102489 | 2 => 969695 | 3 => 4541941 | 4 => 14750027 | 5 => 38236753 | 6 => 85076919 | _ => 0
    | 18 => match n with | 0 => 2100 | 1 => 117886 | 2 => 1060657 | 3 => 4851713 | 4 => 15540354 | 5 => 39923880 | 6 => 88267591 | _ => 0
    | 19 => match n with | 0 => 2839 | 1 => 135078 | 2 => 1158317 | 3 => 5178156 | 4 => 16364195 | 5 => 41670034 | 6 => 91553273 | _ => 0
    | _ => 0

private theorem tabTail0x3N_eq (n i : ℕ) : (0, tabTail0x3N n i) = toneAt 5 n [[(0, 0), (0, 3772), (0, 131587), (0, 394307), (0, 181537), (0, 8797)], [(0, 0), (0, 4934), (0, 145864), (0, 396404), (0, 165864), (0, 6934)], [(0, 0), (0, 6366), (0, 160801), (0, 396701), (0, 150731), (0, 5401)], [(0, 0), (0, 8111), (0, 176316), (0, 395186), (0, 136236), (0, 4151)], [(0, 0), (0, 10219), (0, 192299), (0, 391889), (0, 122449), (0, 3144)], [(0, 0), (0, 12742), (0, 208632), (0, 386852), (0, 109432), (0, 2342)], [(0, 1), (0, 15734), (0, 225179), (0, 380149), (0, 97224), (0, 1713)], [(0, 5), (0, 19246), (0, 241806), (0, 371856), (0, 85861), (0, 1226)], [(0, 14), (0, 23336), (0, 258351), (0, 362091), (0, 75351), (0, 857)], [(0, 32), (0, 28054), (0, 274664), (0, 350964), (0, 65704), (0, 582)], [(0, 64), (0, 33452), (0, 290577), (0, 338617), (0, 56907), (0, 383)], [(0, 117), (0, 39574), (0, 305934), (0, 325184), (0, 48949), (0, 242)], [(0, 200), (0, 46461), (0, 320571), (0, 310821), (0, 41801), (0, 146)], [(0, 323), (0, 54151), (0, 334326), (0, 295686), (0, 35431), (0, 83)], [(0, 500), (0, 62669), (0, 347049), (0, 279939), (0, 29799), (0, 44)], [(0, 746), (0, 72037), (0, 358592), (0, 263742), (0, 24862), (0, 21)], [(0, 1080), (0, 82264), (0, 368819), (0, 247259), (0, 20569), (0, 9)], [(0, 1523), (0, 93351), (0, 377606), (0, 230646), (0, 16871), (0, 3)], [(0, 2100), (0, 105286), (0, 384841), (0, 214061), (0, 13711), (0, 1)], [(0, 2839), (0, 118044), (0, 390434), (0, 197644), (0, 11039)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail0x3N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 3772 131587 394307 181537 8797 0 20 6 569616474 411848857 119105625 17221700 1245000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4934 145864 396404 165864 6934 0 40 3 295254414 211944602 60853800 8735800 627000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 6366 160801 396701 150731 5401 0 20 6 612009762 436191631 124347195 17723300 1263000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 8111 176316 395186 136236 4151 0 40 3 317066211 224379953 63512340 8988400 636000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 10219 192299 391889 122449 3144 0 20 6 656890248 461597839 129740325 18232100 1281000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 12742 208632 386852 109432 2342 0 40 3 340148382 237354626 66247200 9244600 645000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 15734 225179 380149 97224 1713 0 20 6 704365794 488098009 135287175 18748100 1299000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 5 19246 241806 371856 85861 1226 0 40 3 364555626 250883993 69059460 9504400 654000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 14 23336 258351 362091 75351 857 0 20 6 754547346 515723101 140989905 19271300 1317000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 32 28054 274664 350964 65704 582 0 40 3 390344190 264983642 71950200 9767800 663000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 64 33452 290577 338617 56907 383 0 20 6 807548958 544504507 146850675 19801700 1335000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 117 39574 305934 325184 48949 242 0 40 3 417571890 279669377 74920500 10034800 672000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 200 46461 320571 310821 41801 146 0 20 6 863487852 574474051 152871645 20339300 1353000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 323 54151 334326 295686 35431 83 0 40 3 446298135 294957218 77971440 10305400 681000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 500 62669 347049 279939 29799 44 0 20 6 922484448 605663989 159054975 20884100 1371000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 746 72037 358592 263742 24862 21 0 40 3 476583945 310863401 81104100 10579600 690000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1080 82264 368819 247259 20569 9 0 20 6 984662418 638107009 165402825 21436100 1389000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1523 93351 377606 230646 16871 3 0 40 3 508491975 327404378 84319560 10857400 699000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 2100 105286 384841 214061 13711 1 0 20 6 1050148722 671836231 171917355 21995300 1407000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 2839 118044 390434 197644 11039 0 0 40 3 542086536 344596817 87618900 11138800 708000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail0x4N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 28482426 (Nat.mul (Nat.add 21039543 (Nat.mul (Nat.add 6215225 (Nat.mul (Nat.add 917800 (Nat.mul (Nat.add 67750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 15324729 (Nat.mul (Nat.add 11155197 (Nat.mul (Nat.add 3247325 (Nat.mul (Nat.add 472550 (Nat.mul (Nat.add 34375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 32946396 (Nat.mul (Nat.add 23637953 (Nat.mul (Nat.add 6782325 (Nat.mul (Nat.add 972800 (Nat.mul (Nat.add 69750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 17689497 (Nat.mul (Nat.add 12511941 (Nat.mul (Nat.add 3539185 (Nat.mul (Nat.add 500450 (Nat.mul (Nat.add 35375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 37953174 (Nat.mul (Nat.add 26469867 (Nat.mul (Nat.add 7382905 (Nat.mul (Nat.add 1029400 (Nat.mul (Nat.add 71750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 20337513 (Nat.mul (Nat.add 13988809 (Nat.mul (Nat.add 3848025 (Nat.mul (Nat.add 529150 (Nat.mul (Nat.add 36375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 43550814 (Nat.mul (Nat.add 29548869 (Nat.mul (Nat.add 8017925 (Nat.mul (Nat.add 1087600 (Nat.mul (Nat.add 73750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 23293488 (Nat.mul (Nat.add 15592689 (Nat.mul (Nat.add 4174325 (Nat.mul (Nat.add 558650 (Nat.mul (Nat.add 37375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 49790124 (Nat.mul (Nat.add 32888927 (Nat.mul (Nat.add 8688345 (Nat.mul (Nat.add 1147400 (Nat.mul (Nat.add 75750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 26583528 (Nat.mul (Nat.add 17330661 (Nat.mul (Nat.add 4518565 (Nat.mul (Nat.add 588950 (Nat.mul (Nat.add 38375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 78 | 2 => 5681 | 3 => 54109 | 4 => 253662 | 5 => 823640 | 6 => 2134343 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 149 | 2 => 7498 | 3 => 64647 | 4 => 289196 | 5 => 913745 | 6 => 2325894 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 263 | 2 => 9751 | 3 => 76764 | 4 => 328602 | 5 => 1011565 | 6 => 2530953 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 437 | 2 => 12514 | 3 => 90631 | 4 => 372188 | 5 => 1117585 | 6 => 2750222 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 692 | 2 => 15869 | 3 => 106431 | 4 => 420278 | 5 => 1232310 | 6 => 2984427 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 1053 | 2 => 19906 | 3 => 124359 | 4 => 473212 | 5 => 1356265 | 6 => 3234318 | _ => 0
    | 6 => match n with | 0 => 1 | 1 => 1550 | 2 => 24724 | 3 => 144623 | 4 => 531347 | 5 => 1489996 | 6 => 3500670 | _ => 0
    | 7 => match n with | 0 => 5 | 1 => 2218 | 2 => 30431 | 3 => 167444 | 4 => 595057 | 5 => 1634070 | 6 => 3784283 | _ => 0
    | 8 => match n with | 0 => 15 | 1 => 3097 | 2 => 37144 | 3 => 193056 | 4 => 664733 | 5 => 1789075 | 6 => 4085982 | _ => 0
    | 9 => match n with | 0 => 37 | 1 => 4234 | 2 => 44991 | 3 => 221708 | 4 => 740785 | 5 => 1955622 | 6 => 4406619 | _ => 0
    | _ => 0

private theorem tabTail0x4N_eq (n i : ℕ) : (tabTail0x4N n i, 0) = toneAt 5 n [[(0, 0), (78, 0), (5213, 0), (21193, 0), (12663, 0), (853, 0)], [(0, 0), (149, 0), (6604, 0), (21894, 0), (10804, 0), (549, 0)], [(0, 0), (263, 0), (8173, 0), (22203, 0), (9023, 0), (338, 0)], [(0, 0), (437, 0), (9892, 0), (22102, 0), (7372, 0), (197, 0)], [(0, 0), (692, 0), (11717, 0), (21597, 0), (5887, 0), (107, 0)], [(0, 0), (1053, 0), (13588, 0), (20718, 0), (4588, 0), (53, 0)], [(1, 0), (1544, 0), (15439, 0), (19509, 0), (3484, 0), (23, 0)], [(5, 0), (2188, 0), (17198, 0), (18028, 0), (2573, 0), (8, 0)], [(15, 0), (3007, 0), (18787, 0), (16347, 0), (1842, 0), (2, 0)], [(37, 0), (4012, 0), (20142, 0), (14532, 0), (1277, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail0x4N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 78 5213 21193 12663 853 0 20 6 28482426 21039543 6215225 917800 67750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 149 6604 21894 10804 549 0 40 3 15324729 11155197 3247325 472550 34375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 263 8173 22203 9023 338 0 20 6 32946396 23637953 6782325 972800 69750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 437 9892 22102 7372 197 0 40 3 17689497 12511941 3539185 500450 35375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 692 11717 21597 5887 107 0 20 6 37953174 26469867 7382905 1029400 71750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 1053 13588 20718 4588 53 0 40 3 20337513 13988809 3848025 529150 36375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 1544 15439 19509 3484 23 0 20 6 43550814 29548869 8017925 1087600 73750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 5 2188 17198 18028 2573 8 0 40 3 23293488 15592689 4174325 558650 37375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 15 3007 18787 16347 1842 2 0 20 6 49790124 32888927 8688345 1147400 75750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 37 4012 20142 14532 1277 0 0 40 3 26583528 17330661 4518565 588950 38375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail0x5N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 120120 (Nat.mul (Nat.add 101524 (Nat.mul (Nat.add 34200 (Nat.mul (Nat.add 5740 (Nat.mul (Nat.add 480 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 1 => Nat.div (Nat.add 295470 (Nat.mul (Nat.add 239463 (Nat.mul (Nat.add 77375 (Nat.mul (Nat.add 12460 (Nat.mul (Nat.add 1000 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 2 => Nat.div (Nat.add 180180 (Nat.mul (Nat.add 140274 (Nat.mul (Nat.add 43550 (Nat.mul (Nat.add 6740 (Nat.mul (Nat.add 520 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 3 => Nat.div (Nat.add 436170 (Nat.mul (Nat.add 326693 (Nat.mul (Nat.add 97605 (Nat.mul (Nat.add 14540 (Nat.mul (Nat.add 1080 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 24 | 4 => 224 | 5 => 1008 | 6 => 3168 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 47 | 4 => 342 | 5 => 1378 | 6 => 4063 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 0 | 2 => 4 | 3 => 84 | 4 => 504 | 5 => 1848 | 6 => 5148 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 0 | 2 => 11 | 3 => 141 | 4 => 722 | 5 => 2438 | 6 => 6453 | _ => 0
    | _ => 0

private theorem tabTail0x5N_eq (n i : ℕ) : (0, tabTail0x5N n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 24), (0, 80), (0, 24)], [(0, 0), (0, 0), (0, 1), (0, 41), (0, 75), (0, 11)], [(0, 0), (0, 0), (0, 4), (0, 60), (0, 60), (0, 4)], [(0, 0), (0, 0), (0, 11), (0, 75), (0, 41), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail0x5N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 24 80 24 0 8 15 120120 101524 34200 5740 480 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 1 41 75 11 0 4 30 295470 239463 77375 12460 1000 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 4 60 60 4 0 8 15 180180 140274 43550 6740 520 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 11 75 41 1 0 4 30 436170 326693 97605 14540 1080 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalTail0 (n m : ℕ) : Note :=
  let p0 := tabTail0x0N (Nat.div m 4) (Nat.mod m 4)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (p0, 0)
  | true =>
    let d1 := Nat.sub m (Nat.mul 3 n)
    let n1 := tabTail0x1N (Nat.div d1 10) (Nat.mod d1 10)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (p0, n1)
    | true =>
      let d2 := Nat.sub m (Nat.mul 4 n)
      let p2 := tabTail0x2N (Nat.div d2 20) (Nat.mod d2 20)
      match Nat.ble (Nat.mul 8 n) m with
      | false => (Nat.add p0 p2, n1)
      | true =>
        let d3 := Nat.sub m (Nat.mul 8 n)
        let n3 := tabTail0x3N (Nat.div d3 20) (Nat.mod d3 20)
        match Nat.ble (Nat.mul 9 n) m with
        | false => (Nat.add p0 p2, Nat.add n1 n3)
        | true =>
          let d4 := Nat.sub m (Nat.mul 9 n)
          let p4 := tabTail0x4N (Nat.div d4 10) (Nat.mod d4 10)
          match Nat.ble (Nat.mul 12 n) m with
          | false => (Nat.add (Nat.add p0 p2) p4, Nat.add n1 n3)
          | true =>
            let d5 := Nat.sub m (Nat.mul 12 n)
            let n5 := tabTail0x5N (Nat.div d5 4) (Nat.mod d5 4)
            (Nat.add (Nat.add p0 p2) p4, Nat.add (Nat.add n1 n3) n5)

theorem evalTail0_eq (n m : ℕ) : evalTail0 n m = applyChannels n m tailLane0 := by
  have h0 := tabTail0x0N_eq (m / 4) (m % 4)
  have h1 := tabTail0x1N_eq ((m - 3 * n) / 10) ((m - 3 * n) % 10)
  have h2 := tabTail0x2N_eq ((m - 4 * n) / 20) ((m - 4 * n) % 20)
  have h3 := tabTail0x3N_eq ((m - 8 * n) / 20) ((m - 8 * n) % 20)
  have h4 := tabTail0x4N_eq ((m - 9 * n) / 10) ((m - 9 * n) % 10)
  have h5 := tabTail0x5N_eq ((m - 12 * n) / 4) ((m - 12 * n) % 4)
  dsimp only [evalTail0, applyChannels, tailLane0, Channel.calcAt, chooseFast]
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

private def tabTail1x0N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 876120 (Nat.mul (Nat.add 570003 (Nat.mul (Nat.add 148025 (Nat.mul (Nat.add 19180 (Nat.mul (Nat.add 1240 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 1 => Nat.div (Nat.add 514080 (Nat.mul (Nat.add 323844 (Nat.mul (Nat.add 81440 (Nat.mul (Nat.add 10220 (Nat.mul (Nat.add 640 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 2 => Nat.div (Nat.add 1200600 (Nat.mul (Nat.add 733043 (Nat.mul (Nat.add 178695 (Nat.mul (Nat.add 21740 (Nat.mul (Nat.add 1320 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 3 => Nat.div (Nat.add 697680 (Nat.mul (Nat.add 413274 (Nat.mul (Nat.add 97750 (Nat.mul (Nat.add 11540 (Nat.mul (Nat.add 680 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 11 | 2 => 141 | 3 => 722 | 4 => 2438 | 5 => 6453 | 6 => 14539 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 24 | 2 => 224 | 3 => 1008 | 4 => 3168 | 5 => 8008 | 6 => 17472 | _ => 0
    | 2 => match n with | 0 => 1 | 1 => 47 | 2 => 342 | 3 => 1378 | 4 => 4063 | 5 => 9849 | 6 => 20860 | _ => 0
    | 3 => match n with | 0 => 4 | 1 => 84 | 2 => 504 | 3 => 1848 | 4 => 5148 | 5 => 12012 | 6 => 24752 | _ => 0
    | _ => 0

private theorem tabTail1x0N_eq (n i : ℕ) : (tabTail1x0N n i, 0) = toneAt 5 n [[(0, 0), (11, 0), (75, 0), (41, 0), (1, 0)], [(0, 0), (24, 0), (80, 0), (24, 0)], [(1, 0), (41, 0), (75, 0), (11, 0)], [(4, 0), (60, 0), (60, 0), (4, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail1x0N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 4 30 876120 570003 148025 19180 1240 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 8 15 514080 323844 81440 10220 640 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 4 30 1200600 733043 178695 21740 1320 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 8 15 697680 413274 97750 11540 680 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail1x1N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 17689497 (Nat.mul (Nat.add 12511941 (Nat.mul (Nat.add 3539185 (Nat.mul (Nat.add 500450 (Nat.mul (Nat.add 35375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 37953174 (Nat.mul (Nat.add 26469867 (Nat.mul (Nat.add 7382905 (Nat.mul (Nat.add 1029400 (Nat.mul (Nat.add 71750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 20337513 (Nat.mul (Nat.add 13988809 (Nat.mul (Nat.add 3848025 (Nat.mul (Nat.add 529150 (Nat.mul (Nat.add 36375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 43550814 (Nat.mul (Nat.add 29548869 (Nat.mul (Nat.add 8017925 (Nat.mul (Nat.add 1087600 (Nat.mul (Nat.add 73750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 23293488 (Nat.mul (Nat.add 15592689 (Nat.mul (Nat.add 4174325 (Nat.mul (Nat.add 558650 (Nat.mul (Nat.add 37375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 49790124 (Nat.mul (Nat.add 32888927 (Nat.mul (Nat.add 8688345 (Nat.mul (Nat.add 1147400 (Nat.mul (Nat.add 75750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 26583528 (Nat.mul (Nat.add 17330661 (Nat.mul (Nat.add 4518565 (Nat.mul (Nat.add 588950 (Nat.mul (Nat.add 38375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 56724744 (Nat.mul (Nat.add 36504393 (Nat.mul (Nat.add 9395125 (Nat.mul (Nat.add 1208800 (Nat.mul (Nat.add 77750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 30235176 (Nat.mul (Nat.add 19209997 (Nat.mul (Nat.add 4881225 (Nat.mul (Nat.add 620050 (Nat.mul (Nat.add 39375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 64411224 (Nat.mul (Nat.add 40410003 (Nat.mul (Nat.add 10139225 (Nat.mul (Nat.add 1271800 (Nat.mul (Nat.add 79750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 437 | 2 => 12514 | 3 => 90631 | 4 => 372188 | 5 => 1117585 | 6 => 2750222 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 692 | 2 => 15869 | 3 => 106431 | 4 => 420278 | 5 => 1232310 | 6 => 2984427 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 1053 | 2 => 19906 | 3 => 124359 | 4 => 473212 | 5 => 1356265 | 6 => 3234318 | _ => 0
    | 3 => match n with | 0 => 1 | 1 => 1550 | 2 => 24724 | 3 => 144623 | 4 => 531347 | 5 => 1489996 | 6 => 3500670 | _ => 0
    | 4 => match n with | 0 => 5 | 1 => 2218 | 2 => 30431 | 3 => 167444 | 4 => 595057 | 5 => 1634070 | 6 => 3784283 | _ => 0
    | 5 => match n with | 0 => 15 | 1 => 3097 | 2 => 37144 | 3 => 193056 | 4 => 664733 | 5 => 1789075 | 6 => 4085982 | _ => 0
    | 6 => match n with | 0 => 37 | 1 => 4234 | 2 => 44991 | 3 => 221708 | 4 => 740785 | 5 => 1955622 | 6 => 4406619 | _ => 0
    | 7 => match n with | 0 => 78 | 1 => 5681 | 2 => 54109 | 3 => 253662 | 4 => 823640 | 5 => 2134343 | 6 => 4747071 | _ => 0
    | 8 => match n with | 0 => 149 | 1 => 7498 | 2 => 64647 | 3 => 289196 | 4 => 913745 | 5 => 2325894 | 6 => 5108243 | _ => 0
    | 9 => match n with | 0 => 263 | 1 => 9751 | 2 => 76764 | 3 => 328602 | 4 => 1011565 | 5 => 2530953 | 6 => 5491066 | _ => 0
    | _ => 0

private theorem tabTail1x1N_eq (n i : ℕ) : (0, tabTail1x1N n i) = toneAt 5 n [[(0, 0), (0, 437), (0, 9892), (0, 22102), (0, 7372), (0, 197)], [(0, 0), (0, 692), (0, 11717), (0, 21597), (0, 5887), (0, 107)], [(0, 0), (0, 1053), (0, 13588), (0, 20718), (0, 4588), (0, 53)], [(0, 1), (0, 1544), (0, 15439), (0, 19509), (0, 3484), (0, 23)], [(0, 5), (0, 2188), (0, 17198), (0, 18028), (0, 2573), (0, 8)], [(0, 15), (0, 3007), (0, 18787), (0, 16347), (0, 1842), (0, 2)], [(0, 37), (0, 4012), (0, 20142), (0, 14532), (0, 1277)], [(0, 78), (0, 5213), (0, 21193), (0, 12663), (0, 853)], [(0, 149), (0, 6604), (0, 21894), (0, 10804), (0, 549)], [(0, 263), (0, 8173), (0, 22203), (0, 9023), (0, 338)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail1x1N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 437 9892 22102 7372 197 0 40 3 17689497 12511941 3539185 500450 35375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 692 11717 21597 5887 107 0 20 6 37953174 26469867 7382905 1029400 71750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1053 13588 20718 4588 53 0 40 3 20337513 13988809 3848025 529150 36375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 1544 15439 19509 3484 23 0 20 6 43550814 29548869 8017925 1087600 73750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 5 2188 17198 18028 2573 8 0 40 3 23293488 15592689 4174325 558650 37375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 15 3007 18787 16347 1842 2 0 20 6 49790124 32888927 8688345 1147400 75750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 37 4012 20142 14532 1277 0 0 40 3 26583528 17330661 4518565 588950 38375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 78 5213 21193 12663 853 0 0 20 6 56724744 36504393 9395125 1208800 77750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 149 6604 21894 10804 549 0 0 40 3 30235176 19209997 4881225 620050 39375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 263 8173 22203 9023 338 0 0 20 6 64411224 40410003 10139225 1271800 79750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail1x2N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 302388807 (Nat.mul (Nat.add 216031201 (Nat.mul (Nat.add 61731600 (Nat.mul (Nat.add 8819600 (Nat.mul (Nat.add 630000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 626691618 (Nat.mul (Nat.add 444541649 (Nat.mul (Nat.add 126128025 (Nat.mul (Nat.add 17892100 (Nat.mul (Nat.add 1269000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 324618126 (Nat.mul (Nat.add 228644638 (Nat.mul (Nat.add 64415460 (Nat.mul (Nat.add 9073400 (Nat.mul (Nat.add 639000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 672425082 (Nat.mul (Nat.add 470309111 (Nat.mul (Nat.add 131572155 (Nat.mul (Nat.add 18403300 (Nat.mul (Nat.add 1287000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 348135882 (Nat.mul (Nat.add 241802497 (Nat.mul (Nat.add 67176000 (Nat.mul (Nat.add 9330800 (Nat.mul (Nat.add 648000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 720790248 (Nat.mul (Nat.add 497180807 (Nat.mul (Nat.add 137170725 (Nat.mul (Nat.add 18921700 (Nat.mul (Nat.add 1305000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 372997287 (Nat.mul (Nat.add 255520222 (Nat.mul (Nat.add 70014300 (Nat.mul (Nat.add 9591800 (Nat.mul (Nat.add 657000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 771899088 (Nat.mul (Nat.add 525187841 (Nat.mul (Nat.add 142925895 (Nat.mul (Nat.add 19447300 (Nat.mul (Nat.add 1323000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 399259110 (Nat.mul (Nat.add 269813473 (Nat.mul (Nat.add 72931440 (Nat.mul (Nat.add 9856400 (Nat.mul (Nat.add 666000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 825866712 (Nat.mul (Nat.add 554361749 (Nat.mul (Nat.add 148839825 (Nat.mul (Nat.add 19980100 (Nat.mul (Nat.add 1341000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 10 => Nat.div (Nat.add 426979695 (Nat.mul (Nat.add 284698126 (Nat.mul (Nat.add 75928500 (Nat.mul (Nat.add 10124600 (Nat.mul (Nat.add 675000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 11 => Nat.div (Nat.add 882811398 (Nat.mul (Nat.add 584734499 (Nat.mul (Nat.add 154914675 (Nat.mul (Nat.add 20520100 (Nat.mul (Nat.add 1359000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 12 => Nat.div (Nat.add 456218985 (Nat.mul (Nat.add 300190273 (Nat.mul (Nat.add 79006560 (Nat.mul (Nat.add 10396400 (Nat.mul (Nat.add 684000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 13 => Nat.div (Nat.add 942854652 (Nat.mul (Nat.add 616338491 (Nat.mul (Nat.add 161152605 (Nat.mul (Nat.add 21067300 (Nat.mul (Nat.add 1377000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 14 => Nat.div (Nat.add 487038543 (Nat.mul (Nat.add 316306222 (Nat.mul (Nat.add 82166700 (Nat.mul (Nat.add 10671800 (Nat.mul (Nat.add 693000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 15 => Nat.div (Nat.add 1006121232 (Nat.mul (Nat.add 649206557 (Nat.mul (Nat.add 167555775 (Nat.mul (Nat.add 21621700 (Nat.mul (Nat.add 1395000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 16 => Nat.div (Nat.add 519501573 (Nat.mul (Nat.add 333062497 (Nat.mul (Nat.add 85410000 (Nat.mul (Nat.add 10950800 (Nat.mul (Nat.add 702000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 17 => Nat.div (Nat.add 1072739208 (Nat.mul (Nat.add 683371961 (Nat.mul (Nat.add 174126345 (Nat.mul (Nat.add 22183300 (Nat.mul (Nat.add 1413000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 18 => Nat.div (Nat.add 553672944 (Nat.mul (Nat.add 350475838 (Nat.mul (Nat.add 88737540 (Nat.mul (Nat.add 11233400 (Nat.mul (Nat.add 711000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 19 => Nat.div (Nat.add 1142839992 (Nat.mul (Nat.add 718868399 (Nat.mul (Nat.add 180866475 (Nat.mul (Nat.add 22752100 (Nat.mul (Nat.add 1431000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 5867 | 2 => 190934 | 3 => 1454401 | 4 => 6135468 | 5 => 18733335 | 6 => 46627202 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 7504 | 2 => 216083 | 3 => 1579837 | 4 => 6528866 | 5 => 19689270 | 6 => 48603149 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 9486 | 2 => 243812 | 3 => 1713778 | 4 => 6942184 | 5 => 20683830 | 6 => 50645516 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 11866 | 2 => 274317 | 3 => 1856653 | 4 => 7376174 | 5 => 21718180 | 6 => 52755971 | _ => 0
    | 4 => match n with | 0 => 1 | 1 => 14700 | 2 => 307799 | 3 => 2008898 | 4 => 7831597 | 5 => 22793496 | 6 => 54936195 | _ => 0
    | 5 => match n with | 0 => 4 | 1 => 18051 | 2 => 344473 | 3 => 2170970 | 4 => 8309242 | 5 => 23910989 | 6 => 57187911 | _ => 0
    | 6 => match n with | 0 => 11 | 1 => 21985 | 2 => 384559 | 3 => 2343333 | 4 => 8809907 | 5 => 25071881 | 6 => 59512855 | _ => 0
    | 7 => match n with | 0 => 26 | 1 => 26577 | 2 => 428293 | 3 => 2526474 | 4 => 9334420 | 5 => 26277431 | 6 => 61912807 | _ => 0
    | 8 => match n with | 0 => 53 | 1 => 31904 | 2 => 475915 | 3 => 2720886 | 4 => 9883617 | 5 => 27528908 | 6 => 64389559 | _ => 0
    | 9 => match n with | 0 => 99 | 1 => 38053 | 2 => 527682 | 3 => 2927086 | 4 => 10458365 | 5 => 28827619 | 6 => 66944948 | _ => 0
    | 10 => match n with | 0 => 171 | 1 => 45113 | 2 => 583855 | 3 => 3145597 | 4 => 11059539 | 5 => 30174881 | 6 => 69580823 | _ => 0
    | 11 => match n with | 0 => 280 | 1 => 53184 | 2 => 644713 | 3 => 3376967 | 4 => 11688046 | 5 => 31572050 | 6 => 72299079 | _ => 0
    | 12 => match n with | 0 => 438 | 1 => 62369 | 2 => 710540 | 3 => 3621751 | 4 => 12344802 | 5 => 33020493 | 6 => 75101624 | _ => 0
    | 13 => match n with | 0 => 660 | 1 => 72781 | 2 => 781637 | 3 => 3880528 | 4 => 13030754 | 5 => 34521615 | 6 => 77990411 | _ => 0
    | 14 => match n with | 0 => 963 | 1 => 84537 | 2 => 858311 | 3 => 4153885 | 4 => 13746859 | 5 => 36076833 | 6 => 80967407 | _ => 0
    | 15 => match n with | 0 => 1368 | 1 => 97765 | 2 => 940887 | 3 => 4442434 | 4 => 14494106 | 5 => 37687603 | 6 => 84034625 | _ => 0
    | 16 => match n with | 0 => 1898 | 1 => 112597 | 2 => 1029696 | 3 => 4746795 | 4 => 15273494 | 5 => 39355393 | 6 => 87194092 | _ => 0
    | 17 => match n with | 0 => 2581 | 1 => 129177 | 2 => 1125088 | 3 => 5067614 | 4 => 16086055 | 5 => 41081711 | 6 => 90447882 | _ => 0
    | 18 => match n with | 0 => 3446 | 1 => 147652 | 2 => 1227418 | 3 => 5405544 | 4 => 16932830 | 5 => 42868076 | 6 => 93798082 | _ => 0
    | 19 => match n with | 0 => 4529 | 1 => 168183 | 2 => 1337062 | 3 => 5761266 | 4 => 17814895 | 5 => 44716049 | 6 => 97246828 | _ => 0
    | _ => 0

private theorem tabTail1x2N_eq (n i : ℕ) : (tabTail1x2N n i, 0) = toneAt 5 n [[(0, 0), (5867, 0), (155732, 0), (396802, 0), (155732, 0), (5867, 0)], [(0, 0), (7504, 0), (171059, 0), (395899, 0), (141009, 0), (4529, 0)], [(0, 0), (9486, 0), (186896, 0), (393196, 0), (126976, 0), (3446, 0)], [(0, 0), (11866, 0), (203121, 0), (388741, 0), (113691, 0), (2581, 0)], [(1, 0), (14694, 0), (219614, 0), (382584, 0), (101209, 0), (1898, 0)], [(4, 0), (18027, 0), (236227, 0), (374817, 0), (89557, 0), (1368, 0)], [(11, 0), (21919, 0), (252814, 0), (365534, 0), (78759, 0), (963, 0)], [(26, 0), (26421, 0), (269221, 0), (354851, 0), (68821, 0), (660, 0)], [(53, 0), (31586, 0), (285286, 0), (342896, 0), (59741, 0), (438, 0)], [(99, 0), (37459, 0), (300849, 0), (329809, 0), (51504, 0), (280, 0)], [(171, 0), (44087, 0), (315742, 0), (315742, 0), (44087, 0), (171, 0)], [(280, 0), (51504, 0), (329809, 0), (300849, 0), (37459, 0), (99, 0)], [(438, 0), (59741, 0), (342896, 0), (285286, 0), (31586, 0), (53, 0)], [(660, 0), (68821, 0), (354851, 0), (269221, 0), (26421, 0), (26, 0)], [(963, 0), (78759, 0), (365534, 0), (252814, 0), (21919, 0), (11, 0)], [(1368, 0), (89557, 0), (374817, 0), (236227, 0), (18027, 0), (4, 0)], [(1898, 0), (101209, 0), (382584, 0), (219614, 0), (14694, 0), (1, 0)], [(2581, 0), (113691, 0), (388741, 0), (203121, 0), (11866, 0)], [(3446, 0), (126976, 0), (393196, 0), (186896, 0), (9486, 0)], [(4529, 0), (141009, 0), (395899, 0), (171059, 0), (7504, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail1x2N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 5867 155732 396802 155732 5867 0 40 3 302388807 216031201 61731600 8819600 630000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 7504 171059 395899 141009 4529 0 20 6 626691618 444541649 126128025 17892100 1269000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 9486 186896 393196 126976 3446 0 40 3 324618126 228644638 64415460 9073400 639000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 11866 203121 388741 113691 2581 0 20 6 672425082 470309111 131572155 18403300 1287000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 14694 219614 382584 101209 1898 0 40 3 348135882 241802497 67176000 9330800 648000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 18027 236227 374817 89557 1368 0 20 6 720790248 497180807 137170725 18921700 1305000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 11 21919 252814 365534 78759 963 0 40 3 372997287 255520222 70014300 9591800 657000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 26 26421 269221 354851 68821 660 0 20 6 771899088 525187841 142925895 19447300 1323000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 53 31586 285286 342896 59741 438 0 40 3 399259110 269813473 72931440 9856400 666000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 99 37459 300849 329809 51504 280 0 20 6 825866712 554361749 148839825 19980100 1341000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 171 44087 315742 315742 44087 171 0 40 3 426979695 284698126 75928500 10124600 675000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 280 51504 329809 300849 37459 99 0 20 6 882811398 584734499 154914675 20520100 1359000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 438 59741 342896 285286 31586 53 0 40 3 456218985 300190273 79006560 10396400 684000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 660 68821 354851 269221 26421 26 0 20 6 942854652 616338491 161152605 21067300 1377000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 963 78759 365534 252814 21919 11 0 40 3 487038543 316306222 82166700 10671800 693000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1368 89557 374817 236227 18027 4 0 20 6 1006121232 649206557 167555775 21621700 1395000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1898 101209 382584 219614 14694 1 0 40 3 519501573 333062497 85410000 10950800 702000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2581 113691 388741 203121 11866 0 0 20 6 1072739208 683371961 174126345 22183300 1413000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 3446 126976 393196 186896 9486 0 0 40 3 553672944 350475838 88737540 11233400 711000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4529 141009 395899 171059 7504 0 0 20 6 1142839992 718868399 180866475 22752100 1431000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail1x3N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 542687292 (Nat.mul (Nat.add 396197171 (Nat.mul (Nat.add 115694445 (Nat.mul (Nat.add 16891300 (Nat.mul (Nat.add 1233000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 281394246 (Nat.mul (Nat.add 203946958 (Nat.mul (Nat.add 59123340 (Nat.mul (Nat.add 8569400 (Nat.mul (Nat.add 621000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 583480968 (Nat.mul (Nat.add 419847749 (Nat.mul (Nat.add 120836175 (Nat.mul (Nat.add 17388100 (Nat.mul (Nat.add 1251000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 302388807 (Nat.mul (Nat.add 216031201 (Nat.mul (Nat.add 61731600 (Nat.mul (Nat.add 8819600 (Nat.mul (Nat.add 630000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 626691618 (Nat.mul (Nat.add 444541649 (Nat.mul (Nat.add 126128025 (Nat.mul (Nat.add 17892100 (Nat.mul (Nat.add 1269000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 324618126 (Nat.mul (Nat.add 228644638 (Nat.mul (Nat.add 64415460 (Nat.mul (Nat.add 9073400 (Nat.mul (Nat.add 639000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 672425082 (Nat.mul (Nat.add 470309111 (Nat.mul (Nat.add 131572155 (Nat.mul (Nat.add 18403300 (Nat.mul (Nat.add 1287000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 348135882 (Nat.mul (Nat.add 241802497 (Nat.mul (Nat.add 67176000 (Nat.mul (Nat.add 9330800 (Nat.mul (Nat.add 648000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 720790248 (Nat.mul (Nat.add 497180807 (Nat.mul (Nat.add 137170725 (Nat.mul (Nat.add 18921700 (Nat.mul (Nat.add 1305000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 372997287 (Nat.mul (Nat.add 255520222 (Nat.mul (Nat.add 70014300 (Nat.mul (Nat.add 9591800 (Nat.mul (Nat.add 657000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 10 => Nat.div (Nat.add 771899088 (Nat.mul (Nat.add 525187841 (Nat.mul (Nat.add 142925895 (Nat.mul (Nat.add 19447300 (Nat.mul (Nat.add 1323000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 11 => Nat.div (Nat.add 399259110 (Nat.mul (Nat.add 269813473 (Nat.mul (Nat.add 72931440 (Nat.mul (Nat.add 9856400 (Nat.mul (Nat.add 666000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 12 => Nat.div (Nat.add 825866712 (Nat.mul (Nat.add 554361749 (Nat.mul (Nat.add 148839825 (Nat.mul (Nat.add 19980100 (Nat.mul (Nat.add 1341000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 13 => Nat.div (Nat.add 426979695 (Nat.mul (Nat.add 284698126 (Nat.mul (Nat.add 75928500 (Nat.mul (Nat.add 10124600 (Nat.mul (Nat.add 675000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 14 => Nat.div (Nat.add 882811398 (Nat.mul (Nat.add 584734499 (Nat.mul (Nat.add 154914675 (Nat.mul (Nat.add 20520100 (Nat.mul (Nat.add 1359000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 15 => Nat.div (Nat.add 456218985 (Nat.mul (Nat.add 300190273 (Nat.mul (Nat.add 79006560 (Nat.mul (Nat.add 10396400 (Nat.mul (Nat.add 684000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 16 => Nat.div (Nat.add 942854652 (Nat.mul (Nat.add 616338491 (Nat.mul (Nat.add 161152605 (Nat.mul (Nat.add 21067300 (Nat.mul (Nat.add 1377000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 17 => Nat.div (Nat.add 487038543 (Nat.mul (Nat.add 316306222 (Nat.mul (Nat.add 82166700 (Nat.mul (Nat.add 10671800 (Nat.mul (Nat.add 693000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 18 => Nat.div (Nat.add 1006121232 (Nat.mul (Nat.add 649206557 (Nat.mul (Nat.add 167555775 (Nat.mul (Nat.add 21621700 (Nat.mul (Nat.add 1395000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 19 => Nat.div (Nat.add 519501573 (Nat.mul (Nat.add 333062497 (Nat.mul (Nat.add 85410000 (Nat.mul (Nat.add 10950800 (Nat.mul (Nat.add 702000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 2581 | 2 => 129177 | 3 => 1125088 | 4 => 5067614 | 5 => 16086055 | 6 => 41081711 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 3446 | 2 => 147652 | 3 => 1227418 | 4 => 5405544 | 5 => 16932830 | 6 => 42868076 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 4529 | 2 => 168183 | 3 => 1337062 | 4 => 5761266 | 5 => 17814895 | 6 => 44716049 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 5867 | 2 => 190934 | 3 => 1454401 | 4 => 6135468 | 5 => 18733335 | 6 => 46627202 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 7504 | 2 => 216083 | 3 => 1579837 | 4 => 6528866 | 5 => 19689270 | 6 => 48603149 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 9486 | 2 => 243812 | 3 => 1713778 | 4 => 6942184 | 5 => 20683830 | 6 => 50645516 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 11866 | 2 => 274317 | 3 => 1856653 | 4 => 7376174 | 5 => 21718180 | 6 => 52755971 | _ => 0
    | 7 => match n with | 0 => 1 | 1 => 14700 | 2 => 307799 | 3 => 2008898 | 4 => 7831597 | 5 => 22793496 | 6 => 54936195 | _ => 0
    | 8 => match n with | 0 => 4 | 1 => 18051 | 2 => 344473 | 3 => 2170970 | 4 => 8309242 | 5 => 23910989 | 6 => 57187911 | _ => 0
    | 9 => match n with | 0 => 11 | 1 => 21985 | 2 => 384559 | 3 => 2343333 | 4 => 8809907 | 5 => 25071881 | 6 => 59512855 | _ => 0
    | 10 => match n with | 0 => 26 | 1 => 26577 | 2 => 428293 | 3 => 2526474 | 4 => 9334420 | 5 => 26277431 | 6 => 61912807 | _ => 0
    | 11 => match n with | 0 => 53 | 1 => 31904 | 2 => 475915 | 3 => 2720886 | 4 => 9883617 | 5 => 27528908 | 6 => 64389559 | _ => 0
    | 12 => match n with | 0 => 99 | 1 => 38053 | 2 => 527682 | 3 => 2927086 | 4 => 10458365 | 5 => 28827619 | 6 => 66944948 | _ => 0
    | 13 => match n with | 0 => 171 | 1 => 45113 | 2 => 583855 | 3 => 3145597 | 4 => 11059539 | 5 => 30174881 | 6 => 69580823 | _ => 0
    | 14 => match n with | 0 => 280 | 1 => 53184 | 2 => 644713 | 3 => 3376967 | 4 => 11688046 | 5 => 31572050 | 6 => 72299079 | _ => 0
    | 15 => match n with | 0 => 438 | 1 => 62369 | 2 => 710540 | 3 => 3621751 | 4 => 12344802 | 5 => 33020493 | 6 => 75101624 | _ => 0
    | 16 => match n with | 0 => 660 | 1 => 72781 | 2 => 781637 | 3 => 3880528 | 4 => 13030754 | 5 => 34521615 | 6 => 77990411 | _ => 0
    | 17 => match n with | 0 => 963 | 1 => 84537 | 2 => 858311 | 3 => 4153885 | 4 => 13746859 | 5 => 36076833 | 6 => 80967407 | _ => 0
    | 18 => match n with | 0 => 1368 | 1 => 97765 | 2 => 940887 | 3 => 4442434 | 4 => 14494106 | 5 => 37687603 | 6 => 84034625 | _ => 0
    | 19 => match n with | 0 => 1898 | 1 => 112597 | 2 => 1029696 | 3 => 4746795 | 4 => 15273494 | 5 => 39355393 | 6 => 87194092 | _ => 0
    | _ => 0

private theorem tabTail1x3N_eq (n i : ℕ) : (0, tabTail1x3N n i) = toneAt 5 n [[(0, 0), (0, 2581), (0, 113691), (0, 388741), (0, 203121), (0, 11866)], [(0, 0), (0, 3446), (0, 126976), (0, 393196), (0, 186896), (0, 9486)], [(0, 0), (0, 4529), (0, 141009), (0, 395899), (0, 171059), (0, 7504)], [(0, 0), (0, 5867), (0, 155732), (0, 396802), (0, 155732), (0, 5867)], [(0, 0), (0, 7504), (0, 171059), (0, 395899), (0, 141009), (0, 4529)], [(0, 0), (0, 9486), (0, 186896), (0, 393196), (0, 126976), (0, 3446)], [(0, 0), (0, 11866), (0, 203121), (0, 388741), (0, 113691), (0, 2581)], [(0, 1), (0, 14694), (0, 219614), (0, 382584), (0, 101209), (0, 1898)], [(0, 4), (0, 18027), (0, 236227), (0, 374817), (0, 89557), (0, 1368)], [(0, 11), (0, 21919), (0, 252814), (0, 365534), (0, 78759), (0, 963)], [(0, 26), (0, 26421), (0, 269221), (0, 354851), (0, 68821), (0, 660)], [(0, 53), (0, 31586), (0, 285286), (0, 342896), (0, 59741), (0, 438)], [(0, 99), (0, 37459), (0, 300849), (0, 329809), (0, 51504), (0, 280)], [(0, 171), (0, 44087), (0, 315742), (0, 315742), (0, 44087), (0, 171)], [(0, 280), (0, 51504), (0, 329809), (0, 300849), (0, 37459), (0, 99)], [(0, 438), (0, 59741), (0, 342896), (0, 285286), (0, 31586), (0, 53)], [(0, 660), (0, 68821), (0, 354851), (0, 269221), (0, 26421), (0, 26)], [(0, 963), (0, 78759), (0, 365534), (0, 252814), (0, 21919), (0, 11)], [(0, 1368), (0, 89557), (0, 374817), (0, 236227), (0, 18027), (0, 4)], [(0, 1898), (0, 101209), (0, 382584), (0, 219614), (0, 14694), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail1x3N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 2581 113691 388741 203121 11866 0 20 6 542687292 396197171 115694445 16891300 1233000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 3446 126976 393196 186896 9486 0 40 3 281394246 203946958 59123340 8569400 621000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4529 141009 395899 171059 7504 0 20 6 583480968 419847749 120836175 17388100 1251000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 5867 155732 396802 155732 5867 0 40 3 302388807 216031201 61731600 8819600 630000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 7504 171059 395899 141009 4529 0 20 6 626691618 444541649 126128025 17892100 1269000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 9486 186896 393196 126976 3446 0 40 3 324618126 228644638 64415460 9073400 639000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 11866 203121 388741 113691 2581 0 20 6 672425082 470309111 131572155 18403300 1287000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 14694 219614 382584 101209 1898 0 40 3 348135882 241802497 67176000 9330800 648000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 4 18027 236227 374817 89557 1368 0 20 6 720790248 497180807 137170725 18921700 1305000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 11 21919 252814 365534 78759 963 0 40 3 372997287 255520222 70014300 9591800 657000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 26 26421 269221 354851 68821 660 0 20 6 771899088 525187841 142925895 19447300 1323000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 53 31586 285286 342896 59741 438 0 40 3 399259110 269813473 72931440 9856400 666000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 99 37459 300849 329809 51504 280 0 20 6 825866712 554361749 148839825 19980100 1341000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 171 44087 315742 315742 44087 171 0 40 3 426979695 284698126 75928500 10124600 675000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 280 51504 329809 300849 37459 99 0 20 6 882811398 584734499 154914675 20520100 1359000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 438 59741 342896 285286 31586 53 0 40 3 456218985 300190273 79006560 10396400 684000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 660 68821 354851 269221 26421 26 0 20 6 942854652 616338491 161152605 21067300 1377000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 963 78759 365534 252814 21919 11 0 40 3 487038543 316306222 82166700 10671800 693000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1368 89557 374817 236227 18027 4 0 20 6 1006121232 649206557 167555775 21621700 1395000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1898 101209 382584 219614 14694 1 0 40 3 519501573 333062497 85410000 10950800 702000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail1x4N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 25462452 (Nat.mul (Nat.add 19235769 (Nat.mul (Nat.add 5811275 (Nat.mul (Nat.add 877600 (Nat.mul (Nat.add 66250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 13722513 (Nat.mul (Nat.add 10212309 (Nat.mul (Nat.add 3039275 (Nat.mul (Nat.add 452150 (Nat.mul (Nat.add 33625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 29549184 (Nat.mul (Nat.add 21667727 (Nat.mul (Nat.add 6353895 (Nat.mul (Nat.add 931400 (Nat.mul (Nat.add 68250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 15890217 (Nat.mul (Nat.add 11483361 (Nat.mul (Nat.add 3318715 (Nat.mul (Nat.add 479450 (Nat.mul (Nat.add 34625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 34144446 (Nat.mul (Nat.add 24323253 (Nat.mul (Nat.add 6929275 (Nat.mul (Nat.add 986800 (Nat.mul (Nat.add 70250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 18323529 (Nat.mul (Nat.add 12869497 (Nat.mul (Nat.add 3614775 (Nat.mul (Nat.add 507550 (Nat.mul (Nat.add 35625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 39294276 (Nat.mul (Nat.add 27215643 (Nat.mul (Nat.add 7538375 (Nat.mul (Nat.add 1043800 (Nat.mul (Nat.add 72250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 21046137 (Nat.mul (Nat.add 14377461 (Nat.mul (Nat.add 3927935 (Nat.mul (Nat.add 536450 (Nat.mul (Nat.add 36625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 45047406 (Nat.mul (Nat.add 30358577 (Nat.mul (Nat.add 8182155 (Nat.mul (Nat.add 1102400 (Nat.mul (Nat.add 74250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 24083097 (Nat.mul (Nat.add 16014189 (Nat.mul (Nat.add 4258675 (Nat.mul (Nat.add 566150 (Nat.mul (Nat.add 37625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 23 | 2 => 3622 | 3 => 40896 | 4 => 206945 | 5 => 701869 | 6 => 1870768 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 53 | 2 => 4906 | 3 => 49359 | 4 => 237212 | 5 => 781265 | 6 => 2043318 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 107 | 2 => 6529 | 3 => 59166 | 4 => 270918 | 5 => 867685 | 6 => 2228367 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 197 | 2 => 8554 | 3 => 70471 | 4 => 308348 | 5 => 961585 | 6 => 2426582 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 338 | 2 => 11051 | 3 => 83439 | 4 => 349802 | 5 => 1063440 | 6 => 2638653 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 549 | 2 => 14098 | 3 => 98247 | 4 => 395596 | 5 => 1173745 | 6 => 2865294 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 853 | 2 => 17781 | 3 => 115084 | 4 => 446062 | 5 => 1293015 | 6 => 3107243 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 1277 | 2 => 22194 | 3 => 134151 | 4 => 501548 | 5 => 1421785 | 6 => 3365262 | _ => 0
    | 8 => match n with | 0 => 2 | 1 => 1854 | 2 => 27441 | 3 => 155663 | 4 => 562420 | 5 => 1560612 | 6 => 3640139 | _ => 0
    | 9 => match n with | 0 => 8 | 1 => 2621 | 2 => 33634 | 3 => 179847 | 4 => 629060 | 5 => 1710073 | 6 => 3932686 | _ => 0
    | _ => 0

private theorem tabTail1x4N_eq (n i : ℕ) : (tabTail1x4N n i, 0) = toneAt 5 n [[(0, 0), (23, 0), (3484, 0), (19509, 0), (15439, 0), (1544, 0), (1, 0)], [(0, 0), (53, 0), (4588, 0), (20718, 0), (13588, 0), (1053, 0)], [(0, 0), (107, 0), (5887, 0), (21597, 0), (11717, 0), (692, 0)], [(0, 0), (197, 0), (7372, 0), (22102, 0), (9892, 0), (437, 0)], [(0, 0), (338, 0), (9023, 0), (22203, 0), (8173, 0), (263, 0)], [(0, 0), (549, 0), (10804, 0), (21894, 0), (6604, 0), (149, 0)], [(0, 0), (853, 0), (12663, 0), (21193, 0), (5213, 0), (78, 0)], [(0, 0), (1277, 0), (14532, 0), (20142, 0), (4012, 0), (37, 0)], [(2, 0), (1842, 0), (16347, 0), (18787, 0), (3007, 0), (15, 0)], [(8, 0), (2573, 0), (18028, 0), (17198, 0), (2188, 0), (5, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail1x4N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 23 3484 19509 15439 1544 1 20 6 25462452 19235769 5811275 877600 66250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 53 4588 20718 13588 1053 0 40 3 13722513 10212309 3039275 452150 33625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 107 5887 21597 11717 692 0 20 6 29549184 21667727 6353895 931400 68250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 197 7372 22102 9892 437 0 40 3 15890217 11483361 3318715 479450 34625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 338 9023 22203 8173 263 0 20 6 34144446 24323253 6929275 986800 70250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 549 10804 21894 6604 149 0 40 3 18323529 12869497 3614775 507550 35625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 853 12663 21193 5213 78 0 20 6 39294276 27215643 7538375 1043800 72250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 1277 14532 20142 4012 37 0 40 3 21046137 14377461 3927935 536450 36625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2 1842 16347 18787 3007 15 0 20 6 45047406 30358577 8182155 1102400 74250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 8 2573 18028 17198 2188 5 0 40 3 24083097 16014189 4258675 566150 37625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail1x5N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 77220 (Nat.mul (Nat.add 71394 (Nat.mul (Nat.add 26290 (Nat.mul (Nat.add 4820 (Nat.mul (Nat.add 440 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 1 => Nat.div (Nat.add 193590 (Nat.mul (Nat.add 170943 (Nat.mul (Nat.add 60145 (Nat.mul (Nat.add 10540 (Nat.mul (Nat.add 920 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 2 => Nat.div (Nat.add 120120 (Nat.mul (Nat.add 101524 (Nat.mul (Nat.add 34200 (Nat.mul (Nat.add 5740 (Nat.mul (Nat.add 480 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 3 => Nat.div (Nat.add 295470 (Nat.mul (Nat.add 239463 (Nat.mul (Nat.add 77375 (Nat.mul (Nat.add 12460 (Nat.mul (Nat.add 1000 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 84 | 5 => 504 | 6 => 1848 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 11 | 4 => 141 | 5 => 722 | 6 => 2438 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 24 | 4 => 224 | 5 => 1008 | 6 => 3168 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 47 | 4 => 342 | 5 => 1378 | 6 => 4063 | _ => 0
    | _ => 0

private theorem tabTail1x5N_eq (n i : ℕ) : (0, tabTail1x5N n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 4), (0, 60), (0, 60), (0, 4)], [(0, 0), (0, 0), (0, 0), (0, 11), (0, 75), (0, 41), (0, 1)], [(0, 0), (0, 0), (0, 0), (0, 24), (0, 80), (0, 24)], [(0, 0), (0, 0), (0, 1), (0, 41), (0, 75), (0, 11)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail1x5N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 4 60 60 4 8 15 77220 71394 26290 4820 440 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 11 75 41 1 4 30 193590 170943 60145 10540 920 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 24 80 24 0 8 15 120120 101524 34200 5740 480 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 1 41 75 11 0 4 30 295470 239463 77375 12460 1000 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalTail1 (n m : ℕ) : Note :=
  let p0 := tabTail1x0N (Nat.div m 4) (Nat.mod m 4)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (p0, 0)
  | true =>
    let d1 := Nat.sub m (Nat.mul 3 n)
    let n1 := tabTail1x1N (Nat.div d1 10) (Nat.mod d1 10)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (p0, n1)
    | true =>
      let d2 := Nat.sub m (Nat.mul 4 n)
      let p2 := tabTail1x2N (Nat.div d2 20) (Nat.mod d2 20)
      match Nat.ble (Nat.mul 8 n) m with
      | false => (Nat.add p0 p2, n1)
      | true =>
        let d3 := Nat.sub m (Nat.mul 8 n)
        let n3 := tabTail1x3N (Nat.div d3 20) (Nat.mod d3 20)
        match Nat.ble (Nat.mul 9 n) m with
        | false => (Nat.add p0 p2, Nat.add n1 n3)
        | true =>
          let d4 := Nat.sub m (Nat.mul 9 n)
          let p4 := tabTail1x4N (Nat.div d4 10) (Nat.mod d4 10)
          match Nat.ble (Nat.mul 12 n) m with
          | false => (Nat.add (Nat.add p0 p2) p4, Nat.add n1 n3)
          | true =>
            let d5 := Nat.sub m (Nat.mul 12 n)
            let n5 := tabTail1x5N (Nat.div d5 4) (Nat.mod d5 4)
            (Nat.add (Nat.add p0 p2) p4, Nat.add (Nat.add n1 n3) n5)

theorem evalTail1_eq (n m : ℕ) : evalTail1 n m = applyChannels n m tailLane1 := by
  have h0 := tabTail1x0N_eq (m / 4) (m % 4)
  have h1 := tabTail1x1N_eq ((m - 3 * n) / 10) ((m - 3 * n) % 10)
  have h2 := tabTail1x2N_eq ((m - 4 * n) / 20) ((m - 4 * n) % 20)
  have h3 := tabTail1x3N_eq ((m - 8 * n) / 20) ((m - 8 * n) % 20)
  have h4 := tabTail1x4N_eq ((m - 9 * n) / 10) ((m - 9 * n) % 10)
  have h5 := tabTail1x5N_eq ((m - 12 * n) / 4) ((m - 12 * n) % 4)
  dsimp only [evalTail1, applyChannels, tailLane1, Channel.calcAt, chooseFast]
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

private def tabTail2x0N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 876120 (Nat.mul (Nat.add 570003 (Nat.mul (Nat.add 148025 (Nat.mul (Nat.add 19180 (Nat.mul (Nat.add 1240 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 1 => Nat.div (Nat.add 514080 (Nat.mul (Nat.add 323844 (Nat.mul (Nat.add 81440 (Nat.mul (Nat.add 10220 (Nat.mul (Nat.add 640 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 2 => Nat.div (Nat.add 1200600 (Nat.mul (Nat.add 733043 (Nat.mul (Nat.add 178695 (Nat.mul (Nat.add 21740 (Nat.mul (Nat.add 1320 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 3 => Nat.div (Nat.add 697680 (Nat.mul (Nat.add 413274 (Nat.mul (Nat.add 97750 (Nat.mul (Nat.add 11540 (Nat.mul (Nat.add 680 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 11 | 2 => 141 | 3 => 722 | 4 => 2438 | 5 => 6453 | 6 => 14539 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 24 | 2 => 224 | 3 => 1008 | 4 => 3168 | 5 => 8008 | 6 => 17472 | _ => 0
    | 2 => match n with | 0 => 1 | 1 => 47 | 2 => 342 | 3 => 1378 | 4 => 4063 | 5 => 9849 | 6 => 20860 | _ => 0
    | 3 => match n with | 0 => 4 | 1 => 84 | 2 => 504 | 3 => 1848 | 4 => 5148 | 5 => 12012 | 6 => 24752 | _ => 0
    | _ => 0

private theorem tabTail2x0N_eq (n i : ℕ) : (tabTail2x0N n i, 0) = toneAt 5 n [[(0, 0), (11, 0), (75, 0), (41, 0), (1, 0)], [(0, 0), (24, 0), (80, 0), (24, 0)], [(1, 0), (41, 0), (75, 0), (11, 0)], [(4, 0), (60, 0), (60, 0), (4, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail2x0N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext (rf_u5 0 11 75 41 1 0 0 4 30 876120 570003 148025 19180 1240 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 24 80 24 0 0 0 8 15 514080 323844 81440 10220 640 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 41 75 11 0 0 0 4 30 1200600 733043 178695 21740 1320 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 4 60 60 4 0 0 0 8 15 697680 413274 97750 11540 680 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail2x1N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 34144446 (Nat.mul (Nat.add 24323253 (Nat.mul (Nat.add 6929275 (Nat.mul (Nat.add 986800 (Nat.mul (Nat.add 70250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 18323529 (Nat.mul (Nat.add 12869497 (Nat.mul (Nat.add 3614775 (Nat.mul (Nat.add 507550 (Nat.mul (Nat.add 35625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 39294276 (Nat.mul (Nat.add 27215643 (Nat.mul (Nat.add 7538375 (Nat.mul (Nat.add 1043800 (Nat.mul (Nat.add 72250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 21046137 (Nat.mul (Nat.add 14377461 (Nat.mul (Nat.add 3927935 (Nat.mul (Nat.add 536450 (Nat.mul (Nat.add 36625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 45047406 (Nat.mul (Nat.add 30358577 (Nat.mul (Nat.add 8182155 (Nat.mul (Nat.add 1102400 (Nat.mul (Nat.add 74250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 24083097 (Nat.mul (Nat.add 16014189 (Nat.mul (Nat.add 4258675 (Nat.mul (Nat.add 566150 (Nat.mul (Nat.add 37625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 51455346 (Nat.mul (Nat.add 33766119 (Nat.mul (Nat.add 8861575 (Nat.mul (Nat.add 1162600 (Nat.mul (Nat.add 76250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 27460872 (Nat.mul (Nat.add 17786809 (Nat.mul (Nat.add 4607475 (Nat.mul (Nat.add 596650 (Nat.mul (Nat.add 38625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 58572456 (Nat.mul (Nat.add 37452717 (Nat.mul (Nat.add 9577595 (Nat.mul (Nat.add 1224400 (Nat.mul (Nat.add 78250 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 31207368 (Nat.mul (Nat.add 19702641 (Nat.mul (Nat.add 4974815 (Nat.mul (Nat.add 627950 (Nat.mul (Nat.add 39625 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 338 | 2 => 11051 | 3 => 83439 | 4 => 349802 | 5 => 1063440 | 6 => 2638653 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 549 | 2 => 14098 | 3 => 98247 | 4 => 395596 | 5 => 1173745 | 6 => 2865294 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 853 | 2 => 17781 | 3 => 115084 | 4 => 446062 | 5 => 1293015 | 6 => 3107243 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 1277 | 2 => 22194 | 3 => 134151 | 4 => 501548 | 5 => 1421785 | 6 => 3365262 | _ => 0
    | 4 => match n with | 0 => 2 | 1 => 1854 | 2 => 27441 | 3 => 155663 | 4 => 562420 | 5 => 1560612 | 6 => 3640139 | _ => 0
    | 5 => match n with | 0 => 8 | 1 => 2621 | 2 => 33634 | 3 => 179847 | 4 => 629060 | 5 => 1710073 | 6 => 3932686 | _ => 0
    | 6 => match n with | 0 => 23 | 1 => 3622 | 2 => 40896 | 3 => 206945 | 4 => 701869 | 5 => 1870768 | 6 => 4243742 | _ => 0
    | 7 => match n with | 0 => 53 | 1 => 4906 | 2 => 49359 | 3 => 237212 | 4 => 781265 | 5 => 2043318 | 6 => 4574171 | _ => 0
    | 8 => match n with | 0 => 107 | 1 => 6529 | 2 => 59166 | 3 => 270918 | 4 => 867685 | 5 => 2228367 | 6 => 4924864 | _ => 0
    | 9 => match n with | 0 => 197 | 1 => 8554 | 2 => 70471 | 3 => 308348 | 4 => 961585 | 5 => 2426582 | 6 => 5296739 | _ => 0
    | _ => 0

private theorem tabTail2x1N_eq (n i : ℕ) : (0, tabTail2x1N n i) = toneAt 5 n [[(0, 0), (0, 338), (0, 9023), (0, 22203), (0, 8173), (0, 263)], [(0, 0), (0, 549), (0, 10804), (0, 21894), (0, 6604), (0, 149)], [(0, 0), (0, 853), (0, 12663), (0, 21193), (0, 5213), (0, 78)], [(0, 0), (0, 1277), (0, 14532), (0, 20142), (0, 4012), (0, 37)], [(0, 2), (0, 1842), (0, 16347), (0, 18787), (0, 3007), (0, 15)], [(0, 8), (0, 2573), (0, 18028), (0, 17198), (0, 2188), (0, 5)], [(0, 23), (0, 3484), (0, 19509), (0, 15439), (0, 1544), (0, 1)], [(0, 53), (0, 4588), (0, 20718), (0, 13588), (0, 1053)], [(0, 107), (0, 5887), (0, 21597), (0, 11717), (0, 692)], [(0, 197), (0, 7372), (0, 22102), (0, 9892), (0, 437)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail2x1N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 338 9023 22203 8173 263 0 20 6 34144446 24323253 6929275 986800 70250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 549 10804 21894 6604 149 0 40 3 18323529 12869497 3614775 507550 35625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 853 12663 21193 5213 78 0 20 6 39294276 27215643 7538375 1043800 72250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 1277 14532 20142 4012 37 0 40 3 21046137 14377461 3927935 536450 36625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 2 1842 16347 18787 3007 15 0 20 6 45047406 30358577 8182155 1102400 74250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 8 2573 18028 17198 2188 5 0 40 3 24083097 16014189 4258675 566150 37625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 23 3484 19509 15439 1544 1 0 20 6 51455346 33766119 8861575 1162600 76250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 53 4588 20718 13588 1053 0 0 40 3 27460872 17786809 4607475 596650 38625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 107 5887 21597 11717 692 0 0 20 6 58572456 37452717 9577595 1224400 78250 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 197 7372 22102 9892 437 0 0 40 3 31207368 19702641 4974815 627950 39625 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail2x2N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 295254414 (Nat.mul (Nat.add 211944602 (Nat.mul (Nat.add 60853800 (Nat.mul (Nat.add 8735800 (Nat.mul (Nat.add 627000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 612009762 (Nat.mul (Nat.add 436191631 (Nat.mul (Nat.add 124347195 (Nat.mul (Nat.add 17723300 (Nat.mul (Nat.add 1263000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 317066211 (Nat.mul (Nat.add 224379953 (Nat.mul (Nat.add 63512340 (Nat.mul (Nat.add 8988400 (Nat.mul (Nat.add 636000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 656890248 (Nat.mul (Nat.add 461597839 (Nat.mul (Nat.add 129740325 (Nat.mul (Nat.add 18232100 (Nat.mul (Nat.add 1281000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 340148382 (Nat.mul (Nat.add 237354626 (Nat.mul (Nat.add 66247200 (Nat.mul (Nat.add 9244600 (Nat.mul (Nat.add 645000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 704365794 (Nat.mul (Nat.add 488098009 (Nat.mul (Nat.add 135287175 (Nat.mul (Nat.add 18748100 (Nat.mul (Nat.add 1299000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 364555626 (Nat.mul (Nat.add 250883993 (Nat.mul (Nat.add 69059460 (Nat.mul (Nat.add 9504400 (Nat.mul (Nat.add 654000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 754547346 (Nat.mul (Nat.add 515723101 (Nat.mul (Nat.add 140989905 (Nat.mul (Nat.add 19271300 (Nat.mul (Nat.add 1317000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 390344190 (Nat.mul (Nat.add 264983642 (Nat.mul (Nat.add 71950200 (Nat.mul (Nat.add 9767800 (Nat.mul (Nat.add 663000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 807548958 (Nat.mul (Nat.add 544504507 (Nat.mul (Nat.add 146850675 (Nat.mul (Nat.add 19801700 (Nat.mul (Nat.add 1335000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 10 => Nat.div (Nat.add 417571890 (Nat.mul (Nat.add 279669377 (Nat.mul (Nat.add 74920500 (Nat.mul (Nat.add 10034800 (Nat.mul (Nat.add 672000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 11 => Nat.div (Nat.add 863487852 (Nat.mul (Nat.add 574474051 (Nat.mul (Nat.add 152871645 (Nat.mul (Nat.add 20339300 (Nat.mul (Nat.add 1353000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 12 => Nat.div (Nat.add 446298135 (Nat.mul (Nat.add 294957218 (Nat.mul (Nat.add 77971440 (Nat.mul (Nat.add 10305400 (Nat.mul (Nat.add 681000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 13 => Nat.div (Nat.add 922484448 (Nat.mul (Nat.add 605663989 (Nat.mul (Nat.add 159054975 (Nat.mul (Nat.add 20884100 (Nat.mul (Nat.add 1371000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 14 => Nat.div (Nat.add 476583945 (Nat.mul (Nat.add 310863401 (Nat.mul (Nat.add 81104100 (Nat.mul (Nat.add 10579600 (Nat.mul (Nat.add 690000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 15 => Nat.div (Nat.add 984662418 (Nat.mul (Nat.add 638107009 (Nat.mul (Nat.add 165402825 (Nat.mul (Nat.add 21436100 (Nat.mul (Nat.add 1389000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 16 => Nat.div (Nat.add 508491975 (Nat.mul (Nat.add 327404378 (Nat.mul (Nat.add 84319560 (Nat.mul (Nat.add 10857400 (Nat.mul (Nat.add 699000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 17 => Nat.div (Nat.add 1050148722 (Nat.mul (Nat.add 671836231 (Nat.mul (Nat.add 171917355 (Nat.mul (Nat.add 21995300 (Nat.mul (Nat.add 1407000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 18 => Nat.div (Nat.add 542086536 (Nat.mul (Nat.add 344596817 (Nat.mul (Nat.add 87618900 (Nat.mul (Nat.add 11138800 (Nat.mul (Nat.add 708000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 19 => Nat.div (Nat.add 1119073656 (Nat.mul (Nat.add 706885207 (Nat.mul (Nat.add 178600725 (Nat.mul (Nat.add 22561700 (Nat.mul (Nat.add 1425000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 4934 | 2 => 175468 | 3 => 1375202 | 4 => 5883736 | 5 => 18116670 | 6 => 45345604 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 6366 | 2 => 198997 | 3 => 1495193 | 4 => 6264254 | 5 => 19047480 | 6 => 47278171 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 8111 | 2 => 224982 | 3 => 1623413 | 4 => 6664204 | 5 => 20016155 | 6 => 49276066 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 10219 | 2 => 253613 | 3 => 1760282 | 4 => 7084326 | 5 => 21023845 | 6 => 51340939 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 12742 | 2 => 285084 | 3 => 1906226 | 4 => 7525368 | 5 => 22071710 | 6 => 53474452 | _ => 0
    | 5 => match n with | 0 => 1 | 1 => 15740 | 2 => 319604 | 3 => 2061693 | 4 => 7988107 | 5 => 23160946 | 6 => 55678310 | _ => 0
    | 6 => match n with | 0 => 5 | 1 => 19276 | 2 => 357387 | 3 => 2227138 | 4 => 8473329 | 5 => 24292760 | 6 => 57954231 | _ => 0
    | 7 => match n with | 0 => 14 | 1 => 23420 | 2 => 398661 | 3 => 2403037 | 4 => 8981848 | 5 => 25468394 | 6 => 60303975 | _ => 0
    | 8 => match n with | 0 => 32 | 1 => 28246 | 2 => 443660 | 3 => 2589874 | 4 => 9514488 | 5 => 26689102 | 6 => 62729316 | _ => 0
    | 9 => match n with | 0 => 64 | 1 => 33836 | 2 => 492633 | 3 => 2788155 | 4 => 10072102 | 5 => 27956174 | 6 => 65232071 | _ => 0
    | 10 => match n with | 0 => 117 | 1 => 40276 | 2 => 545835 | 3 => 2998394 | 4 => 10655553 | 5 => 29270912 | 6 => 67814071 | _ => 0
    | 11 => match n with | 0 => 200 | 1 => 47661 | 2 => 603537 | 3 => 3221128 | 4 => 11265734 | 5 => 30634655 | 6 => 70477191 | _ => 0
    | 12 => match n with | 0 => 323 | 1 => 56089 | 2 => 666015 | 3 => 3456901 | 4 => 11903547 | 5 => 32048753 | 6 => 73223319 | _ => 0
    | 13 => match n with | 0 => 500 | 1 => 65669 | 2 => 733563 | 3 => 3706282 | 4 => 12569926 | 5 => 33514595 | 6 => 76054389 | _ => 0
    | 14 => match n with | 0 => 746 | 1 => 76513 | 2 => 806480 | 3 => 3969847 | 4 => 13265814 | 5 => 35033581 | 6 => 78972348 | _ => 0
    | 15 => match n with | 0 => 1080 | 1 => 88744 | 2 => 885083 | 3 => 4248197 | 4 => 13992186 | 5 => 36607150 | 6 => 81979189 | _ => 0
    | 16 => match n with | 0 => 1523 | 1 => 102489 | 2 => 969695 | 3 => 4541941 | 4 => 14750027 | 5 => 38236753 | 6 => 85076919 | _ => 0
    | 17 => match n with | 0 => 2100 | 1 => 117886 | 2 => 1060657 | 3 => 4851713 | 4 => 15540354 | 5 => 39923880 | 6 => 88267591 | _ => 0
    | 18 => match n with | 0 => 2839 | 1 => 135078 | 2 => 1158317 | 3 => 5178156 | 4 => 16364195 | 5 => 41670034 | 6 => 91553273 | _ => 0
    | 19 => match n with | 0 => 3772 | 1 => 154219 | 2 => 1263041 | 3 => 5521938 | 4 => 17222610 | 5 => 43476757 | 6 => 94936079 | _ => 0
    | _ => 0

private theorem tabTail2x2N_eq (n i : ℕ) : (tabTail2x2N n i, 0) = toneAt 5 n [[(0, 0), (4934, 0), (145864, 0), (396404, 0), (165864, 0), (6934, 0)], [(0, 0), (6366, 0), (160801, 0), (396701, 0), (150731, 0), (5401, 0)], [(0, 0), (8111, 0), (176316, 0), (395186, 0), (136236, 0), (4151, 0)], [(0, 0), (10219, 0), (192299, 0), (391889, 0), (122449, 0), (3144, 0)], [(0, 0), (12742, 0), (208632, 0), (386852, 0), (109432, 0), (2342, 0)], [(1, 0), (15734, 0), (225179, 0), (380149, 0), (97224, 0), (1713, 0)], [(5, 0), (19246, 0), (241806, 0), (371856, 0), (85861, 0), (1226, 0)], [(14, 0), (23336, 0), (258351, 0), (362091, 0), (75351, 0), (857, 0)], [(32, 0), (28054, 0), (274664, 0), (350964, 0), (65704, 0), (582, 0)], [(64, 0), (33452, 0), (290577, 0), (338617, 0), (56907, 0), (383, 0)], [(117, 0), (39574, 0), (305934, 0), (325184, 0), (48949, 0), (242, 0)], [(200, 0), (46461, 0), (320571, 0), (310821, 0), (41801, 0), (146, 0)], [(323, 0), (54151, 0), (334326, 0), (295686, 0), (35431, 0), (83, 0)], [(500, 0), (62669, 0), (347049, 0), (279939, 0), (29799, 0), (44, 0)], [(746, 0), (72037, 0), (358592, 0), (263742, 0), (24862, 0), (21, 0)], [(1080, 0), (82264, 0), (368819, 0), (247259, 0), (20569, 0), (9, 0)], [(1523, 0), (93351, 0), (377606, 0), (230646, 0), (16871, 0), (3, 0)], [(2100, 0), (105286, 0), (384841, 0), (214061, 0), (13711, 0), (1, 0)], [(2839, 0), (118044, 0), (390434, 0), (197644, 0), (11039, 0)], [(3772, 0), (131587, 0), (394307, 0), (181537, 0), (8797, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail2x2N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 4934 145864 396404 165864 6934 0 40 3 295254414 211944602 60853800 8735800 627000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 6366 160801 396701 150731 5401 0 20 6 612009762 436191631 124347195 17723300 1263000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 8111 176316 395186 136236 4151 0 40 3 317066211 224379953 63512340 8988400 636000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 10219 192299 391889 122449 3144 0 20 6 656890248 461597839 129740325 18232100 1281000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 12742 208632 386852 109432 2342 0 40 3 340148382 237354626 66247200 9244600 645000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 15734 225179 380149 97224 1713 0 20 6 704365794 488098009 135287175 18748100 1299000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 5 19246 241806 371856 85861 1226 0 40 3 364555626 250883993 69059460 9504400 654000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 14 23336 258351 362091 75351 857 0 20 6 754547346 515723101 140989905 19271300 1317000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 32 28054 274664 350964 65704 582 0 40 3 390344190 264983642 71950200 9767800 663000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 64 33452 290577 338617 56907 383 0 20 6 807548958 544504507 146850675 19801700 1335000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 117 39574 305934 325184 48949 242 0 40 3 417571890 279669377 74920500 10034800 672000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 200 46461 320571 310821 41801 146 0 20 6 863487852 574474051 152871645 20339300 1353000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 323 54151 334326 295686 35431 83 0 40 3 446298135 294957218 77971440 10305400 681000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 500 62669 347049 279939 29799 44 0 20 6 922484448 605663989 159054975 20884100 1371000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 746 72037 358592 263742 24862 21 0 40 3 476583945 310863401 81104100 10579600 690000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1080 82264 368819 247259 20569 9 0 20 6 984662418 638107009 165402825 21436100 1389000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1523 93351 377606 230646 16871 3 0 40 3 508491975 327404378 84319560 10857400 699000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2100 105286 384841 214061 13711 1 0 20 6 1050148722 671836231 171917355 21995300 1407000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2839 118044 390434 197644 11039 0 0 40 3 542086536 344596817 87618900 11138800 708000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 3772 131587 394307 181537 8797 0 0 20 6 1119073656 706885207 178600725 22561700 1425000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail2x3N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 516786432 (Nat.mul (Nat.add 380995909 (Nat.mul (Nat.add 112349025 (Nat.mul (Nat.add 16564100 (Nat.mul (Nat.add 1221000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 268059582 (Nat.mul (Nat.add 196177826 (Nat.mul (Nat.add 57426000 (Nat.mul (Nat.add 8404600 (Nat.mul (Nat.add 615000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 556026198 (Nat.mul (Nat.add 403967539 (Nat.mul (Nat.add 117391875 (Nat.mul (Nat.add 17056100 (Nat.mul (Nat.add 1239000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 288260091 (Nat.mul (Nat.add 207917633 (Nat.mul (Nat.add 59984460 (Nat.mul (Nat.add 8652400 (Nat.mul (Nat.add 624000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 597614052 (Nat.mul (Nat.add 427962571 (Nat.mul (Nat.add 122583405 (Nat.mul (Nat.add 17555300 (Nat.mul (Nat.add 1257000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 309660414 (Nat.mul (Nat.add 220176602 (Nat.mul (Nat.add 62617800 (Nat.mul (Nat.add 8903800 (Nat.mul (Nat.add 633000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 6 => Nat.div (Nat.add 641653824 (Nat.mul (Nat.add 453010957 (Nat.mul (Nat.add 127925775 (Nat.mul (Nat.add 18061700 (Nat.mul (Nat.add 1275000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 7 => Nat.div (Nat.add 332313219 (Nat.mul (Nat.add 232969817 (Nat.mul (Nat.add 65327100 (Nat.mul (Nat.add 9158800 (Nat.mul (Nat.add 642000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 8 => Nat.div (Nat.add 688252368 (Nat.mul (Nat.add 479143081 (Nat.mul (Nat.add 133421145 (Nat.mul (Nat.add 18575300 (Nat.mul (Nat.add 1293000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 9 => Nat.div (Nat.add 356272695 (Nat.mul (Nat.add 246312578 (Nat.mul (Nat.add 68113440 (Nat.mul (Nat.add 9417400 (Nat.mul (Nat.add 651000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 10 => Nat.div (Nat.add 737519592 (Nat.mul (Nat.add 506389759 (Nat.mul (Nat.add 139071675 (Nat.mul (Nat.add 19096100 (Nat.mul (Nat.add 1311000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 11 => Nat.div (Nat.add 381594570 (Nat.mul (Nat.add 260220401 (Nat.mul (Nat.add 70977900 (Nat.mul (Nat.add 9679600 (Nat.mul (Nat.add 660000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 12 => Nat.div (Nat.add 789568512 (Nat.mul (Nat.add 534782239 (Nat.mul (Nat.add 144879525 (Nat.mul (Nat.add 19624100 (Nat.mul (Nat.add 1329000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 13 => Nat.div (Nat.add 408336135 (Nat.mul (Nat.add 274709018 (Nat.mul (Nat.add 73921560 (Nat.mul (Nat.add 9945400 (Nat.mul (Nat.add 669000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 14 => Nat.div (Nat.add 844515288 (Nat.mul (Nat.add 564352201 (Nat.mul (Nat.add 150846855 (Nat.mul (Nat.add 20159300 (Nat.mul (Nat.add 1347000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 15 => Nat.div (Nat.add 436556265 (Nat.mul (Nat.add 289794377 (Nat.mul (Nat.add 76945500 (Nat.mul (Nat.add 10214800 (Nat.mul (Nat.add 678000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 16 => Nat.div (Nat.add 902479272 (Nat.mul (Nat.add 595131757 (Nat.mul (Nat.add 156975825 (Nat.mul (Nat.add 20701700 (Nat.mul (Nat.add 1365000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 17 => Nat.div (Nat.add 466315440 (Nat.mul (Nat.add 305492642 (Nat.mul (Nat.add 80050800 (Nat.mul (Nat.add 10487800 (Nat.mul (Nat.add 687000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | 18 => Nat.div (Nat.add 963583044 (Nat.mul (Nat.add 627153451 (Nat.mul (Nat.add 163268595 (Nat.mul (Nat.add 21251300 (Nat.mul (Nat.add 1383000 (Nat.mul (36000) q)) q)) q)) q)) q)) 6
    | 19 => Nat.div (Nat.add 497675769 (Nat.mul (Nat.add 321820193 (Nat.mul (Nat.add 83238540 (Nat.mul (Nat.add 10764400 (Nat.mul (Nat.add 696000 (Nat.mul (18000) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 1713 | 2 => 107502 | 3 => 999466 | 4 => 4643705 | 5 => 15010319 | 6 => 38793408 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 2342 | 2 => 123484 | 3 => 1092626 | 4 => 4958968 | 5 => 15811710 | 6 => 40500052 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 3144 | 2 => 141313 | 3 => 1192607 | 4 => 5291126 | 5 => 16646970 | 6 => 42266239 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 4151 | 2 => 161142 | 3 => 1299773 | 4 => 5640844 | 5 => 17517155 | 6 => 44093506 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 5401 | 2 => 183137 | 3 => 1414508 | 4 => 6008814 | 5 => 18423355 | 6 => 45983431 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 6934 | 2 => 207468 | 3 => 1537202 | 4 => 6395736 | 5 => 19366670 | 6 => 47937604 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 8797 | 2 => 234319 | 3 => 1668266 | 4 => 6802338 | 5 => 20348235 | 6 => 49957657 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 11039 | 2 => 263878 | 3 => 1808117 | 4 => 7229356 | 5 => 21369195 | 6 => 52045234 | _ => 0
    | 8 => match n with | 0 => 1 | 1 => 13717 | 2 => 296348 | 3 => 1957194 | 4 => 7677555 | 5 => 22430731 | 6 => 54202022 | _ => 0
    | 9 => match n with | 0 => 3 | 1 => 16889 | 2 => 331935 | 3 => 2115941 | 4 => 8147707 | 5 => 23534033 | 6 => 56429719 | _ => 0
    | 10 => match n with | 0 => 9 | 1 => 20623 | 2 => 370862 | 3 => 2284826 | 4 => 8640615 | 5 => 24680329 | 6 => 58730068 | _ => 0
    | 11 => match n with | 0 => 21 | 1 => 24988 | 2 => 413355 | 3 => 2464322 | 4 => 9157089 | 5 => 25870856 | 6 => 61104823 | _ => 0
    | 12 => match n with | 0 => 44 | 1 => 30063 | 2 => 459657 | 3 => 2654926 | 4 => 9697970 | 5 => 27106889 | 6 => 63555783 | _ => 0
    | 13 => match n with | 0 => 83 | 1 => 35929 | 2 => 510015 | 3 => 2857141 | 4 => 10264107 | 5 => 28389713 | 6 => 66084759 | _ => 0
    | 14 => match n with | 0 => 146 | 1 => 42677 | 2 => 564693 | 3 => 3071494 | 4 => 10856380 | 5 => 29720651 | 6 => 68693607 | _ => 0
    | 15 => match n with | 0 => 242 | 1 => 50401 | 2 => 623960 | 3 => 3298519 | 4 => 11475678 | 5 => 31101037 | 6 => 71384196 | _ => 0
    | 16 => match n with | 0 => 383 | 1 => 59205 | 2 => 688102 | 3 => 3538774 | 4 => 12122921 | 5 => 32532243 | 6 => 74158440 | _ => 0
    | 17 => match n with | 0 => 582 | 1 => 69196 | 2 => 757410 | 3 => 3792824 | 4 => 12799038 | 5 => 34015652 | 6 => 77018266 | _ => 0
    | 18 => match n with | 0 => 857 | 1 => 80493 | 2 => 832194 | 3 => 4061260 | 4 => 13504991 | 5 => 35552687 | 6 => 79965648 | _ => 0
    | 19 => match n with | 0 => 1226 | 1 => 93217 | 2 => 912768 | 3 => 4344679 | 4 => 14241750 | 5 => 37144781 | 6 => 83002572 | _ => 0
    | _ => 0

private theorem tabTail2x3N_eq (n i : ℕ) : (0, tabTail2x3N n i) = toneAt 5 n [[(0, 0), (0, 1713), (0, 97224), (0, 380149), (0, 225179), (0, 15734), (0, 1)], [(0, 0), (0, 2342), (0, 109432), (0, 386852), (0, 208632), (0, 12742)], [(0, 0), (0, 3144), (0, 122449), (0, 391889), (0, 192299), (0, 10219)], [(0, 0), (0, 4151), (0, 136236), (0, 395186), (0, 176316), (0, 8111)], [(0, 0), (0, 5401), (0, 150731), (0, 396701), (0, 160801), (0, 6366)], [(0, 0), (0, 6934), (0, 165864), (0, 396404), (0, 145864), (0, 4934)], [(0, 0), (0, 8797), (0, 181537), (0, 394307), (0, 131587), (0, 3772)], [(0, 0), (0, 11039), (0, 197644), (0, 390434), (0, 118044), (0, 2839)], [(0, 1), (0, 13711), (0, 214061), (0, 384841), (0, 105286), (0, 2100)], [(0, 3), (0, 16871), (0, 230646), (0, 377606), (0, 93351), (0, 1523)], [(0, 9), (0, 20569), (0, 247259), (0, 368819), (0, 82264), (0, 1080)], [(0, 21), (0, 24862), (0, 263742), (0, 358592), (0, 72037), (0, 746)], [(0, 44), (0, 29799), (0, 279939), (0, 347049), (0, 62669), (0, 500)], [(0, 83), (0, 35431), (0, 295686), (0, 334326), (0, 54151), (0, 323)], [(0, 146), (0, 41801), (0, 310821), (0, 320571), (0, 46461), (0, 200)], [(0, 242), (0, 48949), (0, 325184), (0, 305934), (0, 39574), (0, 117)], [(0, 383), (0, 56907), (0, 338617), (0, 290577), (0, 33452), (0, 64)], [(0, 582), (0, 65704), (0, 350964), (0, 274664), (0, 28054), (0, 32)], [(0, 857), (0, 75351), (0, 362091), (0, 258351), (0, 23336), (0, 14)], [(0, 1226), (0, 85861), (0, 371856), (0, 241806), (0, 19246), (0, 5)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail2x3N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 1713 97224 380149 225179 15734 1 20 6 516786432 380995909 112349025 16564100 1221000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 2342 109432 386852 208632 12742 0 40 3 268059582 196177826 57426000 8404600 615000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 3144 122449 391889 192299 10219 0 20 6 556026198 403967539 117391875 17056100 1239000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4151 136236 395186 176316 8111 0 40 3 288260091 207917633 59984460 8652400 624000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 5401 150731 396701 160801 6366 0 20 6 597614052 427962571 122583405 17555300 1257000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 6934 165864 396404 145864 4934 0 40 3 309660414 220176602 62617800 8903800 633000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 8797 181537 394307 131587 3772 0 20 6 641653824 453010957 127925775 18061700 1275000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 11039 197644 390434 118044 2839 0 40 3 332313219 232969817 65327100 9158800 642000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 13711 214061 384841 105286 2100 0 20 6 688252368 479143081 133421145 18575300 1293000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 3 16871 230646 377606 93351 1523 0 40 3 356272695 246312578 68113440 9417400 651000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 9 20569 247259 368819 82264 1080 0 20 6 737519592 506389759 139071675 19096100 1311000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 21 24862 263742 358592 72037 746 0 40 3 381594570 260220401 70977900 9679600 660000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 44 29799 279939 347049 62669 500 0 20 6 789568512 534782239 144879525 19624100 1329000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 83 35431 295686 334326 54151 323 0 40 3 408336135 274709018 73921560 9945400 669000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 146 41801 310821 320571 46461 200 0 20 6 844515288 564352201 150846855 20159300 1347000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 242 48949 325184 305934 39574 117 0 40 3 436556265 289794377 76945500 10214800 678000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 383 56907 338617 290577 33452 64 0 20 6 902479272 595131757 156975825 20701700 1365000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 582 65704 350964 274664 28054 32 0 40 3 466315440 305492642 80050800 10487800 687000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 857 75351 362091 258351 23336 14 0 20 6 963583044 627153451 163268595 21251300 1383000 36000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1226 85861 371856 241806 19246 5 0 40 3 497675769 321820193 83238540 10764400 696000 18000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabTail2x4N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 11352849 (Nat.mul (Nat.add 8775489 (Nat.mul (Nat.add 2712625 (Nat.mul (Nat.add 419150 (Nat.mul (Nat.add 32375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 24515892 (Nat.mul (Nat.add 18661437 (Nat.mul (Nat.add 5680645 (Nat.mul (Nat.add 864400 (Nat.mul (Nat.add 65750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 13219857 (Nat.mul (Nat.add 9911881 (Nat.mul (Nat.add 2971965 (Nat.mul (Nat.add 445450 (Nat.mul (Nat.add 33375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 28482426 (Nat.mul (Nat.add 21039543 (Nat.mul (Nat.add 6215225 (Nat.mul (Nat.add 917800 (Nat.mul (Nat.add 67750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 15324729 (Nat.mul (Nat.add 11155197 (Nat.mul (Nat.add 3247325 (Nat.mul (Nat.add 472550 (Nat.mul (Nat.add 34375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 32946396 (Nat.mul (Nat.add 23637953 (Nat.mul (Nat.add 6782325 (Nat.mul (Nat.add 972800 (Nat.mul (Nat.add 69750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 6 => Nat.div (Nat.add 17689497 (Nat.mul (Nat.add 12511941 (Nat.mul (Nat.add 3539185 (Nat.mul (Nat.add 500450 (Nat.mul (Nat.add 35375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 7 => Nat.div (Nat.add 37953174 (Nat.mul (Nat.add 26469867 (Nat.mul (Nat.add 7382905 (Nat.mul (Nat.add 1029400 (Nat.mul (Nat.add 71750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | 8 => Nat.div (Nat.add 20337513 (Nat.mul (Nat.add 13988809 (Nat.mul (Nat.add 3848025 (Nat.mul (Nat.add 529150 (Nat.mul (Nat.add 36375 (Nat.mul (1000) q)) q)) q)) q)) q)) 3
    | 9 => Nat.div (Nat.add 43550814 (Nat.mul (Nat.add 29548869 (Nat.mul (Nat.add 8017925 (Nat.mul (Nat.add 1087600 (Nat.mul (Nat.add 73750 (Nat.mul (2000) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 5 | 2 => 2218 | 3 => 30431 | 4 => 167444 | 5 => 595057 | 6 => 1634070 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 15 | 2 => 3097 | 3 => 37144 | 4 => 193056 | 5 => 664733 | 6 => 1789075 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 37 | 2 => 4234 | 3 => 44991 | 4 => 221708 | 5 => 740785 | 6 => 1955622 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 78 | 2 => 5681 | 3 => 54109 | 4 => 253662 | 5 => 823640 | 6 => 2134343 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 149 | 2 => 7498 | 3 => 64647 | 4 => 289196 | 5 => 913745 | 6 => 2325894 | _ => 0
    | 5 => match n with | 0 => 0 | 1 => 263 | 2 => 9751 | 3 => 76764 | 4 => 328602 | 5 => 1011565 | 6 => 2530953 | _ => 0
    | 6 => match n with | 0 => 0 | 1 => 437 | 2 => 12514 | 3 => 90631 | 4 => 372188 | 5 => 1117585 | 6 => 2750222 | _ => 0
    | 7 => match n with | 0 => 0 | 1 => 692 | 2 => 15869 | 3 => 106431 | 4 => 420278 | 5 => 1232310 | 6 => 2984427 | _ => 0
    | 8 => match n with | 0 => 0 | 1 => 1053 | 2 => 19906 | 3 => 124359 | 4 => 473212 | 5 => 1356265 | 6 => 3234318 | _ => 0
    | 9 => match n with | 0 => 1 | 1 => 1550 | 2 => 24724 | 3 => 144623 | 4 => 531347 | 5 => 1489996 | 6 => 3500670 | _ => 0
    | _ => 0

private theorem tabTail2x4N_eq (n i : ℕ) : (tabTail2x4N n i, 0) = toneAt 5 n [[(0, 0), (5, 0), (2188, 0), (17198, 0), (18028, 0), (2573, 0), (8, 0)], [(0, 0), (15, 0), (3007, 0), (18787, 0), (16347, 0), (1842, 0), (2, 0)], [(0, 0), (37, 0), (4012, 0), (20142, 0), (14532, 0), (1277, 0)], [(0, 0), (78, 0), (5213, 0), (21193, 0), (12663, 0), (853, 0)], [(0, 0), (149, 0), (6604, 0), (21894, 0), (10804, 0), (549, 0)], [(0, 0), (263, 0), (8173, 0), (22203, 0), (9023, 0), (338, 0)], [(0, 0), (437, 0), (9892, 0), (22102, 0), (7372, 0), (197, 0)], [(0, 0), (692, 0), (11717, 0), (21597, 0), (5887, 0), (107, 0)], [(0, 0), (1053, 0), (13588, 0), (20718, 0), (4588, 0), (53, 0)], [(1, 0), (1544, 0), (15439, 0), (19509, 0), (3484, 0), (23, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|_|_|_|_|i <;> rfl
  · dsimp only [tabTail2x4N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 5 2188 17198 18028 2573 8 40 3 11352849 8775489 2712625 419150 32375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 15 3007 18787 16347 1842 2 20 6 24515892 18661437 5680645 864400 65750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 37 4012 20142 14532 1277 0 40 3 13219857 9911881 2971965 445450 33375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 78 5213 21193 12663 853 0 20 6 28482426 21039543 6215225 917800 67750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 149 6604 21894 10804 549 0 40 3 15324729 11155197 3247325 472550 34375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 263 8173 22203 9023 338 0 20 6 32946396 23637953 6782325 972800 69750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 437 9892 22102 7372 197 0 40 3 17689497 12511941 3539185 500450 35375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 692 11717 21597 5887 107 0 20 6 37953174 26469867 7382905 1029400 71750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 0 1053 13588 20718 4588 53 0 40 3 20337513 13988809 3848025 529150 36375 1000 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 1 1544 15439 19509 3484 23 0 20 6 43550814 29548869 8017925 1087600 73750 2000 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabTail2x5N (n i : ℕ) : ℕ :=
  match Nat.ble 7 n with
  | true =>
    let q := Nat.sub n 7
    match i with
    | 0 => Nat.div (Nat.add 47520 (Nat.mul (Nat.add 48504 (Nat.mul (Nat.add 19700 (Nat.mul (Nat.add 3980 (Nat.mul (Nat.add 400 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 1 => Nat.div (Nat.add 121890 (Nat.mul (Nat.add 118253 (Nat.mul (Nat.add 45675 (Nat.mul (Nat.add 8780 (Nat.mul (Nat.add 840 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | 2 => Nat.div (Nat.add 77220 (Nat.mul (Nat.add 71394 (Nat.mul (Nat.add 26290 (Nat.mul (Nat.add 4820 (Nat.mul (Nat.add 440 (Nat.mul (16) q)) q)) q)) q)) q)) 15
    | 3 => Nat.div (Nat.add 193590 (Nat.mul (Nat.add 170943 (Nat.mul (Nat.add 60145 (Nat.mul (Nat.add 10540 (Nat.mul (Nat.add 920 (Nat.mul (32) q)) q)) q)) q)) q)) 30
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 24 | 5 => 224 | 6 => 1008 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 47 | 5 => 342 | 6 => 1378 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 84 | 5 => 504 | 6 => 1848 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 11 | 4 => 141 | 5 => 722 | 6 => 2438 | _ => 0
    | _ => 0

private theorem tabTail2x5N_eq (n i : ℕ) : (0, tabTail2x5N n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (0, 80), (0, 24)], [(0, 0), (0, 0), (0, 0), (0, 1), (0, 41), (0, 75), (0, 11)], [(0, 0), (0, 0), (0, 0), (0, 4), (0, 60), (0, 60), (0, 4)], [(0, 0), (0, 0), (0, 0), (0, 11), (0, 75), (0, 41), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|_|q
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|i <;> rfl
  · dsimp only [tabTail2x5N]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 0 24 80 24 8 15 47520 48504 19700 3980 400 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 1 41 75 11 4 30 121890 118253 45675 8780 840 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 4 60 60 4 8 15 77220 71394 26290 4820 440 16 q (Nat.succ_pos 7) (Nat.succ_pos 14) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 11 75 41 1 4 30 193590 170943 60145 10540 920 32 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalTail2 (n m : ℕ) : Note :=
  let p0 := tabTail2x0N (Nat.div m 4) (Nat.mod m 4)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (p0, 0)
  | true =>
    let d1 := Nat.sub m (Nat.mul 3 n)
    let n1 := tabTail2x1N (Nat.div d1 10) (Nat.mod d1 10)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (p0, n1)
    | true =>
      let d2 := Nat.sub m (Nat.mul 4 n)
      let p2 := tabTail2x2N (Nat.div d2 20) (Nat.mod d2 20)
      match Nat.ble (Nat.mul 8 n) m with
      | false => (Nat.add p0 p2, n1)
      | true =>
        let d3 := Nat.sub m (Nat.mul 8 n)
        let n3 := tabTail2x3N (Nat.div d3 20) (Nat.mod d3 20)
        match Nat.ble (Nat.mul 9 n) m with
        | false => (Nat.add p0 p2, Nat.add n1 n3)
        | true =>
          let d4 := Nat.sub m (Nat.mul 9 n)
          let p4 := tabTail2x4N (Nat.div d4 10) (Nat.mod d4 10)
          match Nat.ble (Nat.mul 12 n) m with
          | false => (Nat.add (Nat.add p0 p2) p4, Nat.add n1 n3)
          | true =>
            let d5 := Nat.sub m (Nat.mul 12 n)
            let n5 := tabTail2x5N (Nat.div d5 4) (Nat.mod d5 4)
            (Nat.add (Nat.add p0 p2) p4, Nat.add (Nat.add n1 n3) n5)

theorem evalTail2_eq (n m : ℕ) : evalTail2 n m = applyChannels n m tailLane2 := by
  have h0 := tabTail2x0N_eq (m / 4) (m % 4)
  have h1 := tabTail2x1N_eq ((m - 3 * n) / 10) ((m - 3 * n) % 10)
  have h2 := tabTail2x2N_eq ((m - 4 * n) / 20) ((m - 4 * n) % 20)
  have h3 := tabTail2x3N_eq ((m - 8 * n) / 20) ((m - 8 * n) % 20)
  have h4 := tabTail2x4N_eq ((m - 9 * n) / 10) ((m - 9 * n) % 10)
  have h5 := tabTail2x5N_eq ((m - 12 * n) / 4) ((m - 12 * n) % 4)
  dsimp only [evalTail2, applyChannels, tailLane2, Channel.calcAt, chooseFast]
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
end
