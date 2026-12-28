-- Optimized Horner-polynomial / pure-Nat kernel evaluator over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all mathematical theorems preserved.

import ProximityPrize.SubmissionLower.Arc008
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv

private theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)

private theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr fun ht => h (Nat.blt_eq.mp ht)

private theorem blt_add_false (i R : ℕ) : Nat.blt (i + R) R = false :=
  blt_false (by omega)

private theorem dvd6 (a : ℕ) : 6 ∣ (a + 1) * (a + 2) * (a + 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (a + 3) 3
  refine ⟨(a + 3).choose 3, ?_⟩
  have h2 : (a + 3).descFactorial 3 = (a + 1) * (a + 2) * (a + 3) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
  rw [← h2, h]; rfl

private theorem rf3_div (a c : ℕ) :
    6 * ((a + 1) * (a + 2) * (a + 3) / 6 * c) = (a + 1) * (a + 2) * (a + 3) * c := by
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (dvd6 a)]

private theorem of_mul6 {a b : ℕ} (h : 6 * a = b) : a = b / 6 := by
  rw [← h, Nat.mul_div_cancel_left _ (by decide)]

private theorem dvd24 (a : ℕ) : 24 ∣ (a + 1) * (a + 2) * (a + 3) * (a + 4) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (a + 4) 4
  refine ⟨(a + 4).choose 4, ?_⟩
  have h2 : (a + 4).descFactorial 4 = (a + 1) * (a + 2) * (a + 3) * (a + 4) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
  rw [← h2, h]; rfl

private theorem rf4_div (a c : ℕ) :
    24 * ((a + 1) * (a + 2) * (a + 3) * (a + 4) / 24 * c) = (a + 1) * (a + 2) * (a + 3) * (a + 4) * c := by
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (dvd24 a)]

private theorem of_mul24 {a b : ℕ} (h : 24 * a = b) : a = b / 24 := by
  rw [← h, Nat.mul_div_cancel_left _ (by decide)]

private theorem dvd120 (a : ℕ) : 120 ∣ (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (a + 5) 5
  refine ⟨(a + 5).choose 5, ?_⟩
  have h2 : (a + 5).descFactorial 5 = (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
  rw [← h2, h]; rfl

private theorem rf5_div (a c : ℕ) :
    120 * ((a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) / 120 * c) =
      (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * c := by
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (dvd120 a)]

private theorem of_mul120 {a b : ℕ} (h : 120 * a = b) : a = b / 120 := by
  rw [← h, Nat.mul_div_cancel_left _ (by decide)]

private theorem h3_3 (q c0 c1 c2 p0 p1 p2 p3 : ℕ)
    (h0 : p0 = 1320 * c0 + 990 * c1 + 720 * c2) (h1 : p1 = 362 * c0 + 299 * c1 + 242 * c2) (h2 : p2 = 33 * c0 + 30 * c1 + 27 * c2) (h3 : p3 = 1 * c0 + 1 * c1 + 1 * c2) :
    (p0 + q * (p1 + q * (p2 + q * (p3)))) / 6 = ((q + 10)*(q + 11)*(q + 12) / 6) * c0 + (((q + 9)*(q + 10)*(q + 11) / 6) * c1 + (((q + 8)*(q + 9)*(q + 10) / 6) * c2 + (0))) := by
  have hr0 : 6 * (((q + 10)*(q + 11)*(q + 12) / 6) * c0) = (q + 10)*(q + 11)*(q + 12) * c0 := by rw [show (q + 10)*(q + 11)*(q + 12) = (q + 9 + 1)*(q + 9 + 2)*(q + 9 + 3) by ring]; exact rf3_div (q + 9) c0
  have hr1 : 6 * (((q + 9)*(q + 10)*(q + 11) / 6) * c1) = (q + 9)*(q + 10)*(q + 11) * c1 := by rw [show (q + 9)*(q + 10)*(q + 11) = (q + 8 + 1)*(q + 8 + 2)*(q + 8 + 3) by ring]; exact rf3_div (q + 8) c1
  have hr2 : 6 * (((q + 8)*(q + 9)*(q + 10) / 6) * c2) = (q + 8)*(q + 9)*(q + 10) * c2 := by rw [show (q + 8)*(q + 9)*(q + 10) = (q + 7 + 1)*(q + 7 + 2)*(q + 7 + 3) by ring]; exact rf3_div (q + 7) c2
  symm; apply of_mul6; rw [Nat.mul_add 6, Nat.mul_add 6, Nat.mul_add 6, hr0, hr1, hr2, h0, h1, h2, h3]; ring

private theorem h4_3 (q c0 c1 c2 p0 p1 p2 p3 p4 : ℕ)
    (h0 : p0 = 17160 * c0 + 11880 * c1 + 7920 * c2) (h1 : p1 = 6026 * c0 + 4578 * c1 + 3382 * c2) (h2 : p2 = 791 * c0 + 659 * c1 + 539 * c2) (h3 : p3 = 46 * c0 + 42 * c1 + 38 * c2) (h4 : p4 = 1 * c0 + 1 * c1 + 1 * c2) :
    (p0 + q * (p1 + q * (p2 + q * (p3 + q * (p4))))) / 24 = ((q + 10)*(q + 11)*(q + 12)*(q + 13) / 24) * c0 + (((q + 9)*(q + 10)*(q + 11)*(q + 12) / 24) * c1 + (((q + 8)*(q + 9)*(q + 10)*(q + 11) / 24) * c2 + (0))) := by
  have hr0 : 24 * (((q + 10)*(q + 11)*(q + 12)*(q + 13) / 24) * c0) = (q + 10)*(q + 11)*(q + 12)*(q + 13) * c0 := by rw [show (q + 10)*(q + 11)*(q + 12)*(q + 13) = (q + 9 + 1)*(q + 9 + 2)*(q + 9 + 3)*(q + 9 + 4) by ring]; exact rf4_div (q + 9) c0
  have hr1 : 24 * (((q + 9)*(q + 10)*(q + 11)*(q + 12) / 24) * c1) = (q + 9)*(q + 10)*(q + 11)*(q + 12) * c1 := by rw [show (q + 9)*(q + 10)*(q + 11)*(q + 12) = (q + 8 + 1)*(q + 8 + 2)*(q + 8 + 3)*(q + 8 + 4) by ring]; exact rf4_div (q + 8) c1
  have hr2 : 24 * (((q + 8)*(q + 9)*(q + 10)*(q + 11) / 24) * c2) = (q + 8)*(q + 9)*(q + 10)*(q + 11) * c2 := by rw [show (q + 8)*(q + 9)*(q + 10)*(q + 11) = (q + 7 + 1)*(q + 7 + 2)*(q + 7 + 3)*(q + 7 + 4) by ring]; exact rf4_div (q + 7) c2
  symm; apply of_mul24; rw [Nat.mul_add 24, Nat.mul_add 24, Nat.mul_add 24, hr0, hr1, hr2, h0, h1, h2, h3, h4]; ring

private theorem h4_4 (q c0 c1 c2 c3 p0 p1 p2 p3 p4 : ℕ)
    (h0 : p0 = 17160 * c0 + 11880 * c1 + 7920 * c2 + 5040 * c3) (h1 : p1 = 6026 * c0 + 4578 * c1 + 3382 * c2 + 2414 * c3) (h2 : p2 = 791 * c0 + 659 * c1 + 539 * c2 + 431 * c3) (h3 : p3 = 46 * c0 + 42 * c1 + 38 * c2 + 34 * c3) (h4 : p4 = 1 * c0 + 1 * c1 + 1 * c2 + 1 * c3) :
    (p0 + q * (p1 + q * (p2 + q * (p3 + q * (p4))))) / 24 = ((q + 10)*(q + 11)*(q + 12)*(q + 13) / 24) * c0 + (((q + 9)*(q + 10)*(q + 11)*(q + 12) / 24) * c1 + (((q + 8)*(q + 9)*(q + 10)*(q + 11) / 24) * c2 + (((q + 7)*(q + 8)*(q + 9)*(q + 10) / 24) * c3 + (0)))) := by
  have hr0 : 24 * (((q + 10)*(q + 11)*(q + 12)*(q + 13) / 24) * c0) = (q + 10)*(q + 11)*(q + 12)*(q + 13) * c0 := by rw [show (q + 10)*(q + 11)*(q + 12)*(q + 13) = (q + 9 + 1)*(q + 9 + 2)*(q + 9 + 3)*(q + 9 + 4) by ring]; exact rf4_div (q + 9) c0
  have hr1 : 24 * (((q + 9)*(q + 10)*(q + 11)*(q + 12) / 24) * c1) = (q + 9)*(q + 10)*(q + 11)*(q + 12) * c1 := by rw [show (q + 9)*(q + 10)*(q + 11)*(q + 12) = (q + 8 + 1)*(q + 8 + 2)*(q + 8 + 3)*(q + 8 + 4) by ring]; exact rf4_div (q + 8) c1
  have hr2 : 24 * (((q + 8)*(q + 9)*(q + 10)*(q + 11) / 24) * c2) = (q + 8)*(q + 9)*(q + 10)*(q + 11) * c2 := by rw [show (q + 8)*(q + 9)*(q + 10)*(q + 11) = (q + 7 + 1)*(q + 7 + 2)*(q + 7 + 3)*(q + 7 + 4) by ring]; exact rf4_div (q + 7) c2
  have hr3 : 24 * (((q + 7)*(q + 8)*(q + 9)*(q + 10) / 24) * c3) = (q + 7)*(q + 8)*(q + 9)*(q + 10) * c3 := by rw [show (q + 7)*(q + 8)*(q + 9)*(q + 10) = (q + 6 + 1)*(q + 6 + 2)*(q + 6 + 3)*(q + 6 + 4) by ring]; exact rf4_div (q + 6) c3
  symm; apply of_mul24; rw [Nat.mul_add 24, Nat.mul_add 24, Nat.mul_add 24, Nat.mul_add 24, hr0, hr1, hr2, hr3, h0, h1, h2, h3, h4]; ring

private theorem h4_5 (q c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 : ℕ)
    (h0 : p0 = 17160 * c0 + 11880 * c1 + 7920 * c2 + 5040 * c3 + 3024 * c4) (h1 : p1 = 6026 * c0 + 4578 * c1 + 3382 * c2 + 2414 * c3 + 1650 * c4) (h2 : p2 = 791 * c0 + 659 * c1 + 539 * c2 + 431 * c3 + 335 * c4) (h3 : p3 = 46 * c0 + 42 * c1 + 38 * c2 + 34 * c3 + 30 * c4) (h4 : p4 = 1 * c0 + 1 * c1 + 1 * c2 + 1 * c3 + 1 * c4) :
    (p0 + q * (p1 + q * (p2 + q * (p3 + q * (p4))))) / 24 = ((q + 10)*(q + 11)*(q + 12)*(q + 13) / 24) * c0 + (((q + 9)*(q + 10)*(q + 11)*(q + 12) / 24) * c1 + (((q + 8)*(q + 9)*(q + 10)*(q + 11) / 24) * c2 + (((q + 7)*(q + 8)*(q + 9)*(q + 10) / 24) * c3 + (((q + 6)*(q + 7)*(q + 8)*(q + 9) / 24) * c4 + (0))))) := by
  have hr0 : 24 * (((q + 10)*(q + 11)*(q + 12)*(q + 13) / 24) * c0) = (q + 10)*(q + 11)*(q + 12)*(q + 13) * c0 := by rw [show (q + 10)*(q + 11)*(q + 12)*(q + 13) = (q + 9 + 1)*(q + 9 + 2)*(q + 9 + 3)*(q + 9 + 4) by ring]; exact rf4_div (q + 9) c0
  have hr1 : 24 * (((q + 9)*(q + 10)*(q + 11)*(q + 12) / 24) * c1) = (q + 9)*(q + 10)*(q + 11)*(q + 12) * c1 := by rw [show (q + 9)*(q + 10)*(q + 11)*(q + 12) = (q + 8 + 1)*(q + 8 + 2)*(q + 8 + 3)*(q + 8 + 4) by ring]; exact rf4_div (q + 8) c1
  have hr2 : 24 * (((q + 8)*(q + 9)*(q + 10)*(q + 11) / 24) * c2) = (q + 8)*(q + 9)*(q + 10)*(q + 11) * c2 := by rw [show (q + 8)*(q + 9)*(q + 10)*(q + 11) = (q + 7 + 1)*(q + 7 + 2)*(q + 7 + 3)*(q + 7 + 4) by ring]; exact rf4_div (q + 7) c2
  have hr3 : 24 * (((q + 7)*(q + 8)*(q + 9)*(q + 10) / 24) * c3) = (q + 7)*(q + 8)*(q + 9)*(q + 10) * c3 := by rw [show (q + 7)*(q + 8)*(q + 9)*(q + 10) = (q + 6 + 1)*(q + 6 + 2)*(q + 6 + 3)*(q + 6 + 4) by ring]; exact rf4_div (q + 6) c3
  have hr4 : 24 * (((q + 6)*(q + 7)*(q + 8)*(q + 9) / 24) * c4) = (q + 6)*(q + 7)*(q + 8)*(q + 9) * c4 := by rw [show (q + 6)*(q + 7)*(q + 8)*(q + 9) = (q + 5 + 1)*(q + 5 + 2)*(q + 5 + 3)*(q + 5 + 4) by ring]; exact rf4_div (q + 5) c4
  symm; apply of_mul24; rw [Nat.mul_add 24, Nat.mul_add 24, Nat.mul_add 24, Nat.mul_add 24, Nat.mul_add 24, hr0, hr1, hr2, hr3, hr4, h0, h1, h2, h3, h4]; ring

private theorem h5_4 (q c0 c1 c2 c3 p0 p1 p2 p3 p4 p5 : ℕ)
    (h0 : p0 = 240240 * c0 + 154440 * c1 + 95040 * c2 + 55440 * c3) (h1 : p1 = 101524 * c0 + 71394 * c1 + 48504 * c2 + 31594 * c3) (h2 : p2 = 17100 * c0 + 13145 * c1 + 9850 * c2 + 7155 * c3) (h3 : p3 = 1435 * c0 + 1205 * c1 + 995 * c2 + 805 * c3) (h4 : p4 = 60 * c0 + 55 * c1 + 50 * c2 + 45 * c3) (h5 : p5 = 1 * c0 + 1 * c1 + 1 * c2 + 1 * c3) :
    (p0 + q * (p1 + q * (p2 + q * (p3 + q * (p4 + q * (p5)))))) / 120 = ((q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) / 120) * c0 + (((q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) / 120) * c1 + (((q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) / 120) * c2 + (((q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) / 120) * c3 + (0)))) := by
  have hr0 : 120 * (((q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) / 120) * c0) = (q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) * c0 := by rw [show (q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) = (q + 9 + 1)*(q + 9 + 2)*(q + 9 + 3)*(q + 9 + 4)*(q + 9 + 5) by ring]; exact rf5_div (q + 9) c0
  have hr1 : 120 * (((q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) / 120) * c1) = (q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) * c1 := by rw [show (q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) = (q + 8 + 1)*(q + 8 + 2)*(q + 8 + 3)*(q + 8 + 4)*(q + 8 + 5) by ring]; exact rf5_div (q + 8) c1
  have hr2 : 120 * (((q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) / 120) * c2) = (q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) * c2 := by rw [show (q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) = (q + 7 + 1)*(q + 7 + 2)*(q + 7 + 3)*(q + 7 + 4)*(q + 7 + 5) by ring]; exact rf5_div (q + 7) c2
  have hr3 : 120 * (((q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) / 120) * c3) = (q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) * c3 := by rw [show (q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) = (q + 6 + 1)*(q + 6 + 2)*(q + 6 + 3)*(q + 6 + 4)*(q + 6 + 5) by ring]; exact rf5_div (q + 6) c3
  symm; apply of_mul120; rw [Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, hr0, hr1, hr2, hr3, h0, h1, h2, h3, h4, h5]; ring

private theorem h5_5 (q c0 c1 c2 c3 c4 p0 p1 p2 p3 p4 p5 : ℕ)
    (h0 : p0 = 240240 * c0 + 154440 * c1 + 95040 * c2 + 55440 * c3 + 30240 * c4) (h1 : p1 = 101524 * c0 + 71394 * c1 + 48504 * c2 + 31594 * c3 + 19524 * c4) (h2 : p2 = 17100 * c0 + 13145 * c1 + 9850 * c2 + 7155 * c3 + 5000 * c4) (h3 : p3 = 1435 * c0 + 1205 * c1 + 995 * c2 + 805 * c3 + 635 * c4) (h4 : p4 = 60 * c0 + 55 * c1 + 50 * c2 + 45 * c3 + 40 * c4) (h5 : p5 = 1 * c0 + 1 * c1 + 1 * c2 + 1 * c3 + 1 * c4) :
    (p0 + q * (p1 + q * (p2 + q * (p3 + q * (p4 + q * (p5)))))) / 120 = ((q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) / 120) * c0 + (((q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) / 120) * c1 + (((q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) / 120) * c2 + (((q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) / 120) * c3 + (((q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) / 120) * c4 + (0))))) := by
  have hr0 : 120 * (((q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) / 120) * c0) = (q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) * c0 := by rw [show (q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) = (q + 9 + 1)*(q + 9 + 2)*(q + 9 + 3)*(q + 9 + 4)*(q + 9 + 5) by ring]; exact rf5_div (q + 9) c0
  have hr1 : 120 * (((q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) / 120) * c1) = (q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) * c1 := by rw [show (q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) = (q + 8 + 1)*(q + 8 + 2)*(q + 8 + 3)*(q + 8 + 4)*(q + 8 + 5) by ring]; exact rf5_div (q + 8) c1
  have hr2 : 120 * (((q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) / 120) * c2) = (q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) * c2 := by rw [show (q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) = (q + 7 + 1)*(q + 7 + 2)*(q + 7 + 3)*(q + 7 + 4)*(q + 7 + 5) by ring]; exact rf5_div (q + 7) c2
  have hr3 : 120 * (((q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) / 120) * c3) = (q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) * c3 := by rw [show (q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) = (q + 6 + 1)*(q + 6 + 2)*(q + 6 + 3)*(q + 6 + 4)*(q + 6 + 5) by ring]; exact rf5_div (q + 6) c3
  have hr4 : 120 * (((q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) / 120) * c4) = (q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) * c4 := by rw [show (q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) = (q + 5 + 1)*(q + 5 + 2)*(q + 5 + 3)*(q + 5 + 4)*(q + 5 + 5) by ring]; exact rf5_div (q + 5) c4
  symm; apply of_mul120; rw [Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, hr0, hr1, hr2, hr3, hr4, h0, h1, h2, h3, h4, h5]; ring

private theorem h5_6 (q c0 c1 c2 c3 c4 c5 p0 p1 p2 p3 p4 p5 : ℕ)
    (h0 : p0 = 240240 * c0 + 154440 * c1 + 95040 * c2 + 55440 * c3 + 30240 * c4 + 15120 * c5) (h1 : p1 = 101524 * c0 + 71394 * c1 + 48504 * c2 + 31594 * c3 + 19524 * c4 + 11274 * c5) (h2 : p2 = 17100 * c0 + 13145 * c1 + 9850 * c2 + 7155 * c3 + 5000 * c4 + 3325 * c5) (h3 : p3 = 1435 * c0 + 1205 * c1 + 995 * c2 + 805 * c3 + 635 * c4 + 485 * c5) (h4 : p4 = 60 * c0 + 55 * c1 + 50 * c2 + 45 * c3 + 40 * c4 + 35 * c5) (h5 : p5 = 1 * c0 + 1 * c1 + 1 * c2 + 1 * c3 + 1 * c4 + 1 * c5) :
    (p0 + q * (p1 + q * (p2 + q * (p3 + q * (p4 + q * (p5)))))) / 120 = ((q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) / 120) * c0 + (((q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) / 120) * c1 + (((q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) / 120) * c2 + (((q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) / 120) * c3 + (((q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) / 120) * c4 + (((q + 5)*(q + 6)*(q + 7)*(q + 8)*(q + 9) / 120) * c5 + (0)))))) := by
  have hr0 : 120 * (((q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) / 120) * c0) = (q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) * c0 := by rw [show (q + 10)*(q + 11)*(q + 12)*(q + 13)*(q + 14) = (q + 9 + 1)*(q + 9 + 2)*(q + 9 + 3)*(q + 9 + 4)*(q + 9 + 5) by ring]; exact rf5_div (q + 9) c0
  have hr1 : 120 * (((q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) / 120) * c1) = (q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) * c1 := by rw [show (q + 9)*(q + 10)*(q + 11)*(q + 12)*(q + 13) = (q + 8 + 1)*(q + 8 + 2)*(q + 8 + 3)*(q + 8 + 4)*(q + 8 + 5) by ring]; exact rf5_div (q + 8) c1
  have hr2 : 120 * (((q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) / 120) * c2) = (q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) * c2 := by rw [show (q + 8)*(q + 9)*(q + 10)*(q + 11)*(q + 12) = (q + 7 + 1)*(q + 7 + 2)*(q + 7 + 3)*(q + 7 + 4)*(q + 7 + 5) by ring]; exact rf5_div (q + 7) c2
  have hr3 : 120 * (((q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) / 120) * c3) = (q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) * c3 := by rw [show (q + 7)*(q + 8)*(q + 9)*(q + 10)*(q + 11) = (q + 6 + 1)*(q + 6 + 2)*(q + 6 + 3)*(q + 6 + 4)*(q + 6 + 5) by ring]; exact rf5_div (q + 6) c3
  have hr4 : 120 * (((q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) / 120) * c4) = (q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) * c4 := by rw [show (q + 6)*(q + 7)*(q + 8)*(q + 9)*(q + 10) = (q + 5 + 1)*(q + 5 + 2)*(q + 5 + 3)*(q + 5 + 4)*(q + 5 + 5) by ring]; exact rf5_div (q + 5) c4
  have hr5 : 120 * (((q + 5)*(q + 6)*(q + 7)*(q + 8)*(q + 9) / 120) * c5) = (q + 5)*(q + 6)*(q + 7)*(q + 8)*(q + 9) * c5 := by rw [show (q + 5)*(q + 6)*(q + 7)*(q + 8)*(q + 9) = (q + 4 + 1)*(q + 4 + 2)*(q + 4 + 3)*(q + 4 + 4)*(q + 4 + 5) by ring]; exact rf5_div (q + 4) c5
  symm; apply of_mul120; rw [Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, Nat.mul_add 120, hr0, hr1, hr2, hr3, hr4, hr5, h0, h1, h2, h3, h4, h5]; ring

def tabMain0x0 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((506400 + q * (158640 + q * (16560 + q * (576)))) / 6, 0) (cond (Nat.blt i 2) ((533280 + q * (164208 + q * (16848 + q * (576)))) / 6, 0) ((561120 + q * (169872 + q * (17136 + q * (576)))) / 6, 0))) (cond (Nat.blt i 4) ((589920 + q * (175632 + q * (17424 + q * (576)))) / 6, 0) (cond (Nat.blt i 5) ((619680 + q * (181488 + q * (17712 + q * (576)))) / 6, 0) ((650400 + q * (187440 + q * (18000 + q * (576)))) / 6, 0)))))
      quiet)
    (toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i)

theorem tabMain0x0_eq (n i : ℕ) : tabMain0x0 n i = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h3_3 q 16 304 256 506400 158640 16560 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 32 368 176 533280 164208 16848 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 64 400 112 561120 169872 17136 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 112 400 64 589920 175632 17424 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 176 368 32 619680 181488 17712 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 256 304 16 650400 187440 18000 576 rfl rfl rfl rfl) rfl
  · unfold tabMain0x0; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain0x1 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((40320 + q * (19312 + q * (3448 + q * (272 + q * (8))))) / 24, (15409680 + q * (6226888 + q * (942352 + q * (63296 + q * (1592))))) / 24) (cond (Nat.blt i 2) ((131040 + q * (62764 + q * (11206 + q * (884 + q * (26))))) / 24, (16560720 + q * (6588532 + q * (981886 + q * (64964 + q * (1610))))) / 24) ((151200 + q * (72420 + q * (12930 + q * (1020 + q * (30))))) / 24, (17695920 + q * (6927132 + q * (1015914 + q * (66156 + q * (1614))))) / 24))) (cond (Nat.blt i 4) ((120960 + q * (57936 + q * (10344 + q * (816 + q * (24))))) / 24, (18836400 + q * (7252440 + q * (1046160 + q * (67008 + q * (1608))))) / 24) (cond (Nat.blt i 5) ((80640 + q * (38624 + q * (6896 + q * (544 + q * (16))))) / 24, (20024400 + q * (7583960 + q * (1076072 + q * (67792 + q * (1600))))) / 24) ((50400 + q * (24140 + q * (4310 + q * (340 + q * (10))))) / 24, (21281040 + q * (7931444 + q * (1107374 + q * (68644 + q * (1594))))) / 24)))))
      quiet)
    (toneAt 4 n [[(0, 22), (0, 656), (0, 914), (8, 0)], [(0, 48), (0, 850), (0, 712), (26, 0)], [(0, 104), (0, 998), (0, 512), (30, 0)], [(0, 194), (0, 1088), (0, 326), (24, 0)], [(0, 326), (0, 1096), (0, 178), (16, 0)], [(0, 504), (0, 1010), (0, 80), (10, 0)]] i)

theorem tabMain0x1_eq (n i : ℕ) : tabMain0x1 n i = toneAt 4 n [[(0, 22), (0, 656), (0, 914), (8, 0)], [(0, 48), (0, 850), (0, 712), (26, 0)], [(0, 104), (0, 998), (0, 512), (30, 0)], [(0, 194), (0, 1088), (0, 326), (24, 0)], [(0, 326), (0, 1096), (0, 178), (16, 0)], [(0, 504), (0, 1010), (0, 80), (10, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h4_4 q 0 0 0 8 40320 19312 3448 272 8 rfl rfl rfl rfl rfl) (h4_4 q 22 656 914 0 15409680 6226888 942352 63296 1592 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 26 131040 62764 11206 884 26 rfl rfl rfl rfl rfl) (h4_4 q 48 850 712 0 16560720 6588532 981886 64964 1610 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 30 151200 72420 12930 1020 30 rfl rfl rfl rfl rfl) (h4_4 q 104 998 512 0 17695920 6927132 1015914 66156 1614 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 24 120960 57936 10344 816 24 rfl rfl rfl rfl rfl) (h4_4 q 194 1088 326 0 18836400 7252440 1046160 67008 1608 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 16 80640 38624 6896 544 16 rfl rfl rfl rfl rfl) (h4_4 q 326 1096 178 0 20024400 7583960 1076072 67792 1600 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 10 50400 24140 4310 340 10 rfl rfl rfl rfl rfl) (h4_4 q 504 1010 80 0 21281040 7931444 1107374 68644 1594 rfl rfl rfl rfl rfl)
  · unfold tabMain0x1; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain0x2 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((423360360 + q * (217396136 + q * (44641410 + q * (4582240 + q * (235110 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 2) ((460835160 + q * (232659016 + q * (46971750 + q * (4740320 + q * (239130 + q * (4824)))))) / 120, 0) ((500946960 + q * (248717396 + q * (49382070 + q * (4901080 + q * (243150 + q * (4824)))))) / 120, 0))) (cond (Nat.blt i 4) ((543791760 + q * (265590476 + q * (51873330 + q * (5064520 + q * (247170 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 5) ((589530360 + q * (283309936 + q * (54447090 + q * (5230640 + q * (251190 + q * (4824)))))) / 120, 0) ((638263560 + q * (301895456 + q * (57104310 + q * (5399440 + q * (255210 + q * (4824)))))) / 120, 0)))))
      quiet)
    (toneAt 5 n [[(6, 0), (567, 0), (2558, 0), (1589, 0), (104, 0)], [(17, 0), (855, 0), (2698, 0), (1205, 0), (49, 0)], [(46, 0), (1198, 0), (2699, 0), (862, 0), (19, 0)], [(101, 0), (1580, 0), (2561, 0), (576, 0), (6, 0)], [(199, 0), (1959, 0), (2308, 0), (357, 0), (1, 0)], [(352, 0), (2303, 0), (1964, 0), (205, 0)]] i)

theorem tabMain0x2_eq (n i : ℕ) : tabMain0x2 n i = toneAt 5 n [[(6, 0), (567, 0), (2558, 0), (1589, 0), (104, 0)], [(17, 0), (855, 0), (2698, 0), (1205, 0), (49, 0)], [(46, 0), (1198, 0), (2699, 0), (862, 0), (19, 0)], [(101, 0), (1580, 0), (2561, 0), (576, 0), (6, 0)], [(199, 0), (1959, 0), (2308, 0), (357, 0), (1, 0)], [(352, 0), (2303, 0), (1964, 0), (205, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h5_5 q 6 567 2558 1589 104 423360360 217396136 44641410 4582240 235110 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 17 855 2698 1205 49 460835160 232659016 46971750 4740320 239130 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 46 1198 2699 862 19 500946960 248717396 49382070 4901080 243150 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 101 1580 2561 576 6 543791760 265590476 51873330 5064520 247170 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 199 1959 2308 357 1 589530360 283309936 54447090 5230640 251190 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_4 q 352 2303 1964 205 638263560 301895456 57104310 5399440 255210 4824 rfl rfl rfl rfl rfl rfl) rfl
  · unfold tabMain0x2; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain0x3 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 3)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (626400 + q * (259680 + q * (40344 + q * (2784 + q * (72))))) / 24) (cond (Nat.blt i 2) (0, (717600 + q * (287520 + q * (43176 + q * (2880 + q * (72))))) / 24) (0, (818400 + q * (317280 + q * (46104 + q * (2976 + q * (72))))) / 24))))
      quiet)
    (toneAt 4 n [[(0, 0), (0, 20), (0, 44), (0, 8)], [(0, 2), (0, 34), (0, 34), (0, 2)], [(0, 8), (0, 44), (0, 20)]] i)

theorem tabMain0x3_eq (n i : ℕ) : tabMain0x3 n i = toneAt 4 n [[(0, 0), (0, 20), (0, 44), (0, 8)], [(0, 2), (0, 34), (0, 34), (0, 2)], [(0, 8), (0, 44), (0, 20)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|i
  · exact Prod.ext rfl (h4_4 q 0 20 44 8 626400 259680 40344 2784 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 2 34 34 2 717600 287520 43176 2880 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_3 q 8 44 20 818400 317280 46104 2976 72 rfl rfl rfl rfl rfl)
  · unfold tabMain0x3; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain0x4 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 3)
      (let q := n - 9
       (cond (Nat.blt i 1) ((617760 + q * (285576 + q * (52580 + q * (4820 + q * (220 + q * (4)))))) / 120, (6550560 + q * (3535156 + q * (761510 + q * (81850 + q * (4390 + q * (94)))))) / 120) (cond (Nat.blt i 2) ((240240 + q * (101524 + q * (17100 + q * (1435 + q * (60 + q * (1)))))) / 120, (7336440 + q * (3849744 + q * (805860 + q * (84125 + q * (4380 + q * (91)))))) / 120) ((720720 + q * (304572 + q * (51300 + q * (4305 + q * (180 + q * (3)))))) / 120, (9155520 + q * (4606552 + q * (925650 + q * (92855 + q * (4650 + q * (93)))))) / 120))))
      quiet)
    (toneAt 5 n [[(0, 0), (4, 0), (0, 37), (0, 52), (0, 5)], [(1, 0), (0, 1), (0, 56), (0, 33), (0, 1)], [(3, 0), (0, 16), (0, 61), (0, 16)]] i)

theorem tabMain0x4_eq (n i : ℕ) : tabMain0x4 n i = toneAt 5 n [[(0, 0), (4, 0), (0, 37), (0, 52), (0, 5)], [(1, 0), (0, 1), (0, 56), (0, 33), (0, 1)], [(3, 0), (0, 16), (0, 61), (0, 16)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|i
  · exact Prod.ext (h5_5 q 0 4 0 0 0 617760 285576 52580 4820 220 4 rfl rfl rfl rfl rfl rfl) (h5_5 q 0 0 37 52 5 6550560 3535156 761510 81850 4390 94 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext (h5_5 q 1 0 0 0 0 240240 101524 17100 1435 60 1 rfl rfl rfl rfl rfl rfl) (h5_5 q 0 1 56 33 1 7336440 3849744 805860 84125 4380 91 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext (h5_4 q 3 0 0 0 720720 304572 51300 4305 180 3 rfl rfl rfl rfl rfl rfl) (h5_4 q 0 16 61 16 9155520 4606552 925650 92855 4650 93 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain0x4; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain0x5 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 2)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (700920 + q * (360192 + q * (74010 + q * (7600 + q * (390 + q * (8)))))) / 120) (0, (898920 + q * (439792 + q * (85990 + q * (8400 + q * (410 + q * (8)))))) / 120)))
      quiet)
    (toneAt 5 n [[(0, 0), (0, 1), (0, 4), (0, 3)], [(0, 0), (0, 3), (0, 4), (0, 1)]] i)

theorem tabMain0x5_eq (n i : ℕ) : tabMain0x5 n i = toneAt 5 n [[(0, 0), (0, 1), (0, 4), (0, 3)], [(0, 0), (0, 3), (0, 4), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|i
  · exact Prod.ext rfl (h5_4 q 0 1 4 3 700920 360192 74010 7600 390 8 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_4 q 0 3 4 1 898920 439792 85990 8400 410 8 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain0x5; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def evalMain0 (n m : ℕ) : Note :=
  let q0 := m / 6
  let r0 := m % 6
  let c1 := n + 1
  let c2 := c1 * (n + 2) / 2
  let a0 := amplify c2 (tabMain0x0 q0 r0)
  let a1 := amplify c1 (tabMain0x1 q0 r0)
  let a2 := tabMain0x2 q0 r0
  let s0 := (a0.1 + a1.1 + a2.1, a0.2 + a1.2 + a2.2)
  let n3 := 3 * n
  cond (Nat.ble n3 m)
    (     let m3 := m - n3
     let q3 := m3 / 3
     let r3 := m3 % 3
     let a3 := amplify c1 (tabMain0x3 q3 r3)
     let a4 := tabMain0x4 q3 r3
     let s1 := (s0.1 + a3.1 + a4.1, s0.2 + a3.2 + a4.2)
     let n4 := 4 * n
     cond (Nat.ble n4 m)
       (let m4 := m - n4
        let a5 := tabMain0x5 (m4 / 2) (m4 % 2)
        (s1.1 + a5.1, s1.2 + a5.2))
       s1)
    s0

theorem evalMain0_eq (n m : ℕ) : evalMain0 n m = applyChannels n m mainLane0 := by
  unfold evalMain0
  dsimp only
  simp only [tabMain0x0_eq, tabMain0x1_eq, tabMain0x2_eq, tabMain0x3_eq, tabMain0x4_eq, tabMain0x5_eq]
  change _ =
    blend (if 0 * n ≤ m then amplify (chooseFast 2 n) (toneAt 3 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
      (blend (if 0 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
        (blend (if 0 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
          (blend (if 3 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 3 * n) / 3) _ ((m - 3 * n) % 3)) else quiet)
            (blend (if 3 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 3 * n) / 3) _ ((m - 3 * n) % 3)) else quiet)
              (blend (if 4 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 4 * n) / 2) _ ((m - 4 * n) % 2)) else quiet) quiet)))))
  by_cases h3 : 3 * n ≤ m
  · by_cases h4 : 4 * n ≤ m
    · simp only [Nat.ble_eq.mpr h3, Nat.ble_eq.mpr h4, cond_true, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_pos h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
    · simp only [Nat.ble_eq.mpr h3, ble_false h4, cond_true, cond_false, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
  · have h4 : ¬ 4 * n ≤ m := by omega
    simp only [ble_false h3, cond_false, Nat.zero_mul, Nat.zero_le, Nat.sub_zero,
      if_neg h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul, Nat.add_zero]
    ext <;> ring

def tabMain1x0 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((506400 + q * (158640 + q * (16560 + q * (576)))) / 6, 0) (cond (Nat.blt i 2) ((533280 + q * (164208 + q * (16848 + q * (576)))) / 6, 0) ((561120 + q * (169872 + q * (17136 + q * (576)))) / 6, 0))) (cond (Nat.blt i 4) ((589920 + q * (175632 + q * (17424 + q * (576)))) / 6, 0) (cond (Nat.blt i 5) ((619680 + q * (181488 + q * (17712 + q * (576)))) / 6, 0) ((650400 + q * (187440 + q * (18000 + q * (576)))) / 6, 0)))))
      quiet)
    (toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i)

theorem tabMain1x0_eq (n i : ℕ) : tabMain1x0 n i = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h3_3 q 16 304 256 506400 158640 16560 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 32 368 176 533280 164208 16848 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 64 400 112 561120 169872 17136 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 112 400 64 589920 175632 17424 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 176 368 32 619680 181488 17712 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 256 304 16 650400 187440 18000 576 rfl rfl rfl rfl) rfl
  · unfold tabMain1x0; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain1x1 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) (0, (14862960 + q * (6048936 + q * (922344 + q * (62448 + q * (1584))))) / 24) (cond (Nat.blt i 2) (0, (15896400 + q * (6361560 + q * (953832 + q * (63504 + q * (1584))))) / 24) ((10080 + q * (4828 + q * (862 + q * (68 + q * (2))))) / 24, (16993680 + q * (6689668 + q * (986710 + q * (64628 + q * (1586))))) / 24))) (cond (Nat.blt i 4) ((40320 + q * (19312 + q * (3448 + q * (272 + q * (8))))) / 24, (18165840 + q * (7038184 + q * (1021840 + q * (65888 + q * (1592))))) / 24) (cond (Nat.blt i 5) ((40320 + q * (19312 + q * (3448 + q * (272 + q * (8))))) / 24, (19364400 + q * (7383160 + q * (1054912 + q * (66944 + q * (1592))))) / 24) ((30240 + q * (14484 + q * (2586 + q * (204 + q * (6))))) / 24, (20610480 + q * (7734348 + q * (1087650 + q * (67932 + q * (1590))))) / 24)))))
      quiet)
    (toneAt 4 n [[(0, 18), (0, 584), (0, 926), (0, 56)], [(0, 40), (0, 766), (0, 760), (0, 18)], [(0, 88), (0, 914), (0, 584), (2, 0)], [(0, 166), (0, 1016), (0, 410), (8, 0)], [(0, 282), (0, 1048), (0, 262), (8, 0)], [(0, 440), (0, 998), (0, 152), (6, 0)]] i)

theorem tabMain1x1_eq (n i : ℕ) : tabMain1x1 n i = toneAt 4 n [[(0, 18), (0, 584), (0, 926), (0, 56)], [(0, 40), (0, 766), (0, 760), (0, 18)], [(0, 88), (0, 914), (0, 584), (2, 0)], [(0, 166), (0, 1016), (0, 410), (8, 0)], [(0, 282), (0, 1048), (0, 262), (8, 0)], [(0, 440), (0, 998), (0, 152), (6, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext rfl (h4_4 q 18 584 926 56 14862960 6048936 922344 62448 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 40 766 760 18 15896400 6361560 953832 63504 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 2 10080 4828 862 68 2 rfl rfl rfl rfl rfl) (h4_4 q 88 914 584 0 16993680 6689668 986710 64628 1586 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 8 40320 19312 3448 272 8 rfl rfl rfl rfl rfl) (h4_4 q 166 1016 410 0 18165840 7038184 1021840 65888 1592 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 8 40320 19312 3448 272 8 rfl rfl rfl rfl rfl) (h4_4 q 282 1048 262 0 19364400 7383160 1054912 66944 1592 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 6 30240 14484 2586 204 6 rfl rfl rfl rfl rfl) (h4_4 q 440 998 152 0 20610480 7734348 1087650 67932 1590 rfl rfl rfl rfl rfl)
  · unfold tabMain1x1; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain1x2 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((405731160 + q * (210132416 + q * (43519530 + q * (4505260 + q * (233130 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 2) ((441964560 + q * (225014956 + q * (45811050 + q * (4662020 + q * (237150 + q * (4824)))))) / 120, 0) ((480769560 + q * (240679856 + q * (48181890 + q * (4821460 + q * (241170 + q * (4824)))))) / 120, 0))) (cond (Nat.blt i 4) ((522240960 + q * (257146196 + q * (50633010 + q * (4983580 + q * (245190 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 5) ((566537160 + q * (274445416 + q * (53165970 + q * (5148380 + q * (249210 + q * (4824)))))) / 120, 0) ((613757760 + q * (292597076 + q * (55781730 + q * (5315860 + q * (253230 + q * (4824)))))) / 120, 0)))))
      quiet)
    (toneAt 5 n [[(3, 0), (451, 0), (2441, 0), (1787, 0), (142, 0)], [(10, 0), (702, 0), (2650, 0), (1392, 0), (70, 0)], [(30, 0), (1017, 0), (2723, 0), (1025, 0), (29, 0)], [(70, 0), (1384, 0), (2654, 0), (706, 0), (10, 0)], [(145, 0), (1769, 0), (2455, 0), (453, 0), (2, 0)], [(266, 0), (2144, 0), (2144, 0), (270, 0)]] i)

theorem tabMain1x2_eq (n i : ℕ) : tabMain1x2 n i = toneAt 5 n [[(3, 0), (451, 0), (2441, 0), (1787, 0), (142, 0)], [(10, 0), (702, 0), (2650, 0), (1392, 0), (70, 0)], [(30, 0), (1017, 0), (2723, 0), (1025, 0), (29, 0)], [(70, 0), (1384, 0), (2654, 0), (706, 0), (10, 0)], [(145, 0), (1769, 0), (2455, 0), (453, 0), (2, 0)], [(266, 0), (2144, 0), (2144, 0), (270, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h5_5 q 3 451 2441 1787 142 405731160 210132416 43519530 4505260 233130 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 10 702 2650 1392 70 441964560 225014956 45811050 4662020 237150 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 30 1017 2723 1025 29 480769560 240679856 48181890 4821460 241170 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 70 1384 2654 706 10 522240960 257146196 50633010 4983580 245190 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 145 1769 2455 453 2 566537160 274445416 53165970 5148380 249210 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_4 q 266 2144 2144 270 613757760 292597076 55781730 5315860 253230 4824 rfl rfl rfl rfl rfl rfl) rfl
  · unfold tabMain1x2; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain1x3 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 3)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (561600 + q * (239520 + q * (38256 + q * (2712 + q * (72))))) / 24) (cond (Nat.blt i 2) (0, (645840 + q * (265944 + q * (41016 + q * (2808 + q * (72))))) / 24) (0, (739200 + q * (294240 + q * (43872 + q * (2904 + q * (72))))) / 24))))
      quiet)
    (toneAt 4 n [[(0, 0), (0, 8), (0, 50), (0, 14)], [(0, 0), (0, 22), (0, 46), (0, 4)], [(0, 2), (0, 38), (0, 32)]] i)

theorem tabMain1x3_eq (n i : ℕ) : tabMain1x3 n i = toneAt 4 n [[(0, 0), (0, 8), (0, 50), (0, 14)], [(0, 0), (0, 22), (0, 46), (0, 4)], [(0, 2), (0, 38), (0, 32)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|i
  · exact Prod.ext rfl (h4_4 q 0 8 50 14 561600 239520 38256 2712 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 0 22 46 4 645840 265944 41016 2808 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_3 q 2 38 32 739200 294240 43872 2904 72 rfl rfl rfl rfl rfl)
  · unfold tabMain1x3; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain1x4 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) (0, (179879040 + q * (98889200 + q * (21738120 + q * (2388400 + q * (131160 + q * (2880)))))) / 120) (cond (Nat.blt i 2) (0, (196970760 + q * (106335700 + q * (22954260 + q * (2476640 + q * (133560 + q * (2880)))))) / 120) (0, (215337600 + q * (114194960 + q * (24214920 + q * (2566480 + q * (135960 + q * (2880)))))) / 120))) (cond (Nat.blt i 4) (0, (235065000 + q * (122485100 + q * (25521060 + q * (2657920 + q * (138360 + q * (2880)))))) / 120) (cond (Nat.blt i 5) (0, (256195200 + q * (131215120 + q * (26873160 + q * (2750960 + q * (140760 + q * (2880)))))) / 120) (0, (278818200 + q * (140403620 + q * (28272180 + q * (2845600 + q * (143160 + q * (2880)))))) / 120)))))
      quiet)
    (toneAt 5 n [[(0, 0), (0, 32), (0, 744), (0, 1616), (0, 480), (0, 8)], [(0, 0), (0, 67), (0, 977), (0, 1519), (0, 315), (0, 2)], [(0, 0), (0, 128), (0, 1208), (0, 1352), (0, 192)], [(0, 1), (0, 225), (0, 1403), (0, 1147), (0, 104)], [(0, 4), (0, 360), (0, 1552), (0, 912), (0, 52)], [(0, 12), (0, 537), (0, 1625), (0, 683), (0, 23)]] i)

theorem tabMain1x4_eq (n i : ℕ) : tabMain1x4 n i = toneAt 5 n [[(0, 0), (0, 32), (0, 744), (0, 1616), (0, 480), (0, 8)], [(0, 0), (0, 67), (0, 977), (0, 1519), (0, 315), (0, 2)], [(0, 0), (0, 128), (0, 1208), (0, 1352), (0, 192)], [(0, 1), (0, 225), (0, 1403), (0, 1147), (0, 104)], [(0, 4), (0, 360), (0, 1552), (0, 912), (0, 52)], [(0, 12), (0, 537), (0, 1625), (0, 683), (0, 23)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext rfl (h5_6 q 0 32 744 1616 480 8 179879040 98889200 21738120 2388400 131160 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_6 q 0 67 977 1519 315 2 196970760 106335700 22954260 2476640 133560 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 0 128 1208 1352 192 215337600 114194960 24214920 2566480 135960 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 1 225 1403 1147 104 235065000 122485100 25521060 2657920 138360 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 4 360 1552 912 52 256195200 131215120 26873160 2750960 140760 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 12 537 1625 683 23 278818200 140403620 28272180 2845600 143160 2880 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain1x4; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain1x5 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 2)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (522720 + q * (286572 + q * (62630 + q * (6820 + q * (370 + q * (8)))))) / 120) (0, (681120 + q * (354212 + q * (73410 + q * (7580 + q * (390 + q * (8)))))) / 120)))
      quiet)
    (toneAt 5 n [[(0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 6), (0, 2)]] i)

theorem tabMain1x5_eq (n i : ℕ) : tabMain1x5 n i = toneAt 5 n [[(0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 6), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|i
  · exact Prod.ext rfl (h5_4 q 0 0 2 6 522720 286572 62630 6820 370 8 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_4 q 0 0 6 2 681120 354212 73410 7580 390 8 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain1x5; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def evalMain1 (n m : ℕ) : Note :=
  let q0 := m / 6
  let r0 := m % 6
  let c1 := n + 1
  let c2 := c1 * (n + 2) / 2
  let a0 := amplify c2 (tabMain1x0 q0 r0)
  let a1 := amplify c1 (tabMain1x1 q0 r0)
  let a2 := tabMain1x2 q0 r0
  let s0 := (a0.1 + a1.1 + a2.1, a0.2 + a1.2 + a2.2)
  let n3 := 3 * n
  cond (Nat.ble n3 m)
    (     let m3 := m - n3
     let a3 := amplify c1 (tabMain1x3 (m3 / 3) (m3 % 3))
     let a4 := tabMain1x4 (m3 / 6) (m3 % 6)
     let s1 := (s0.1 + a3.1 + a4.1, s0.2 + a3.2 + a4.2)
     let n4 := 4 * n
     cond (Nat.ble n4 m)
       (let m4 := m - n4
        let a5 := tabMain1x5 (m4 / 2) (m4 % 2)
        (s1.1 + a5.1, s1.2 + a5.2))
       s1)
    s0

theorem evalMain1_eq (n m : ℕ) : evalMain1 n m = applyChannels n m mainLane1 := by
  unfold evalMain1
  dsimp only
  simp only [tabMain1x0_eq, tabMain1x1_eq, tabMain1x2_eq, tabMain1x3_eq, tabMain1x4_eq, tabMain1x5_eq]
  change _ =
    blend (if 0 * n ≤ m then amplify (chooseFast 2 n) (toneAt 3 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
      (blend (if 0 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
        (blend (if 0 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
          (blend (if 3 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 3 * n) / 3) _ ((m - 3 * n) % 3)) else quiet)
            (blend (if 3 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 3 * n) / 6) _ ((m - 3 * n) % 6)) else quiet)
              (blend (if 4 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 4 * n) / 2) _ ((m - 4 * n) % 2)) else quiet) quiet)))))
  by_cases h3 : 3 * n ≤ m
  · by_cases h4 : 4 * n ≤ m
    · simp only [Nat.ble_eq.mpr h3, Nat.ble_eq.mpr h4, cond_true, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_pos h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
    · simp only [Nat.ble_eq.mpr h3, ble_false h4, cond_true, cond_false, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
  · have h4 : ¬ 4 * n ≤ m := by omega
    simp only [ble_false h3, cond_false, Nat.zero_mul, Nat.zero_le, Nat.sub_zero,
      if_neg h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul, Nat.add_zero]
    ext <;> ring

def tabMain2x0 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((506400 + q * (158640 + q * (16560 + q * (576)))) / 6, 0) (cond (Nat.blt i 2) ((533280 + q * (164208 + q * (16848 + q * (576)))) / 6, 0) ((561120 + q * (169872 + q * (17136 + q * (576)))) / 6, 0))) (cond (Nat.blt i 4) ((589920 + q * (175632 + q * (17424 + q * (576)))) / 6, 0) (cond (Nat.blt i 5) ((619680 + q * (181488 + q * (17712 + q * (576)))) / 6, 0) ((650400 + q * (187440 + q * (18000 + q * (576)))) / 6, 0)))))
      quiet)
    (toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i)

theorem tabMain2x0_eq (n i : ℕ) : tabMain2x0 n i = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h3_3 q 16 304 256 506400 158640 16560 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 32 368 176 533280 164208 16848 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 64 400 112 561120 169872 17136 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 112 400 64 589920 175632 17424 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 176 368 32 619680 181488 17712 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 256 304 16 650400 187440 18000 576 rfl rfl rfl rfl) rfl
  · unfold tabMain2x0; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain2x1 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) (0, (14356560 + q * (5890296 + q * (905784 + q * (61872 + q * (1584))))) / 24) (cond (Nat.blt i 2) (0, (15363120 + q * (6197352 + q * (936984 + q * (62928 + q * (1584))))) / 24) (0, (16422480 + q * (6514968 + q * (968712 + q * (63984 + q * (1584))))) / 24))) (cond (Nat.blt i 4) (0, (17535600 + q * (6843240 + q * (1000968 + q * (65040 + q * (1584))))) / 24) (cond (Nat.blt i 5) (0, (18704400 + q * (7182360 + q * (1033752 + q * (66096 + q * (1584))))) / 24) ((10080 + q * (4828 + q * (862 + q * (68 + q * (2))))) / 24, (19939920 + q * (7537252 + q * (1067926 + q * (67220 + q * (1586))))) / 24)))))
      quiet)
    (toneAt 4 n [[(0, 14), (0, 512), (0, 938), (0, 120)], [(0, 32), (0, 682), (0, 808), (0, 62)], [(0, 72), (0, 830), (0, 656), (0, 26)], [(0, 138), (0, 944), (0, 494), (0, 8)], [(0, 238), (0, 1000), (0, 346)], [(0, 376), (0, 986), (0, 224), (2, 0)]] i)

theorem tabMain2x1_eq (n i : ℕ) : tabMain2x1 n i = toneAt 4 n [[(0, 14), (0, 512), (0, 938), (0, 120)], [(0, 32), (0, 682), (0, 808), (0, 62)], [(0, 72), (0, 830), (0, 656), (0, 26)], [(0, 138), (0, 944), (0, 494), (0, 8)], [(0, 238), (0, 1000), (0, 346)], [(0, 376), (0, 986), (0, 224), (2, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext rfl (h4_4 q 14 512 938 120 14356560 5890296 905784 61872 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 32 682 808 62 15363120 6197352 936984 62928 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 72 830 656 26 16422480 6514968 968712 63984 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 138 944 494 8 17535600 6843240 1000968 65040 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_3 q 238 1000 346 18704400 7182360 1033752 66096 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext (h4_4 q 0 0 0 2 10080 4828 862 68 2 rfl rfl rfl rfl rfl) (h4_4 q 376 986 224 0 19939920 7537252 1067926 67220 1586 rfl rfl rfl rfl rfl)
  · unfold tabMain2x1; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain2x2 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((388734960 + q * (203066996 + q * (42418350 + q * (4429000 + q * (231150 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 2) ((423760560 + q * (217576156 + q * (44671410 + q * (4584440 + q * (235170 + q * (4824)))))) / 120, 0) ((461293560 + q * (232854656 + q * (47003130 + q * (4742560 + q * (239190 + q * (4824)))))) / 120, 0))) (cond (Nat.blt i 4) ((501427560 + q * (248921456 + q * (49414470 + q * (4903360 + q * (243210 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 5) ((544318560 + q * (265807756 + q * (51906990 + q * (5066840 + q * (247230 + q * (4824)))))) / 120, 0) ((590064960 + q * (283532996 + q * (54481650 + q * (5233000 + q * (251250 + q * (4824)))))) / 120, 0)))))
      quiet)
    (toneAt 5 n [[(1, 0), (352, 0), (2303, 0), (1972, 0), (196, 0)], [(5, 0), (568, 0), (2569, 0), (1580, 0), (102, 0)], [(18, 0), (853, 0), (2708, 0), (1199, 0), (46, 0)], [(46, 0), (1199, 0), (2708, 0), (853, 0), (18, 0)], [(102, 0), (1580, 0), (2569, 0), (568, 0), (5, 0)], [(196, 0), (1972, 0), (2303, 0), (352, 0), (1, 0)]] i)

theorem tabMain2x2_eq (n i : ℕ) : tabMain2x2 n i = toneAt 5 n [[(1, 0), (352, 0), (2303, 0), (1972, 0), (196, 0)], [(5, 0), (568, 0), (2569, 0), (1580, 0), (102, 0)], [(18, 0), (853, 0), (2708, 0), (1199, 0), (46, 0)], [(46, 0), (1199, 0), (2708, 0), (853, 0), (18, 0)], [(102, 0), (1580, 0), (2569, 0), (568, 0), (5, 0)], [(196, 0), (1972, 0), (2303, 0), (352, 0), (1, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h5_5 q 1 352 2303 1972 196 388734960 203066996 42418350 4429000 231150 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 5 568 2569 1580 102 423760560 217576156 44671410 4584440 235170 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 18 853 2708 1199 46 461293560 232854656 47003130 4742560 239190 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 46 1199 2708 853 18 501427560 248921456 49414470 4903360 243210 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 102 1580 2569 568 5 544318560 265807756 51906990 5066840 247230 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 196 1972 2303 352 1 590064960 283532996 54481650 5233000 251250 4824 rfl rfl rfl rfl rfl rfl) rfl
  · unfold tabMain2x2; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain2x3 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 3)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (503280 + q * (220728 + q * (36240 + q * (2640 + q * (72))))) / 24) (cond (Nat.blt i 2) (0, (581040 + q * (245784 + q * (38928 + q * (2736 + q * (72))))) / 24) (0, (667440 + q * (272664 + q * (41712 + q * (2832 + q * (72))))) / 24))))
      quiet)
    (toneAt 4 n [[(0, 0), (0, 2), (0, 44), (0, 26)], [(0, 0), (0, 10), (0, 52), (0, 10)], [(0, 0), (0, 26), (0, 44), (0, 2)]] i)

theorem tabMain2x3_eq (n i : ℕ) : tabMain2x3 n i = toneAt 4 n [[(0, 0), (0, 2), (0, 44), (0, 26)], [(0, 0), (0, 10), (0, 52), (0, 10)], [(0, 0), (0, 26), (0, 44), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|i
  · exact Prod.ext rfl (h4_4 q 0 2 44 26 503280 220728 36240 2640 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 0 10 52 10 581040 245784 38928 2736 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 0 26 44 2 667440 272664 41712 2832 72 rfl rfl rfl rfl rfl)
  · unfold tabMain2x3; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain2x4 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 3)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (5776200 + q * (3161170 + q * (691455 + q * (75560 + q * (4125 + q * (90)))))) / 120) (cond (Nat.blt i 2) (0, (6908400 + q * (3647690 + q * (769785 + q * (81160 + q * (4275 + q * (90)))))) / 120) (0, (8211600 + q * (4188310 + q * (853815 + q * (86960 + q * (4425 + q * (90)))))) / 120))))
      quiet)
    (toneAt 5 n [[(0, 0), (0, 1), (0, 25), (0, 52), (0, 12)], [(0, 0), (0, 4), (0, 41), (0, 41), (0, 4)], [(0, 0), (0, 12), (0, 52), (0, 25), (0, 1)]] i)

theorem tabMain2x4_eq (n i : ℕ) : tabMain2x4 n i = toneAt 5 n [[(0, 0), (0, 1), (0, 25), (0, 52), (0, 12)], [(0, 0), (0, 4), (0, 41), (0, 41), (0, 4)], [(0, 0), (0, 12), (0, 52), (0, 25), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|i
  · exact Prod.ext rfl (h5_5 q 0 1 25 52 12 5776200 3161170 691455 75560 4125 90 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 0 4 41 41 4 6908400 3647690 769785 81160 4275 90 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 0 12 52 25 1 8211600 4188310 853815 86960 4425 90 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain2x4; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain2x5 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) (0, (108974160 + q * (61240896 + q * (13758930 + q * (1544760 + q * (86670 + q * (1944)))))) / 120) (cond (Nat.blt i 2) (0, (119559240 + q * (65955096 + q * (14545710 + q * (1603080 + q * (88290 + q * (1944)))))) / 120) (0, (130974840 + q * (70941396 + q * (15362190 + q * (1662480 + q * (89910 + q * (1944)))))) / 120))) (cond (Nat.blt i 4) (0, (143220960 + q * (76199796 + q * (16208370 + q * (1722960 + q * (91530 + q * (1944)))))) / 120) (cond (Nat.blt i 5) (0, (156391560 + q * (81750456 + q * (17085330 + q * (1784520 + q * (93150 + q * (1944)))))) / 120) (0, (170486760 + q * (87593376 + q * (17993070 + q * (1847160 + q * (94770 + q * (1944)))))) / 120)))))
      quiet)
    (toneAt 5 n [[(0, 0), (0, 6), (0, 336), (0, 1107), (0, 480), (0, 15)], [(0, 0), (0, 15), (0, 480), (0, 1107), (0, 336), (0, 6)], [(0, 0), (0, 37), (0, 635), (0, 1050), (0, 221), (0, 1)], [(0, 0), (0, 72), (0, 801), (0, 936), (0, 135)], [(0, 0), (0, 135), (0, 936), (0, 801), (0, 72)], [(0, 1), (0, 221), (0, 1050), (0, 635), (0, 37)]] i)

theorem tabMain2x5_eq (n i : ℕ) : tabMain2x5 n i = toneAt 5 n [[(0, 0), (0, 6), (0, 336), (0, 1107), (0, 480), (0, 15)], [(0, 0), (0, 15), (0, 480), (0, 1107), (0, 336), (0, 6)], [(0, 0), (0, 37), (0, 635), (0, 1050), (0, 221), (0, 1)], [(0, 0), (0, 72), (0, 801), (0, 936), (0, 135)], [(0, 0), (0, 135), (0, 936), (0, 801), (0, 72)], [(0, 1), (0, 221), (0, 1050), (0, 635), (0, 37)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext rfl (h5_6 q 0 6 336 1107 480 15 108974160 61240896 13758930 1544760 86670 1944 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_6 q 0 15 480 1107 336 6 119559240 65955096 14545710 1603080 88290 1944 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_6 q 0 37 635 1050 221 1 130974840 70941396 15362190 1662480 89910 1944 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 0 72 801 936 135 143220960 76199796 16208370 1722960 91530 1944 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 0 135 936 801 72 156391560 81750456 17085330 1784520 93150 1944 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 1 221 1050 635 37 170486760 87593376 17993070 1847160 94770 1944 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain2x5; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def evalMain2 (n m : ℕ) : Note :=
  let q0 := m / 6
  let r0 := m % 6
  let c1 := n + 1
  let c2 := c1 * (n + 2) / 2
  let a0 := amplify c2 (tabMain2x0 q0 r0)
  let a1 := amplify c1 (tabMain2x1 q0 r0)
  let a2 := tabMain2x2 q0 r0
  let s0 := (a0.1 + a1.1 + a2.1, a0.2 + a1.2 + a2.2)
  let n3 := 3 * n
  cond (Nat.ble n3 m)
    (     let m3 := m - n3
     let q3 := m3 / 3
     let r3 := m3 % 3
     let a3 := amplify c1 (tabMain2x3 q3 r3)
     let a4 := tabMain2x4 q3 r3
     let s1 := (s0.1 + a3.1 + a4.1, s0.2 + a3.2 + a4.2)
     let n4 := 4 * n
     cond (Nat.ble n4 m)
       (let m4 := m - n4
        let a5 := tabMain2x5 (m4 / 6) (m4 % 6)
        (s1.1 + a5.1, s1.2 + a5.2))
       s1)
    s0

theorem evalMain2_eq (n m : ℕ) : evalMain2 n m = applyChannels n m mainLane2 := by
  unfold evalMain2
  dsimp only
  simp only [tabMain2x0_eq, tabMain2x1_eq, tabMain2x2_eq, tabMain2x3_eq, tabMain2x4_eq, tabMain2x5_eq]
  change _ =
    blend (if 0 * n ≤ m then amplify (chooseFast 2 n) (toneAt 3 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
      (blend (if 0 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
        (blend (if 0 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
          (blend (if 3 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 3 * n) / 3) _ ((m - 3 * n) % 3)) else quiet)
            (blend (if 3 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 3 * n) / 3) _ ((m - 3 * n) % 3)) else quiet)
              (blend (if 4 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 4 * n) / 6) _ ((m - 4 * n) % 6)) else quiet) quiet)))))
  by_cases h3 : 3 * n ≤ m
  · by_cases h4 : 4 * n ≤ m
    · simp only [Nat.ble_eq.mpr h3, Nat.ble_eq.mpr h4, cond_true, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_pos h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
    · simp only [Nat.ble_eq.mpr h3, ble_false h4, cond_true, cond_false, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
  · have h4 : ¬ 4 * n ≤ m := by omega
    simp only [ble_false h3, cond_false, Nat.zero_mul, Nat.zero_le, Nat.sub_zero,
      if_neg h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul, Nat.add_zero]
    ext <;> ring

def tabMain3x0 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((506400 + q * (158640 + q * (16560 + q * (576)))) / 6, 0) (cond (Nat.blt i 2) ((533280 + q * (164208 + q * (16848 + q * (576)))) / 6, 0) ((561120 + q * (169872 + q * (17136 + q * (576)))) / 6, 0))) (cond (Nat.blt i 4) ((589920 + q * (175632 + q * (17424 + q * (576)))) / 6, 0) (cond (Nat.blt i 5) ((619680 + q * (181488 + q * (17712 + q * (576)))) / 6, 0) ((650400 + q * (187440 + q * (18000 + q * (576)))) / 6, 0)))))
      quiet)
    (toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i)

theorem tabMain3x0_eq (n i : ℕ) : tabMain3x0 n i = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h3_3 q 16 304 256 506400 158640 16560 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 32 368 176 533280 164208 16848 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 64 400 112 561120 169872 17136 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 112 400 64 589920 175632 17424 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 176 368 32 619680 181488 17712 576 rfl rfl rfl rfl) rfl
  · exact Prod.ext (h3_3 q 256 304 16 650400 187440 18000 576 rfl rfl rfl rfl) rfl
  · unfold tabMain3x0; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain3x1 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) (0, (13850160 + q * (5731656 + q * (889224 + q * (61296 + q * (1584))))) / 24) (cond (Nat.blt i 2) (0, (14829840 + q * (6033144 + q * (920136 + q * (62352 + q * (1584))))) / 24) (0, (15861360 + q * (6345096 + q * (951576 + q * (63408 + q * (1584))))) / 24))) (cond (Nat.blt i 4) (0, (16945680 + q * (6667608 + q * (983544 + q * (64464 + q * (1584))))) / 24) (cond (Nat.blt i 5) (0, (18084720 + q * (7000872 + q * (1016040 + q * (65520 + q * (1584))))) / 24) (0, (19279440 + q * (7344984 + q * (1049064 + q * (66576 + q * (1584))))) / 24)))))
      quiet)
    (toneAt 4 n [[(0, 10), (0, 440), (0, 950), (0, 184)], [(0, 24), (0, 598), (0, 856), (0, 106)], [(0, 56), (0, 746), (0, 728), (0, 54)], [(0, 110), (0, 872), (0, 578), (0, 24)], [(0, 194), (0, 952), (0, 430), (0, 8)], [(0, 312), (0, 974), (0, 296), (0, 2)]] i)

theorem tabMain3x1_eq (n i : ℕ) : tabMain3x1 n i = toneAt 4 n [[(0, 10), (0, 440), (0, 950), (0, 184)], [(0, 24), (0, 598), (0, 856), (0, 106)], [(0, 56), (0, 746), (0, 728), (0, 54)], [(0, 110), (0, 872), (0, 578), (0, 24)], [(0, 194), (0, 952), (0, 430), (0, 8)], [(0, 312), (0, 974), (0, 296), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext rfl (h4_4 q 10 440 950 184 13850160 5731656 889224 61296 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 24 598 856 106 14829840 6033144 920136 62352 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 56 746 728 54 15861360 6345096 951576 63408 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 110 872 578 24 16945680 6667608 983544 64464 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 194 952 430 8 18084720 7000872 1016040 65520 1584 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 312 974 296 2 19279440 7344984 1049064 66576 1584 rfl rfl rfl rfl rfl)
  · unfold tabMain3x1; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain3x2 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) ((372371760 + q * (196199876 + q * (41337870 + q * (4353460 + q * (229170 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 2) ((406223160 + q * (210342616 + q * (43552830 + q * (4507580 + q * (233190 + q * (4824)))))) / 120, 0) ((442518960 + q * (225241796 + q * (45845790 + q * (4664380 + q * (237210 + q * (4824)))))) / 120, 0))) (cond (Nat.blt i 4) ((481351560 + q * (240916256 + q * (48217710 + q * (4823860 + q * (241230 + q * (4824)))))) / 120, 0) (cond (Nat.blt i 5) ((522874560 + q * (257396956 + q * (50670150 + q * (4986020 + q * (245250 + q * (4824)))))) / 120, 0) ((567185160 + q * (274703216 + q * (53204070 + q * (5150860 + q * (249270 + q * (4824)))))) / 120, 0)))))
      quiet)
    (toneAt 5 n [[(0, 0), (270, 0), (2144, 0), (2144, 0), (266, 0)], [(2, 0), (453, 0), (2455, 0), (1769, 0), (145, 0)], [(10, 0), (706, 0), (2654, 0), (1384, 0), (70, 0)], [(29, 0), (1025, 0), (2723, 0), (1017, 0), (30, 0)], [(70, 0), (1392, 0), (2650, 0), (702, 0), (10, 0)], [(142, 0), (1787, 0), (2441, 0), (451, 0), (3, 0)]] i)

theorem tabMain3x2_eq (n i : ℕ) : tabMain3x2 n i = toneAt 5 n [[(0, 0), (270, 0), (2144, 0), (2144, 0), (266, 0)], [(2, 0), (453, 0), (2455, 0), (1769, 0), (145, 0)], [(10, 0), (706, 0), (2654, 0), (1384, 0), (70, 0)], [(29, 0), (1025, 0), (2723, 0), (1017, 0), (30, 0)], [(70, 0), (1392, 0), (2650, 0), (702, 0), (10, 0)], [(142, 0), (1787, 0), (2441, 0), (451, 0), (3, 0)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext (h5_5 q 0 270 2144 2144 266 372371760 196199876 41337870 4353460 229170 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 2 453 2455 1769 145 406223160 210342616 43552830 4507580 233190 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 10 706 2654 1384 70 442518960 225241796 45845790 4664380 237210 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 29 1025 2723 1017 30 481351560 240916256 48217710 4823860 241230 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 70 1392 2650 702 10 522874560 257396956 50670150 4986020 245250 4824 rfl rfl rfl rfl rfl rfl) rfl
  · exact Prod.ext (h5_5 q 142 1787 2441 451 3 567185160 274703216 53204070 5150860 249270 4824 rfl rfl rfl rfl rfl rfl) rfl
  · unfold tabMain3x2; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain3x3 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 3)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (451008 + q * (203256 + q * (34296 + q * (2568 + q * (72))))) / 24) (cond (Nat.blt i 2) (0, (522720 + q * (226992 + q * (36912 + q * (2664 + q * (72))))) / 24) (0, (602640 + q * (252504 + q * (39624 + q * (2760 + q * (72))))) / 24))))
      quiet)
    (toneAt 4 n [[(0, 0), (0, 0), (0, 32), (0, 38), (0, 2)], [(0, 0), (0, 4), (0, 46), (0, 22)], [(0, 0), (0, 14), (0, 50), (0, 8)]] i)

theorem tabMain3x3_eq (n i : ℕ) : tabMain3x3 n i = toneAt 4 n [[(0, 0), (0, 0), (0, 32), (0, 38), (0, 2)], [(0, 0), (0, 4), (0, 46), (0, 22)], [(0, 0), (0, 14), (0, 50), (0, 8)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|i
  · exact Prod.ext rfl (h4_5 q 0 0 32 38 2 451008 203256 34296 2568 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 0 4 46 22 522720 226992 36912 2664 72 rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h4_4 q 0 14 50 8 602640 252504 39624 2760 72 rfl rfl rfl rfl rfl)
  · unfold tabMain3x3; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain3x4 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 6)
      (let q := n - 9
       (cond (Nat.blt i 3) (cond (Nat.blt i 1) (0, (174974760 + q * (96730220 + q * (21381660 + q * (2362240 + q * (130440 + q * (2880)))))) / 120) (cond (Nat.blt i 2) (0, (191697120 + q * (104055760 + q * (22584600 + q * (2450000 + q * (132840 + q * (2880)))))) / 120) (0, (209674080 + q * (111789620 + q * (23831820 + q * (2539360 + q * (135240 + q * (2880)))))) / 120))) (cond (Nat.blt i 4) (0, (228988800 + q * (119949680 + q * (25124280 + q * (2630320 + q * (137640 + q * (2880)))))) / 120) (cond (Nat.blt i 5) (0, (249685800 + q * (128545180 + q * (26462460 + q * (2722880 + q * (140040 + q * (2880)))))) / 120) (0, (271852800 + q * (137594480 + q * (27847320 + q * (2817040 + q * (142440 + q * (2880)))))) / 120)))))
      quiet)
    (toneAt 5 n [[(0, 0), (0, 23), (0, 683), (0, 1625), (0, 537), (0, 12)], [(0, 0), (0, 52), (0, 912), (0, 1552), (0, 360), (0, 4)], [(0, 0), (0, 104), (0, 1147), (0, 1403), (0, 225), (0, 1)], [(0, 0), (0, 192), (0, 1352), (0, 1208), (0, 128)], [(0, 2), (0, 315), (0, 1519), (0, 977), (0, 67)], [(0, 8), (0, 480), (0, 1616), (0, 744), (0, 32)]] i)

theorem tabMain3x4_eq (n i : ℕ) : tabMain3x4 n i = toneAt 5 n [[(0, 0), (0, 23), (0, 683), (0, 1625), (0, 537), (0, 12)], [(0, 0), (0, 52), (0, 912), (0, 1552), (0, 360), (0, 4)], [(0, 0), (0, 104), (0, 1147), (0, 1403), (0, 225), (0, 1)], [(0, 0), (0, 192), (0, 1352), (0, 1208), (0, 128)], [(0, 2), (0, 315), (0, 1519), (0, 977), (0, 67)], [(0, 8), (0, 480), (0, 1616), (0, 744), (0, 32)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|_|_|_|_|i
  · exact Prod.ext rfl (h5_6 q 0 23 683 1625 537 12 174974760 96730220 21381660 2362240 130440 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_6 q 0 52 912 1552 360 4 191697120 104055760 22584600 2450000 132840 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_6 q 0 104 1147 1403 225 1 209674080 111789620 23831820 2539360 135240 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 0 192 1352 1208 128 228988800 119949680 25124280 2630320 137640 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 2 315 1519 977 67 249685800 128545180 26462460 2722880 140040 2880 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 8 480 1616 744 32 271852800 137594480 27847320 2817040 142440 2880 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain3x4; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def tabMain3x5 (n i : ℕ) : Note :=
  cond (Nat.ble 9 n)
    (cond (Nat.blt i 2)
      (let q := n - 9
       (cond (Nat.blt i 1) (0, (292320 + q * (180332 + q * (44310 + q * (5420 + q * (330 + q * (8)))))) / 120) (0, (393120 + q * (228612 + q * (52930 + q * (6100 + q * (350 + q * (8)))))) / 120)))
      quiet)
    (toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 0), (0, 6), (0, 2)]] i)

theorem tabMain3x5_eq (n i : ℕ) : tabMain3x5 n i = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 0), (0, 6), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|_|_|_|q
  all_goals try rfl
  rcases i with _|_|i
  · exact Prod.ext rfl (h5_5 q 0 0 0 2 6 292320 180332 44310 5420 330 8 rfl rfl rfl rfl rfl rfl)
  · exact Prod.ext rfl (h5_5 q 0 0 0 6 2 393120 228612 52930 6100 350 8 rfl rfl rfl rfl rfl rfl)
  · unfold tabMain3x5; rw [show Nat.ble 9 (q + 9) = true from rfl, cond_true, blt_false (by omega), cond_false]; rfl

def evalMain3 (n m : ℕ) : Note :=
  let q0 := m / 6
  let r0 := m % 6
  let c1 := n + 1
  let c2 := c1 * (n + 2) / 2
  let a0 := amplify c2 (tabMain3x0 q0 r0)
  let a1 := amplify c1 (tabMain3x1 q0 r0)
  let a2 := tabMain3x2 q0 r0
  let s0 := (a0.1 + a1.1 + a2.1, a0.2 + a1.2 + a2.2)
  let n3 := 3 * n
  cond (Nat.ble n3 m)
    (     let m3 := m - n3
     let a3 := amplify c1 (tabMain3x3 (m3 / 3) (m3 % 3))
     let a4 := tabMain3x4 (m3 / 6) (m3 % 6)
     let s1 := (s0.1 + a3.1 + a4.1, s0.2 + a3.2 + a4.2)
     let n4 := 4 * n
     cond (Nat.ble n4 m)
       (let m4 := m - n4
        let a5 := tabMain3x5 (m4 / 2) (m4 % 2)
        (s1.1 + a5.1, s1.2 + a5.2))
       s1)
    s0

theorem evalMain3_eq (n m : ℕ) : evalMain3 n m = applyChannels n m mainLane3 := by
  unfold evalMain3
  dsimp only
  simp only [tabMain3x0_eq, tabMain3x1_eq, tabMain3x2_eq, tabMain3x3_eq, tabMain3x4_eq, tabMain3x5_eq]
  change _ =
    blend (if 0 * n ≤ m then amplify (chooseFast 2 n) (toneAt 3 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
      (blend (if 0 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
        (blend (if 0 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 0 * n) / 6) _ ((m - 0 * n) % 6)) else quiet)
          (blend (if 3 * n ≤ m then amplify (chooseFast 1 n) (toneAt 4 ((m - 3 * n) / 3) _ ((m - 3 * n) % 3)) else quiet)
            (blend (if 3 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 3 * n) / 6) _ ((m - 3 * n) % 6)) else quiet)
              (blend (if 4 * n ≤ m then amplify (chooseFast 0 n) (toneAt 5 ((m - 4 * n) / 2) _ ((m - 4 * n) % 2)) else quiet) quiet)))))
  by_cases h3 : 3 * n ≤ m
  · by_cases h4 : 4 * n ≤ m
    · simp only [Nat.ble_eq.mpr h3, Nat.ble_eq.mpr h4, cond_true, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_pos h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
    · simp only [Nat.ble_eq.mpr h3, ble_false h4, cond_true, cond_false, Nat.zero_mul, Nat.zero_le,
        Nat.sub_zero, if_pos h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul,
        Nat.add_zero]
      ext <;> ring
  · have h4 : ¬ 4 * n ≤ m := by omega
    simp only [ble_false h3, cond_false, Nat.zero_mul, Nat.zero_le, Nat.sub_zero,
      if_neg h3, if_neg h4, if_true, chooseFast, blend, amplify, quiet, one_mul, Nat.add_zero]
    ext <;> ring

end Aster71.Biv
end
