import ProximityPrize.SubmissionLower.Z6969Pack0556
namespace Koala6978.ShaveS2Core
def squareBox (U : ℕ) : Fin 2 → ℕ := ![U / 2, U / 2]

@[simp] theorem squareBox_zero (U : ℕ) : squareBox U 0 = U / 2 := rfl
@[simp] theorem squareBox_one (U : ℕ) : squareBox U 1 = U / 2 := rfl

theorem squareBox_sum_le (U : ℕ) : squareBox U 0 + squareBox U 1 ≤ U := by
  simp only [squareBox_zero, squareBox_one]
  omega

theorem square_area_eq (U : ℕ) : KoalaRect.area (squareBox U) = (U / 2 + 1) ^ 2 := by
  simp [KoalaRect.area, squareBox, pow_two]

theorem square_pole_ratio_mul_eq (u : ℕ) :
    (2 * (u + 1)) * (2 * u + 2) = 4 * (u + 1) ^ 2 := by
  ring

theorem nat_amgm_two (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

theorem square_slot_survival_nat (u a b S : ℕ)
    (ha : a ≤ u + 1) (hb : b ≤ u + 1) (hS : S ≤ a + b) :
    4 * ((u + 1 - a) * (u + 1 - b)) ≤ (2 * (u + 1) - S) ^ 2 := by
  have hsum : (u + 1 - a) + (u + 1 - b) ≤ 2 * (u + 1) - S := by omega
  exact (nat_amgm_two (u + 1 - a) (u + 1 - b)).trans (Nat.pow_le_pow_left hsum 2)

end Koala6978.ShaveS2Core
