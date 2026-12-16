import ProximityPrize.SubmissionLower.RowsH

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Koala6980.Filtration

open K1 (I p)
open Research6969

def extraNat (a s : ℕ) : ℕ :=
  (2*a-1)*2130706435*s + ((2*a*s)^2+2*a^2)*(2+390451) +
    (2*(a-1)*s+a^3)*152451378764

theorem extra_le (a s : ℕ) : extra a s ≤ (extraNat a s : ℚ) := by
  have hp : MarkedAdaptive.price (Fintype.card I) 133690 179516 =
      (70092062720 : ℚ) / 179516 := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2^18)]
    unfold MarkedAdaptive.price
    norm_num
  have hc : MarkedAdaptive.price (Fintype.card I) 133690 179516 ≤ 390451 := by
    rw [hp]; norm_num
  have hc2 : MarkedAdaptive.price (Fintype.card I) 133690 179516 ^ 2 ≤ 152451378764 := by
    rw [hp]; norm_num
  unfold extra extraNat
  have h1 := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (((2*a*s)^2+a^2 : ℕ) : ℚ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hc2
    (show 0 ≤ ((2*(a-1)*s+a^3 : ℕ) : ℚ) by positivity)
  refine (add_le_add (add_le_add le_rfl h1) h2).trans ?_
  rw [show p+1 = 2130706434 by decide]
  push_cast
  nlinarith [sq_nonneg (a : ℚ)]

end Koala6980.Filtration
