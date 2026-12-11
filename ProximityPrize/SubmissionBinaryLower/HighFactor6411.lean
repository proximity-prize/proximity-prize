import ProximityPrize.SubmissionBinaryLower.Headroom
import ProximityPrize.SubmissionBinaryLower.B6401Params

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryHighFactor6411
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6402DimensionBudget

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

abbrev A6411 : ℕ := 1482028
abbrev m : ℕ := 130
abbrev s : ℕ := 89
abbrev W : ℕ := 2 * m * A6411 - 1
abbrev minWF : ℕ := 5 * wY - 1
abbrev maxWF : ℕ := 5872020
abbrev n3Cap6411 : ℕ := 14592
abbrev delay (q : ℕ) : ℕ := q * max (W / (wY - 1)) (s + 2 * m)

theorem local_cofactor {q k : ℕ} (hq : q = 1 ∨ q = 2) (hk : k ≤ 3) :
    localSize (m - 3) (s - 1) q (delay q) ≤ localSize (m - k) (s - 1) q (delay q) := by
  rcases hq with rfl | rfl <;> interval_cases k <;> decide +kernel

theorem local_cofactor_le2 {q j : ℕ} (hq : q = 1 ∨ q = 2) (hj : j ≤ 2) :
    localSize (m - 2) (s - 1) q (delay q) ≤ localSize (m - j) (s - 1) q (delay q) := by
  rcases hq with rfl | rfl <;> interval_cases j <;> decide +kernel

def surplus (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H + delay q) - sourceSize wY (W - minWF) (s - 1) q (delay q)
    - (N : ℤ) * (localSize m s q (H + delay q) - localSize (m - 3) (s - 1) q (delay q))

theorem slope_nonneg :
    (0 : ℤ) ≤ (varsKerDExact wY W s : ℤ) - (N : ℤ) * rankKerD m s := by
  decide +kernel

/-- Upgraded `(m = 130, s = 89)` high-factor ticket clears BOTH `q = 1` and `q = 2` at `64.11`
(`A = 1482028`), rescuing the `(116, 79)` failure at `q = 2`. -/
theorem scalar {q H : ℕ} (hq : q = 1 ∨ q = 2) (hH : 106 * q + 1 ≤ H) : 0 < surplus q H := by
  have start : 0 < surplus q (106 * q + 1) := by
    rcases hq with rfl | rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s : ℤ) - (N : ℤ) * rankKerD m s
  have step : surplus q H = surplus q (106 * q + 1) + slope * ((H : ℤ) - (106 * q + 1 : ℕ)) := by
    unfold surplus slope sourceSize localSize
    push_cast
    ring
  rw [step]
  have h : (0 : ℤ) ≤ (H : ℤ) - (106 * q + 1 : ℕ) := sub_nonneg.mpr (by exact_mod_cast hH)
  exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)

def sparseSurplus (q H : ℕ) : ℤ :=
  sourceSize wY W s q (H + delay q) - sourceSize wY (W - minWF) (s - 1) q (delay q) -
    ((N : ℤ) - n3Cap6411) * (localSize m s q (H + delay q) - localSize (m - 2) (s - 1) q (delay q)) -
    (n3Cap6411 : ℤ) * (localSize m s q (H + delay q) - localSize (m - 3) (s - 1) q (delay q))

/-- Upgraded `(m = 130, s = 89)` sparse height cut clears `H ≥ 40*q` at `n3 ≤ 14592` (`64.11`). -/
theorem sparse_scalar {q H : ℕ} (hq : q = 1 ∨ q = 2) (high : 40 * q ≤ H) :
    0 < sparseSurplus q H := by
  have start : 0 < sparseSurplus q (40 * q) := by
    rcases hq with rfl | rfl <;> decide +kernel
  let slope : ℤ := (varsKerDExact wY W s : ℤ) - (N : ℤ) * rankKerD m s
  have changeH : sparseSurplus q H = sparseSurplus q (40 * q) + slope * ((H : ℤ) - (40 * q : ℕ)) := by
    unfold sparseSurplus slope sourceSize localSize
    push_cast
    ring
  rw [changeH]
  exact add_pos_of_pos_of_nonneg start
    (mul_nonneg slope_nonneg (sub_nonneg.mpr (by exact_mod_cast high)))

end ProximityPrize.SubmissionBinaryLower.BinaryHighFactor6411
