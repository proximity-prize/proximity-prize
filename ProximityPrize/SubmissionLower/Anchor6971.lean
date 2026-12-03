import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option Elab.async false
set_option autoImplicit false

namespace KoalaAnchor
open P1

/-- A direction with positive overhead restricts the degree of its amplitude.
The same restriction bounds the number of excluded slopes. -/
theorem excluded_le_of_overhead {p H n w e s f u z book : ℕ}
    (hmodel : e + s ≤ H) (hheight : u + s + z ≤ H)
    (hover : (w : ℤ) ≤ (e : ℤ) - f - s)
    (hbook : book ≤ (p + 1) * s + u + n + 1) :
    book ≤ p * ((H - w) / 2) + H + n + 1 := by
  have hs : s ≤ (H - w) / 2 := by omega
  have hp := Nat.mul_le_mul_left p hs
  rw [Nat.add_mul, one_mul] at hbook
  omega

/-- For 179720 agreements, every positive-overhead model admits the smaller reserve. -/
theorem excluded_179720 {w e s f u z book : ℕ}
    (hw : 1 ≤ w) (he : e + s ≤ 33775) (hu : u + s + z ≤ 33775)
    (ho : (w : ℤ) ≤ (e : ℤ) - f - s)
    (hb : book ≤ (2130706433 + 1) * s + u + 262144 + 1) :
    book ≤ 35981239829991 := by
  have h := excluded_le_of_overhead (f := f) he hu (w := 1) (by omega) hb
  exact h

theorem positive_anchor_saving :
    71964610104271 - 35981239829991 = 35983370274280 := by decide

/-- The anchored model bounds the amplitude degree twice when its overhead is positive. -/
theorem twice_amplitude_le {H w : ℕ} {u : Words} {D : Finset I}
    (M : ModelAt H u D) (hw : (w : ℤ) ≤ M.overhead) :
    2 * amplitudeDegree M.A₀ M.A₁ + w ≤ H := by
  have hm := M.height_bound
  change (w : ℤ) ≤ (M.E.natDegree : ℤ) - M.factor.natDegree -
    amplitudeDegree M.A₀ M.A₁ at hw
  omega

theorem book_cap_model {H w : ℕ} {u : Words} {D : Finset I}
    (M : ModelAt H u D) (book : Finset K) (du : ℕ)
    (hw : (w : ℤ) ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ H)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 2130706433 * ((H - w) / 2) + H + 262144 + 1 := by
  exact excluded_le_of_overhead (f := M.factor.natDegree) M.height_bound hh hw hb

theorem book_cap_179720 {u : Words} {D : Finset I} (M : ModelAt 33775 u D)
    (book : Finset K) (du : ℕ) (hw : 1 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33775)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 35981239829991 := by
  exact book_cap_model (w := 1) M book du hw hh hb

theorem book_cap_179720_2295 {u : Words} {D : Finset I} (M : ModelAt 33775 u D)
    (book : Finset K) (du : ℕ) (hw : 2295 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33775)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33537319551340 := by
  exact book_cap_model (w := 2295) M book du hw hh hb

theorem book_cap_179720_2330 {u : Words} {D : Finset I} (M : ModelAt 33775 u D)
    (book : Finset K) (du : ℕ) (hw : 2330 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33775)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33498966835546 := by
  exact book_cap_model (w := 2330) M book du hw hh hb

theorem book_cap_179720_2580 {u : Words} {D : Finset I} (M : ModelAt 33775 u D)
    (book : Finset K) (du : ℕ) (hw : 2580 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33775)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33232628531421 := by
  exact book_cap_model (w := 2580) M book du hw hh hb

theorem m_cap_1_budget :
    274815260609362299 + 35981239829991 + 71964609823223 = 274923206459015513 := by decide

theorem m_cap_2295_budget :
    274817704529640950 + 33537319551340 + 71964609823223 = 274923206459015513 := by decide

theorem m_cap_2330_budget :
    274817742882356744 + 33498966835546 + 71964609823223 = 274923206459015513 := by decide

theorem m_cap_2580_budget :
    274818009220660869 + 33232628531421 + 71964609823223 = 274923206459015513 := by decide

end KoalaAnchor
