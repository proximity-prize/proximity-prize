import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option Elab.async false
set_option autoImplicit false

namespace KoalaAnchor6973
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

/-- For 179701 agreements (`H = 33813`), every positive-overhead model admits the smaller reserve. -/
theorem excluded_179701 {w e s f u z book : ℕ}
    (hw : 1 ≤ w) (he : e + s ≤ 33813) (hu : u + s + z ≤ 33813)
    (ho : (w : ℤ) ≤ (e : ℤ) - f - s)
    (hb : book ≤ (2130706433 + 1) * s + u + 262144 + 1) :
    book ≤ 36021723252256 := by
  exact excluded_le_of_overhead (f := f) he hu (w := 1) (by omega) hb

theorem positive_anchor_saving :
    72045576948801 - 36021723252256 = 36023853696545 := by decide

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
    book.card ≤ 2130706433 * ((H - w) / 2) + H + 262144 + 1 :=
  excluded_le_of_overhead (f := M.factor.natDegree) M.height_bound hh hw hb

theorem book_cap_179701 {u : Words} {D : Finset I} (M : ModelAt 33813 u D)
    (book : Finset K) (du : ℕ) (hw : 1 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33813)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 36021723252256 :=
  book_cap_model (w := 1) M book du hw hh hb

theorem book_cap_179701_2283 {u : Words} {D : Finset I} (M : ModelAt 33813 u D)
    (book : Finset K) (du : ℕ) (hw : 2283 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33813)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33590587212203 :=
  book_cap_model (w := 2283) M book du hw hh hb

theorem book_cap_179701_2316 {u : Words} {D : Finset I} (M : ModelAt 33813 u D)
    (book : Finset K) (du : ℕ) (hw : 2316 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33813)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33554365202842 :=
  book_cap_model (w := 2316) M book du hw hh hb

theorem book_cap_179701_2351 {u : Words} {D : Finset I} (M : ModelAt 33813 u D)
    (book : Finset K) (du : ℕ) (hw : 2351 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33813)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33518143193481 :=
  book_cap_model (w := 2351) M book du hw hh hb

theorem book_cap_179701_2601 {u : Words} {D : Finset I} (M : ModelAt 33813 u D)
    (book : Finset K) (du : ℕ) (hw : 2601 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33813)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33251804889356 :=
  book_cap_model (w := 2601) M book du hw hh hb

theorem m_cap_1_budget :
    274809619550450860 + 36021723252256 + 72045576667658 = 274917686850370774 := by decide

theorem m_cap_2283_budget :
    274812050686490913 + 33590587212203 + 72045576667658 = 274917686850370774 := by decide

theorem m_cap_2316_budget :
    274812086908500274 + 33554365202842 + 72045576667658 = 274917686850370774 := by decide

theorem m_cap_2351_budget :
    274812123130509635 + 33518143193481 + 72045576667658 = 274917686850370774 := by decide

theorem m_cap_2601_budget :
    274812389468813760 + 33251804889356 + 72045576667658 = 274917686850370774 := by decide

end KoalaAnchor6973
