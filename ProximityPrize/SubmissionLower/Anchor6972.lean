import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option Elab.async false
set_option autoImplicit false

namespace KoalaAnchor6972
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

/-- For 179711 agreements (`H = 33793`), every positive-overhead model admits the smaller reserve. -/
theorem excluded_179711 {w e s f u z book : ℕ}
    (hw : 1 ≤ w) (he : e + s ≤ 33793) (hu : u + s + z ≤ 33793)
    (ho : (w : ℤ) ≤ (e : ℤ) - f - s)
    (hb : book ≤ (2130706433 + 1) * s + u + 262144 + 1) :
    book ≤ 36000416187906 := by
  exact excluded_le_of_overhead (f := f) he hu (w := 1) (by omega) hb

theorem positive_anchor_saving :
    72002962820101 - 36000416187906 = 36002546632195 := by decide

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

theorem book_cap_179711 {u : Words} {D : Finset I} (M : ModelAt 33793 u D)
    (book : Finset K) (du : ℕ) (hw : 1 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33793)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 36000416187906 :=
  book_cap_model (w := 1) M book du hw hh hb

theorem book_cap_179711_2283 {u : Words} {D : Finset I} (M : ModelAt 33793 u D)
    (book : Finset K) (du : ℕ) (hw : 2283 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33793)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33569280147853 :=
  book_cap_model (w := 2283) M book du hw hh hb

theorem book_cap_179711_2316 {u : Words} {D : Finset I} (M : ModelAt 33793 u D)
    (book : Finset K) (du : ℕ) (hw : 2316 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33793)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33533058138492 :=
  book_cap_model (w := 2316) M book du hw hh hb

theorem book_cap_179711_2351 {u : Words} {D : Finset I} (M : ModelAt 33793 u D)
    (book : Finset K) (du : ℕ) (hw : 2351 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33793)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33496836129131 :=
  book_cap_model (w := 2351) M book du hw hh hb

theorem book_cap_179711_2601 {u : Words} {D : Finset I} (M : ModelAt 33793 u D)
    (book : Finset K) (du : ℕ) (hw : 2601 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33793)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33230497825006 :=
  book_cap_model (w := 2601) M book du hw hh hb

theorem m_cap_1_budget :
    274809789025449991 + 36000416187906 + 72002962539008 = 274917792404176905 := by decide

theorem m_cap_2283_budget :
    274812220161490044 + 33569280147853 + 72002962539008 = 274917792404176905 := by decide

theorem m_cap_2316_budget :
    274812256383499405 + 33533058138492 + 72002962539008 = 274917792404176905 := by decide

theorem m_cap_2351_budget :
    274812292605508766 + 33496836129131 + 72002962539008 = 274917792404176905 := by decide

theorem m_cap_2601_budget :
    274812558943812891 + 33230497825006 + 72002962539008 = 274917792404176905 := by decide

end KoalaAnchor6972
