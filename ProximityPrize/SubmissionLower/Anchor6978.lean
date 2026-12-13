import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option Elab.async false
set_option autoImplicit false

namespace KoalaAnchor6978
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

/-- For 179623 agreements (`H = 33969`), every positive-overhead model has the smaller reserve. -/
theorem excluded_179652 {w e s f u z book : ℕ}
    (hw : 1 ≤ w) (he : e + s ≤ 33969) (hu : u + s + z ≤ 33969)
    (ho : (w : ℤ) ≤ (e : ℤ) - f - s)
    (hb : book ≤ (2130706433 + 1) * s + u + 262144 + 1) :
    book ≤ 36187918354186 := by
  exact excluded_le_of_overhead (f := f) he hu (w := 1) (by omega) hb

theorem positive_anchor_saving :
    72377967152661 - 36187918354186 = 36190048798475 := by decide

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

theorem book_cap_179652 {u : Words} {D : Finset I} (M : ModelAt 33969 u D)
    (book : Finset K) (du : ℕ) (hw : 1 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33969)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 36187918354186 :=
  book_cap_model (w := 1) M book du hw hh hb

theorem book_cap_179652_2388 {u : Words} {D : Finset I} (M : ModelAt 33969 u D)
    (book : Finset K) (du : ℕ) (hw : 2388 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33969)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33643854873184 :=
  book_cap_model (w := 2388) M book du hw hh hb

theorem book_cap_179652_2429 {u : Words} {D : Finset I} (M : ModelAt 33969 u D)
    (book : Finset K) (du : ℕ) (hw : 2429 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33969)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33601240744524 :=
  book_cap_model (w := 2429) M book du hw hh hb

theorem book_cap_179652_2581 {u : Words} {D : Finset I} (M : ModelAt 33969 u D)
    (book : Finset K) (du : ℕ) (hw : 2581 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33969)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33439307055616 :=
  book_cap_model (w := 2581) M book du hw hh hb

theorem book_cap_179652_2734 {u : Words} {D : Finset I} (M : ModelAt 33969 u D)
    (book : Finset K) (du : ℕ) (hw : 2734 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33969)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33275242660275 :=
  book_cap_model (w := 2734) M book du hw hh hb

theorem m_cap_1_budget :
    274791259735935939 + 36187918354186 + 72377966871128 = 274899825621161253 := by decide

theorem m_cap_2388_budget :
    274793803799416941 + 33643854873184 + 72377966871128 = 274899825621161253 := by decide

theorem m_cap_2429_budget :
    274793846413545601 + 33601240744524 + 72377966871128 = 274899825621161253 := by decide

theorem m_cap_2581_budget :
    274794008347234509 + 33439307055616 + 72377966871128 = 274899825621161253 := by decide

theorem m_cap_2734_budget :
    274794172411629850 + 33275242660275 + 72377966871128 = 274899825621161253 := by decide

end KoalaAnchor6978
