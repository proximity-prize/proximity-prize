import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option Elab.async false
set_option autoImplicit false

namespace KoalaAnchor6974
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

/-- For 179691 agreements (`H = 33833`), every positive-overhead model admits the smaller reserve. -/
theorem excluded_179691 {w e s f u z book : ℕ}
    (hw : 1 ≤ w) (he : e + s ≤ 33833) (hu : u + s + z ≤ 33833)
    (ho : (w : ℤ) ≤ (e : ℤ) - f - s)
    (hb : book ≤ (2130706433 + 1) * s + u + 262144 + 1) :
    book ≤ 36043030316606 := by
  exact excluded_le_of_overhead (f := f) he hu (w := 1) (by omega) hb

theorem positive_anchor_saving :
    72088191077501 - 36043030316606 = 36045160760895 := by decide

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

theorem book_cap_179691 {u : Words} {D : Finset I} (M : ModelAt 33833 u D)
    (book : Finset K) (du : ℕ) (hw : 1 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33833)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 36043030316606 :=
  book_cap_model (w := 1) M book du hw hh hb

theorem book_cap_179691_2256 {u : Words} {D : Finset I} (M : ModelAt 33833 u D)
    (book : Finset K) (du : ℕ) (hw : 2256 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33833)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33639593460182 :=
  book_cap_model (w := 2256) M book du hw hh hb

theorem book_cap_179691_2291 {u : Words} {D : Finset I} (M : ModelAt 33833 u D)
    (book : Finset K) (du : ℕ) (hw : 2291 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33833)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33603371450821 :=
  book_cap_model (w := 2291) M book du hw hh hb

theorem book_cap_179691_2646 {u : Words} {D : Finset I} (M : ModelAt 33833 u D)
    (book : Finset K) (du : ℕ) (hw : 2646 ≤ M.overhead)
    (hh : du + amplitudeDegree M.A₀ M.A₁ + D.card ≤ 33833)
    (hb : book.card ≤ (2130706433 + 1) * amplitudeDegree M.A₀ M.A₁ + du + 262144 + 1) :
    book.card ≤ 33224105705747 :=
  book_cap_model (w := 2646) M book du hw hh hb

theorem m_cap_1_budget :
    274808324221823203 + 36043030316606 + 72088190796308 = 274916455442936117 := by decide

theorem m_cap_2256_budget :
    274810727658679627 + 33639593460182 + 72088190796308 = 274916455442936117 := by decide

theorem m_cap_2291_budget :
    274810763880688988 + 33603371450821 + 72088190796308 = 274916455442936117 := by decide

theorem m_cap_2646_budget :
    274811143146434062 + 33224105705747 + 72088190796308 = 274916455442936117 := by decide

end KoalaAnchor6974
