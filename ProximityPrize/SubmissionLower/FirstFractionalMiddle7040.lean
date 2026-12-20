import ProximityPrize.SubmissionLower.FirstFractionalSchedule7040
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.EarlyRatedQuote7040

set_option Elab.async false
set_option autoImplicit false

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
open Koala7000.MiddleWindow7000 (middle_from_banks)
open Koala7000.Closing (WindowBound)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

private theorem early_budget {W : WindowCert} (scope : ScopedLow W) (hlh : W.lo ≤ W.hi)
    (sizes : sizeOK W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (schedule : feasible W .plain 50000000000) : Budget39 W := by
  obtain ⟨weight, copy, init, amount⟩ := sizes
  refine ⟨weight, copy, init, amount, schedule, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hA carrier p hp terminal _ _
  have hshort : W.hi ≤ 2600 := scope.separated
  exact menu_settled_with carrier terminal (by
      refine ⟨?_, ?_⟩
      · intro h; have := h.2; omega
      · omega)
    (Or.inr ⟨scope.xPlan, by simp [priceCap, not_lt_of_ge hshort]⟩)

theorem low_fractional_window {W : WindowCert} (isolated : IsolatedJet22JSpec7014)
    (scope : ScopedLow W) (start : 349 ≤ W.lo) (dimensions : windowCheck W = true)
    (sizes : sizeOK W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (schedule : feasible W .plain 50000000000) :
    WindowBound W.lo W.hi middleCap := by
  intro u del M Γ F hlo hhi
  have hl : W.lo ≤ M.overhead.toNat := by omega
  have hh : M.overhead.toNat ≤ W.hi := by omega
  have h349 : 349 ≤ M.overhead := by omega
  have he := scope.separated
  have h3349 : M.overhead ≤ 3349 := by omega
  obtain ⟨banks⟩ := middle_banks_of_checks W dimensions M F h349 h3349 hl hh
  exact middle_from_banks isolated M F h349 h3349 W (Or.inr scope) banks
    (early_budget scope (by omega) sizes schedule)

private theorem first_book {W : WindowCert} (hhi : W.hi ≤ 875)
    (hSupport : rowEightSupport W ≤ 1892681)
    (hRank : (W.ones 8).w / ((W.ones 8).g + 1) ≤ 4) : ScopedLow W where
  separated := hhi.trans (by decide)
  covers hlo _ hle hH hr _ :=
    Koala7000.Anchor25QCert.Early7040.early_quote_within hlo (hle.trans hhi)
      (hH.trans hSupport) (hr.trans hRank)

theorem first_fractional_middle (isolated : IsolatedJet22JSpec7014) :
    WindowBound 349 500 middleCap :=
  low_fractional_window (W := win704001) isolated
    (first_book (by decide) (by unfold rowEightSupport; decide +kernel) (by decide))
    (by decide) first_window_dimensions first_window_sizes first_window_schedule

theorem early_fractional_middle (isolated : IsolatedJet22JSpec7014) :
    WindowBound 349 875 middleCap := by
  have second : WindowBound 501 650 middleCap :=
    low_fractional_window (W := win704002) isolated
      (first_book (by decide) (by unfold rowEightSupport; decide +kernel) (by decide))
      (by decide) w2_window_dimensions second_window_sizes second_window_schedule
  have third : WindowBound 651 875 middleCap :=
    low_fractional_window (W := win704003) isolated
      (first_book (by decide) (by unfold rowEightSupport; decide +kernel) (by decide))
      (by decide) w3_window_dimensions third_window_sizes third_window_schedule
  intro u del M Γ F hlo hhi
  by_cases h₁ : M.overhead ≤ 500
  · exact first_fractional_middle isolated u del M Γ F hlo h₁
  by_cases h₂ : M.overhead ≤ 650
  · exact second u del M Γ F (by omega) h₂
  · exact third u del M Γ F (by omega) hhi

#print axioms first_fractional_middle
#print axioms early_fractional_middle

end Koala7039
