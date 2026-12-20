import ProximityPrize.SubmissionLower.ScopedHighTailW14Eleven7040

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

namespace Koala7039

open Koala7000.Anchor25QCert
open Koala7000.Closing (WindowBound)
open Koala7000.MiddleBanks
open Koala7000.Cascade26A
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.ReverseCheck (xPlan middleCap)
open Koala7024

/-- The W14 degree-eleven triad is paid by projection, so this table omits that quote. -/
structure HighTailLateBankBooks : Prop where
  regular : ∀ {m d r h H : ℕ}, 3101 ≤ m → m ≤ 3349 → H ≤ 6084920 →
    d ≤ 44 → r ≤ 14 → h ≤ 6 → ¬exceptional ((d,0,h,r),0) →
      QuoteWithin true m d r h H (390,132,64,4500000)
  cheap : ∀ {m d r h H : ℕ}, 3101 ≤ m → m ≤ 3349 → H ≤ 6084920 →
    HighTailCheap m d r h → (d ≠ 11 ∨ r ≠ 3) →
      QuoteWithin true m d r h H (390,132,64,4500000)

structure HighTailW14Fit : Prop where
  support : rowEightSupport (xPlan win704014) ≤ 6084920
  degree : (win704014.ones 8).D / ((win704014.ones 8).g + 1) ≤ 44

private theorem booksAfterW14 (late : HighTailLateBankBooks) :
    HighTailRatedGroup 3201 3349 44 14 6 6084920 (390,132,64,4500000) where
  regular := fun hLo hHi hH hd hr hh regular => late.regular (by omega) hHi hH hd hr hh regular
  cheap := by
    intro m d r h H hLo hHi hH cheap
    apply late.cheap (by omega) hHi hH cheap
    unfold HighTailCheap at cheap
    omega

private theorem w14_late_bank_regular (late : HighTailLateBankBooks) (fit : HighTailW14Fit)
    (ceiling : scopedPlainCeiling (xPlan win704014) = (390,132,64,4500000))
    {m : ℕ} (hl : win704014.lo ≤ m) (hh : m ≤ win704014.hi) (x)
    (regular : ¬exceptional x) :
    LocalQuote (xPlan win704014) m x (scopedPlainCeiling (xPlan win704014)) := by
  intro H hH hd hr hu
  change QuoteWithin true m x.1.1 x.1.2.2.2 x.1.2.2.1 H (scopedPlainCeiling (xPlan win704014))
  rw [ceiling]
  change 3101 ≤ m at hl
  change m ≤ 3200 at hh
  refine late.regular hl (by omega) (hH.trans fit.support) (hd.trans fit.degree)
    (hr.trans (by decide)) (hu.trans (by decide)) ?_
  simpa only [exceptional,bonus,wideCase] using regular

private theorem w14_late_bank_cheap (late : HighTailLateBankBooks) (fit : HighTailW14Fit)
    (ceiling : scopedPlainCeiling (xPlan win704014) = (390,132,64,4500000))
    {m : ℕ} (hl : win704014.lo ≤ m) (hh : m ≤ win704014.hi) (x)
    (cheap : HighTailCheap m x.1.1 x.1.2.2.2 x.1.2.2.1) (other : x.1.1 ≠ 11 ∨ x.1.2.2.2 ≠ 3) :
    LocalQuote (xPlan win704014) m x (scopedPlainCeiling (xPlan win704014)) := by
  intro H hH _ _ _
  change QuoteWithin true m x.1.1 x.1.2.2.2 x.1.2.2.1 H (scopedPlainCeiling (xPlan win704014))
  rw [ceiling]
  change 3101 ≤ m at hl
  change m ≤ 3200 at hh
  exact late.cheap hl (by omega) (hH.trans fit.support) cheap other

theorem high_tail_fractional_middle_late_bank
    (early : HighTailRatedGroup 2901 3100 44 14 6 6093272) (late : HighTailLateBankBooks)
    (ceilings : HighTailCeilings (390,132,64,4500000)) (fit14 : HighTailW14Fit)
    (projected : HighTailProjections) (isolated : IsolatedJet22JSpec7014) :
    WindowBound 2901 3349 middleCap := by
  apply high_tail_fractional_middle_of_windows
  · exact high_tail_window w12_window_dimensions w12_high_tail_funding
      (high_tail_quotes_from_group early (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)) projected isolated
  · exact high_tail_window w13_window_dimensions w13_high_tail_funding
      (high_tail_quotes_from_group early (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)) projected isolated
  · exact w14_fractional_middle_with_eleven (w14_late_bank_regular late fit14 ceilings.w14)
      (w14_late_bank_cheap late fit14 ceilings.w14) projected isolated
  · exact high_tail_window w15_window_dimensions w15_high_tail_funding
      (high_tail_quotes_from_group (booksAfterW14 late) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ceilings.w15) projected isolated
  · exact high_tail_window w16_window_dimensions w16_high_tail_funding
      (high_tail_quotes_from_group (booksAfterW14 late) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) ceilings.w16) projected isolated

#print axioms high_tail_fractional_middle_late_bank

end Koala7039
