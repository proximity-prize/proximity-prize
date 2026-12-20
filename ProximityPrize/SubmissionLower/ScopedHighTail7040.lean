import ProximityPrize.SubmissionLower.ScopedHighTailBudget7040
import ProximityPrize.SubmissionLower.ScopedClose7040
import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W12
import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W13
import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W14
import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W15
import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000

namespace Koala7039

open Koala7000.MiddleBanks
open Koala7000.Cascade26A
open Koala7000.Anchor25QCert (Ceiling)
open Koala7000.Closing (WindowBound)
open Koala7014.ReverseCheck (middleCap xPlan)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

theorem high_tail_window_of_budget {W : WindowCert} (dims : windowCheck W = true)
    (funding : HighTailFunding W)
    (cover : ∀ {u del} (M : P1.ModelAt 35115 u del),
      W.lo ≤ M.overhead.toNat → M.overhead.toNat ≤ W.hi → ScopedCover M W)
    (budget : ScopedBudget39 W) (isolated : IsolatedJet22JSpec7014) : WindowBound W.lo W.hi middleCap := by
  intro u del M Γ F hlo hhi
  have h349 : 349 ≤ M.overhead := by have := funding.lo; omega
  have h3349 : M.overhead ≤ 3349 := by have := funding.hi; omega
  have hl : W.lo ≤ M.overhead.toNat := by omega
  have hh : M.overhead.toNat ≤ W.hi := by omega
  obtain ⟨banks⟩ := middle_banks_of_checks W dims M F h349 h3349 hl hh
  exact Koala7000.MiddleWindow7000.scoped_middle_from_banks isolated M F h349 h3349 W
    (cover M hl hh) banks budget

theorem high_tail_window {W : WindowCert} (dims : windowCheck W = true)
    (funding : HighTailFunding W) (quotes : HighTailQuotes W) (projected : HighTailProjections)
    (isolated : IsolatedJet22JSpec7014) : WindowBound W.lo W.hi middleCap :=
  high_tail_window_of_budget dims funding (fun M hl hh => high_tail_cover quotes M hl hh)
    (high_tail_budget funding quotes projected) isolated

/-- The two checked support bands used by windows twelve through sixteen. -/
structure HighTailRatedBooks (lateCap : Ceiling := (384,129,62,4200000)) : Prop where
  early : HighTailRatedGroup 2901 3100 44 14 6 6093272
  late : HighTailRatedGroup 3101 3349 45 14 6 6201544 lateCap

theorem w12_high_tail_funding : HighTailFunding win704012 where
  lo := by decide
  hi := by decide
  band := Or.inl (by decide)
  sizes := w12_sizes
  plain := scopedStages12_pay0
  twoSmall := scopedStages12_pay1
  twoWide := scopedStages12_pay2
  twoLarge := scopedStages12_pay3
  twoEarlyEight := fun _ => scopedStages12_pay4
  twoLateEight := by intro h; change 3001 ≤ 2901 at h; omega
  threeShort := scopedStages12_pay5
  threeEarlyNine := fun _ => scopedStages12_pay6
  threeLateNine := by intro h; change 3001 ≤ 2901 at h; omega
  threeSix := by intro h; change 3201 ≤ 3000 at h; omega
  threeLong := by intro h; change 3201 ≤ 3000 at h; omega

theorem w12_fractional_middle {cap : Ceiling} (books : HighTailRatedBooks cap) (projected : HighTailProjections)
    (isolated : IsolatedJet22JSpec7014) : WindowBound 2901 3000 middleCap :=
  high_tail_window w12_window_dimensions w12_high_tail_funding
    (high_tail_quotes_from_group books.early
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    projected isolated

theorem w13_high_tail_funding : HighTailFunding win704013 where
  lo := by decide
  hi := by decide
  band := Or.inr (by decide)
  sizes := w13_sizes
  plain := scopedStages13_pay0
  twoSmall := scopedStages13_pay1
  twoWide := scopedStages13_pay2
  twoLarge := scopedStages13_pay3
  twoEarlyEight := by intro h; change 3100 ≤ 3000 at h; omega
  twoLateEight := fun _ => scopedStages13_pay4
  threeShort := scopedStages13_pay5
  threeEarlyNine := by intro h; change 3100 ≤ 3000 at h; omega
  threeLateNine := fun _ => scopedStages13_pay6
  threeSix := by intro h; change 3201 ≤ 3100 at h; omega
  threeLong := by intro h; change 3201 ≤ 3100 at h; omega

theorem w13_fractional_middle {cap : Ceiling} (books : HighTailRatedBooks cap) (projected : HighTailProjections)
    (isolated : IsolatedJet22JSpec7014) : WindowBound 3001 3100 middleCap :=
  high_tail_window w13_window_dimensions w13_high_tail_funding
    (high_tail_quotes_from_group books.early
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    projected isolated

theorem w14_high_tail_funding : HighTailFunding win704014 where
  lo := by decide
  hi := by decide
  band := Or.inr (by decide)
  sizes := w14_sizes
  plain := scopedStages14_pay0
  twoSmall := scopedStages14_pay1
  twoWide := scopedStages14_pay2
  twoLarge := scopedStages14_pay3
  twoEarlyEight := by intro h; change 3200 ≤ 3000 at h; omega
  twoLateEight := fun _ => scopedStages14_pay4
  threeShort := scopedStages14_pay5
  threeEarlyNine := by intro h; change 3200 ≤ 3000 at h; omega
  threeLateNine := fun _ => scopedStages14_pay6
  threeSix := by intro h; change 3201 ≤ 3200 at h; omega
  threeLong := by intro h; change 3201 ≤ 3200 at h; omega

theorem w14_fractional_middle {cap : Ceiling} (books : HighTailRatedBooks cap)
    (ceiling : scopedPlainCeiling (xPlan win704014) = cap) (projected : HighTailProjections)
    (isolated : IsolatedJet22JSpec7014) : WindowBound 3101 3200 middleCap :=
  high_tail_window w14_window_dimensions w14_high_tail_funding
    (high_tail_quotes_from_group books.late
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ceiling)
    projected isolated

theorem w15_high_tail_funding : HighTailFunding win704015 where
  lo := by decide
  hi := by decide
  band := Or.inr (by decide)
  sizes := w15_sizes
  plain := scopedStages15_pay0
  twoSmall := scopedStages15_pay1
  twoWide := scopedStages15_pay2
  twoLarge := scopedStages15_pay3
  twoEarlyEight := by intro h; change 3280 ≤ 3000 at h; omega
  twoLateEight := fun _ => scopedStages15_pay4
  threeShort := scopedStages15_pay5
  threeEarlyNine := by intro h; change 3280 ≤ 3000 at h; omega
  threeLateNine := fun _ => scopedStages15_pay7
  threeSix := fun _ => scopedStages15_pay6
  threeLong := fun _ => scopedStages15_pay8

theorem w15_fractional_middle {cap : Ceiling} (books : HighTailRatedBooks cap)
    (ceiling : scopedPlainCeiling (xPlan win704015) = cap) (projected : HighTailProjections)
    (isolated : IsolatedJet22JSpec7014) : WindowBound 3201 3280 middleCap :=
  high_tail_window w15_window_dimensions w15_high_tail_funding
    (high_tail_quotes_from_group books.late
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ceiling)
    projected isolated

theorem w16_high_tail_funding : HighTailFunding win704016 where
  lo := by decide
  hi := by decide
  band := Or.inr (by decide)
  sizes := w16_sizes
  plain := scopedStages16_pay0
  twoSmall := scopedStages16_pay1
  twoWide := scopedStages16_pay2
  twoLarge := scopedStages16_pay3
  twoEarlyEight := by intro h; change 3349 ≤ 3000 at h; omega
  twoLateEight := fun _ => scopedStages16_pay4
  threeShort := scopedStages16_pay5
  threeEarlyNine := by intro h; change 3349 ≤ 3000 at h; omega
  threeLateNine := fun _ => scopedStages16_pay7
  threeSix := fun _ => scopedStages16_pay6
  threeLong := fun _ => scopedStages16_pay8

theorem w16_fractional_middle {cap : Ceiling} (books : HighTailRatedBooks cap)
    (ceiling : scopedPlainCeiling (xPlan win704016) = cap) (projected : HighTailProjections)
    (isolated : IsolatedJet22JSpec7014) : WindowBound 3281 3349 middleCap :=
  high_tail_window w16_window_dimensions w16_high_tail_funding
    (high_tail_quotes_from_group books.late
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ceiling)
    projected isolated

theorem high_tail_fractional_middle_of_windows
    (w12 : WindowBound 2901 3000 middleCap) (w13 : WindowBound 3001 3100 middleCap)
    (w14 : WindowBound 3101 3200 middleCap) (w15 : WindowBound 3201 3280 middleCap)
    (w16 : WindowBound 3281 3349 middleCap) : WindowBound 2901 3349 middleCap := by
  intro u del M Γ F hlo hhi
  by_cases h12 : M.overhead ≤ 3000
  · exact w12 u del M Γ F hlo h12
  by_cases h13 : M.overhead ≤ 3100
  · exact w13 u del M Γ F (by omega) h13
  by_cases h14 : M.overhead ≤ 3200
  · exact w14 u del M Γ F (by omega) h14
  by_cases h15 : M.overhead ≤ 3280
  · exact w15 u del M Γ F (by omega) h15
  exact w16 u del M Γ F (by omega) hhi

structure HighTailCeilings (cap : Ceiling) : Prop where
  w14 : scopedPlainCeiling (xPlan win704014) = cap
  w15 : scopedPlainCeiling (xPlan win704015) = cap
  w16 : scopedPlainCeiling (xPlan win704016) = cap

theorem high_tail_fractional_middle {cap : Ceiling} (books : HighTailRatedBooks cap)
    (ceilings : HighTailCeilings cap) (projected : HighTailProjections) (isolated : IsolatedJet22JSpec7014) : WindowBound 2901 3349 middleCap :=
  high_tail_fractional_middle_of_windows
    (w12_fractional_middle books projected isolated) (w13_fractional_middle books projected isolated)
    (w14_fractional_middle books ceilings.w14 projected isolated) (w15_fractional_middle books ceilings.w15 projected isolated)
    (w16_fractional_middle books ceilings.w16 projected isolated)

#print axioms high_tail_fractional_middle

end Koala7039
