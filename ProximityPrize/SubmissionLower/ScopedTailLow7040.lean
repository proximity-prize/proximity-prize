import ProximityPrize.SubmissionLower.ScopedClose7040
import ProximityPrize.SubmissionLower.ScopedFunding7040
import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W8
import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W9
import ProximityPrize.SubmissionLower.RegularTailRatedQuote7040
import ProximityPrize.SubmissionLower.TailLowRatedQuote7040
import ProximityPrize.SubmissionLower.ProjectionTableLo7039
import ProximityPrize.SubmissionLower.ScaledRange7039P6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

namespace Koala7039

open Finset MvPolynomial
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7000.MiddleBanks Koala7000.Cascade26A Koala7000.Anchor25QCert
open Koala7000.Closing (WindowBound)
open Koala7000.MiddleWindow7000 (scoped_middle_from_banks)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact
open Koala7039.Projection
open scoped Classical

noncomputable section

theorem scoped_window {W : WindowCert} (isolated : IsolatedJet22JSpec7014)
    (start : 349 ≤ W.lo) (finish : W.hi ≤ 3349) (dimensions : windowCheck W = true)
    (budget : ScopedBudget39 W)
    (regular : ∀ m, W.lo ≤ m → m ≤ W.hi → ∀ x, ¬exceptional x →
      LocalQuote (xPlan W) m x (scopedPlainCeiling (xPlan W))) :
    WindowBound W.lo W.hi middleCap := by
  intro u del M Γ F hlo hhi
  have hl : W.lo ≤ M.overhead.toNat := by omega
  have hh : M.overhead.toNat ≤ W.hi := by omega
  have h349 : 349 ≤ M.overhead := by omega
  have h3349 : M.overhead ≤ 3349 := by omega
  obtain ⟨banks⟩ := middle_banks_of_checks W dimensions M F h349 h3349 hl hh
  exact scoped_middle_from_banks isolated M F h349 h3349 W
    (Or.inr (regular M.overhead.toNat hl hh)) banks budget

private theorem low_tail_budget {W : WindowCert} (lo : 2031 ≤ W.lo) (hi : W.hi ≤ 2600)
    (support : rowEightSupport W ≤ 5573316)
    (sizes : sizeOK W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (plain : scopedFeasible W .plain 50000000000)
    (two : scopedFeasible W .four 52500000000000000)
    (three : scopedFeasible W (.custom 7 2 3) 67700000000000000) : ScopedBudget39 W := by
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hpIrred hp _ he
  have hmLo := lo.trans hl
  have hmHi := hh.trans hi
  let x := exactClass4 p
  change exceptional x at he
  by_cases cheap : TailLow7040.CheapProfile x.1.1 x.1.2.2.2 x.1.2.2.1
  · apply scoped_menu_settled_with b hp
    refine Or.inr ?_
    intro H hH _ _ _
    have hcap : H ≤ 6000000 := (hH.trans support).trans (by decide)
    simpa [priceCap, scopedPlainCeiling, xPlan, hi, not_lt_of_ge hi] using
      quoteWithin_of_quote hcap (TailLow7040.cheap_quote (by omega) hmHi cheap)
  have hc := chamber4_exactClass4 p
  change Chamber4 x.1 at hc
  unfold Chamber4 at hc
  have ha := hp.a
  change 1 ≤ x.2 at ha
  have hmax := hp.maxA
  have hS : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
  have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
    fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
  unfold exceptional bonus wideCase at he
  unfold TailLow7040.CheapProfile at cheap
  by_cases hr : x.1.2.2.2 = 2
  · have hu : x.1.2.2.1 = 1 := by omega
    have hd : x.1.1 ≤ 8 := by omega
    have pencil : Pencil p 8 x.2 := by
      refine ⟨hpIrred, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩
      · rw [degreeOf_eq_sup]; exact hu
      · refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
        change x.1.2.1 ≤ 2
        omega
    refine scoped_paid_settled b two ?_ ?_
    · change leClass4 Reserve.four.loss x
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected2031_8 (by omega) hhi hmLo hmHi pencil rfl ha hmax hS hv
  · have hu : x.1.2.2.1 = 1 := by omega
    have hr3 : x.1.2.2.2 = 3 := by omega
    have hd : x.1.1 ≤ 9 := by omega
    have triad : Triad p 9 x.2 := by
      refine ⟨hpIrred, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), hr3, by omega⟩
      · rw [degreeOf_eq_sup]; exact hu
      · refine ⟨⟨hd, ?_, hu.le, hr3.le⟩, le_rfl⟩
        change x.1.2.1 ≤ 3
        omega
    refine scoped_paid_settled b three ?_ ?_
    · change leClass4 (Reserve.custom 7 2 3).loss x
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact Cases.projected2031_9 (by omega) hhi hmLo hmHi triad rfl ha hmax hS hv

private theorem low_tail_regular {W : WindowCert} (lo : 2031 ≤ W.lo) (hi : W.hi ≤ 2600)
    (support : rowEightSupport W ≤ 5573316) (m : ℕ) (hl : W.lo ≤ m) (hh : m ≤ W.hi)
    (x : Class4) (hx : ¬exceptional x) :
    LocalQuote (xPlan W) m x (scopedPlainCeiling (xPlan W)) := by
  intro H hH _ _ _
  have regular : RegularTail7040.Regular x.1.1 x.1.2.2.2 x.1.2.2.1 := by
    unfold RegularTail7040.Regular
    unfold exceptional bonus wideCase at hx
    omega
  simpa [scopedPlainCeiling, xPlan, hi, not_lt_of_ge hi] using
    RegularTail7040.regular_quote_within (lo.trans hl) (hh.trans hi) (hH.trans support) regular

theorem fractional_low_tail (isolated : IsolatedJet22JSpec7014) : WindowBound 2031 2600 middleCap := by
  have w8 := scoped_window isolated (W := win704008) (by decide) (by decide)
    w8_window_dimensions (low_tail_budget (by decide) (by decide)
      (by unfold rowEightSupport; decide +kernel) w8_sizes scopedStages8_pay0 scopedStages8_pay1 scopedStages8_pay2)
    (low_tail_regular (by decide) (by decide) (by unfold rowEightSupport; decide +kernel))
  have w9 := scoped_window isolated (W := win704009) (by decide) (by decide)
    w9_window_dimensions (low_tail_budget (by decide) (by decide)
      (by unfold rowEightSupport; decide +kernel) w9_sizes scopedStages9_pay0 scopedStages9_pay1 scopedStages9_pay2)
    (low_tail_regular (by decide) (by decide) (by unfold rowEightSupport; decide +kernel))
  intro u del M Γ F hlo hhi
  by_cases split : M.overhead ≤ 2340
  · exact w8 u del M Γ F hlo split
  · exact w9 u del M Γ F (show 2341 ≤ M.overhead by omega) hhi

#print axioms fractional_low_tail

end
end Koala7039
