import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W10
import ProximityPrize.SubmissionLower.ScopedTailLow7040
import ProximityPrize.SubmissionLower.W10RegularRatedQuote7040
import ProximityPrize.SubmissionLower.W10RouteRatedQuote7040
import ProximityPrize.SubmissionLower.ProjectionTable7039
import ProximityPrize.SubmissionLower.ScaledRange7039P5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000

namespace Koala7039

open Finset MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7000.StaticDiff (T7000)
open Koala7000.MiddleBanks
open Koala7000.Cascade26A
open Koala7000.Anchor25QCert
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact
open Koala7039.Projection
open scoped Classical

noncomputable section

theorem w10_heights {m : ℕ} (hl : win704010.lo ≤ m) (hh : m ≤ win704010.hi) :
    2601 ≤ m ∧ m ≤ 2750 := ⟨(by decide : 2601 ≤ win704010.lo).trans hl, hh⟩

theorem w10_budget : ScopedBudget39 win704010 where
  sizes := w10_sizes.1
  copy := w10_sizes.2.1
  init := w10_sizes.2.2.1
  hA := w10_sizes.2.2.2
  plain := scopedStages10_pay0
  hard := by
    intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
    obtain ⟨hmLo,hmHi⟩ := w10_heights hl hh
    let x := exactClass4 p
    change exceptional x at he
    by_cases hCheap : W10Route7040.CheapProfile x.1.1 x.1.2.2.2 x.1.2.2.1
    · apply scoped_menu_settled_with b hp
      refine Or.inr ?_
      intro H hH _ _ _
      exact W10Route7040.cheap_quote_within hmLo hmHi hH hCheap
    have hc := chamber4_exactClass4 p
    change Chamber4 x.1 at hc
    unfold Chamber4 at hc
    have hpos : 1 ≤ x.1.1 := by
      unfold exceptional bonus wideCase at he
      omega
    have ha := hp.a
    have hmax := hp.maxA
    have hS : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
    have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
      fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
    unfold exceptional bonus wideCase at he
    unfold W10Route7040.CheapProfile at hCheap
    by_cases hr : x.1.2.2.2 = 2
    · have hu : x.1.2.2.1 = 1 := by omega
      have pc (d : ℕ) (hd : x.1.1 ≤ d) : Pencil p d x.2 := by
        refine ⟨hi,?_,hasCap4_mono ?_ (hasCap4_exactClass4 p),by omega⟩
        · rw [degreeOf_eq_sup]; exact hu
        · refine ⟨⟨hd,?_,hu.le,hr.le⟩,le_rfl⟩
          change x.1.2.1 ≤ 2
          omega
      by_cases hd : x.1.1 ≤ 5
      · refine scoped_paid_settled b scopedStages10_pay1 ?_ ?_
        · change leClass4 Reserve.small.loss x
          simp only [Reserve.loss,leClass4,leCap4]
          change 1 ≤ x.2 at ha
          omega
        · exact projected2601_5_repriced (by omega) hhi hmLo (hmHi.trans (by decide)) (pc 5 hd) rfl ha hmax hS hv
      · refine scoped_paid_settled b scopedStages10_pay2 ?_ ?_
        · change leClass4 Reserve.six.loss x
          simp only [Reserve.loss,leClass4,leCap4]
          change 1 ≤ x.2 at ha
          omega
        · exact projected2601_8_repriced (by omega) hhi hmLo (hmHi.trans (by decide)) (pc 8 (by omega)) rfl ha hmax hS hv
    · have hu : x.1.2.2.1 = 1 := by omega
      have hr3 : x.1.2.2.2 = 3 := by omega
      have pc (d : ℕ) (hd : x.1.1 ≤ d) : Triad p d x.2 := by
        refine ⟨hi,?_,hasCap4_mono ?_ (hasCap4_exactClass4 p),hr3,by omega⟩
        · rw [degreeOf_eq_sup]; exact hu
        · refine ⟨⟨hd,?_,hu.le,hr3.le⟩,le_rfl⟩
          change x.1.2.1 ≤ 3
          omega
      change 1 ≤ x.2 at ha
      refine scoped_paid_settled b scopedStages10_pay3 ?_ ?_
      · change leClass4 (Reserve.custom 8 2 3).loss x
        simp only [Reserve.loss,leClass4,leCap4]
        omega
      · exact Cases.projected2601_8_tight (by omega) hhi hmLo (hmHi.trans (by decide))
          (pc 8 (by omega)) rfl ha hmax hS hv

theorem w10_fractional_middle (isolated : Koala7014.IsolatedJet22J.IsolatedJet22JSpec7014) :
    Koala7000.Closing.WindowBound 2601 2750 middleCap := by
  refine scoped_window isolated (W := win704010) (by decide) (by decide)
    w10_window_dimensions w10_budget ?_
  intro m hl hh x hx H hH hd hr hu
  obtain ⟨hmLo, hmHi⟩ := w10_heights hl hh
  change QuoteWithin true m x.1.1 x.1.2.2.2 x.1.2.2.1 H (384,129,62,4200000)
  have reg : W11Regular7040.Regular x.1.1 x.1.2.2.2 x.1.2.2.1 := by
    unfold W11Regular7040.Regular
    unfold exceptional bonus wideCase at hx
    omega
  exact W10Regular7040.regular_quote_within hmLo hmHi hH hd hr hu reg

#print axioms w10_fractional_middle

end
end Koala7039
