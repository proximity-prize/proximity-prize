import ProximityPrize.SubmissionLower.ScopedFundedFractional7040W11
import ProximityPrize.SubmissionLower.ScopedFunding7040
import ProximityPrize.SubmissionLower.W11RouteRatedQuote7040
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

theorem w11_heights {m : ℕ} (hl : win704011.lo ≤ m) (hh : m ≤ win704011.hi) :
    2601 ≤ m ∧ m ≤ 2900 := ⟨(by decide : 2601 ≤ win704011.lo).trans hl, hh⟩

theorem w11_budget : ScopedBudget39 win704011 where
  sizes := w11_sizes.1
  copy := w11_sizes.2.1
  init := w11_sizes.2.2.1
  hA := w11_sizes.2.2.2
  plain := scopedStages11_pay0
  hard := by
    intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
    obtain ⟨hmLo,hmHi⟩ := w11_heights hl hh
    let x := exactClass4 p
    change exceptional x at he
    by_cases hCheap : W11Route7040.CheapProfile x.1.1 x.1.2.2.2 x.1.2.2.1
    · apply scoped_menu_settled_with b hp
      refine Or.inr ?_
      intro H hH _ _ _
      exact W11Route7040.cheap_quote_within hmLo hmHi hH hCheap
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
    unfold W11Route7040.CheapProfile at hCheap
    by_cases hr : x.1.2.2.2 = 2
    · have hu : x.1.2.2.1 = 1 := by omega
      have pc (d : ℕ) (hd : x.1.1 ≤ d) : Pencil p d x.2 := by
        refine ⟨hi,?_,hasCap4_mono ?_ (hasCap4_exactClass4 p),by omega⟩
        · rw [degreeOf_eq_sup]; exact hu
        · refine ⟨⟨hd,?_,hu.le,hr.le⟩,le_rfl⟩
          change x.1.2.1 ≤ 2
          omega
      by_cases hd : x.1.1 ≤ 5
      · refine scoped_paid_settled b scopedStages11_pay1 ?_ ?_
        · change leClass4 Reserve.small.loss x
          simp only [Reserve.loss,leClass4,leCap4]
          change 1 ≤ x.2 at ha
          omega
        · exact projected2601_5 (by omega) hhi hmLo hmHi (pc 5 hd) rfl ha hmax hS hv
      · have hd8 : x.1.1 ≤ 8 := by omega
        refine scoped_paid_settled b scopedStages11_pay2 ?_ ?_
        · change leClass4 Reserve.six.loss x
          simp only [Reserve.loss,leClass4,leCap4]
          change 1 ≤ x.2 at ha
          omega
        · exact projected2601_8 (by omega) hhi hmLo hmHi (pc 8 hd8) rfl ha hmax hS hv
    · have hu : x.1.2.2.1 = 1 := by omega
      have hr3 : x.1.2.2.2 = 3 := by omega
      have pc (d : ℕ) (hd : x.1.1 ≤ d) : Triad p d x.2 := by
        refine ⟨hi,?_,hasCap4_mono ?_ (hasCap4_exactClass4 p),hr3,by omega⟩
        · rw [degreeOf_eq_sup]; exact hu
        · refine ⟨⟨hd,?_,hu.le,hr3.le⟩,le_rfl⟩
          change x.1.2.1 ≤ 3
          omega
      change 1 ≤ x.2 at ha
      by_cases hd7 : x.1.1 = 7
      · refine scoped_paid_settled b scopedStages11_pay3 ?_ ?_
        · change leClass4 (Reserve.custom 7 2 3).loss x
          simp only [Reserve.loss,leClass4,leCap4]
          omega
        · exact Cases.projected2601_7_tight (by omega) hhi hmLo hmHi (pc 7 hd7.le) rfl ha hmax hS hv
      by_cases hd8 : x.1.1 = 8
      · refine scoped_paid_settled b scopedStages11_pay4 ?_ ?_
        · change leClass4 (Reserve.custom 8 2 3).loss x
          simp only [Reserve.loss,leClass4,leCap4]
          omega
        · exact Cases.projected2601_8_tight (by omega) hhi hmLo hmHi (pc 8 hd8.le) rfl ha hmax hS hv
      refine scoped_paid_settled b scopedStages11_pay5 ?_ ?_
      · change leClass4 (Reserve.custom 9 2 3).loss x
        simp only [Reserve.loss,leClass4,leCap4]
        omega
      · exact Cases.projected2601_9_tight (by omega) hhi hmLo hmHi (pc 9 (by omega)) rfl ha hmax hS hv

#print axioms w11_budget

end
end Koala7039
