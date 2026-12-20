import ProximityPrize.SubmissionLower.ScopedHighTail7040
import ProximityPrize.SubmissionLower.W14ElevenProjection7040
import ProximityPrize.SubmissionLower.W14ElevenFunded7040

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Closing (WindowBound)
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7000.MiddleBanks Koala7000.Cascade26A
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7024 Koala7024.Contact
open Koala7039.Projection
open scoped Classical

noncomputable section

/-- The W14 projection replaces the degree-eleven triad quote. -/
theorem w14_eleven_service
    (otherQuotes : ∀ {m : ℕ}, win704014.lo ≤ m → m ≤ win704014.hi → ∀ x,
      HighTailCheap m x.1.1 x.1.2.2.2 x.1.2.2.1 → (x.1.1 ≠ 11 ∨ x.1.2.2.2 ≠ 3) →
      LocalQuote (xPlan win704014) m x (scopedPlainCeiling (xPlan win704014))) :
    HighTailCheapService win704014 := by
  intro u del M Γ F A D p h391 hhi hl hh hs b hi hp cheap
  let x := exactClass4 p
  change HighTailCheap M.overhead.toNat x.1.1 x.1.2.2.2 x.1.2.2.1 at cheap
  by_cases h : x.1.1 = 11 ∧ x.1.2.2.2 = 3
  · obtain ⟨hd,hr⟩ := h
    have hu : x.1.2.2.1 = 1 := cheap.1
    have hc := chamber4_exactClass4 p
    change Chamber4 x.1 at hc
    unfold Chamber4 at hc
    have pc : Triad p 11 x.2 := by
      refine ⟨hi, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), hr, by decide⟩
      · rw [degreeOf_eq_sup]; exact hu
      · refine ⟨⟨hd.le, ?_, hu.le, hr.le⟩, le_rfl⟩
        change x.1.2.1 ≤ 3
        omega
    have hS : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
    have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
      fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
    refine scoped_paid_settled b w14_eleven_funded ?_ ?_
    · change leClass4 (Reserve.custom 11 2 3).loss x
      have ha := hp.a
      change 1 ≤ x.2 at ha
      simp only [Reserve.loss,leClass4,leCap4]
      omega
    · exact Cases.projected3101_11_w14 h391 hhi hl hh pc rfl hp.a hp.maxA hS hv
  · exact scoped_menu_settled_with b hp (Or.inr (otherQuotes hl hh x cheap (by omega)))

theorem w14_fractional_middle_with_eleven
    (regular : ∀ {m : ℕ}, win704014.lo ≤ m → m ≤ win704014.hi → ∀ x, ¬exceptional x →
      LocalQuote (xPlan win704014) m x (scopedPlainCeiling (xPlan win704014)))
    (otherQuotes : ∀ {m : ℕ}, win704014.lo ≤ m → m ≤ win704014.hi → ∀ x,
      HighTailCheap m x.1.1 x.1.2.2.2 x.1.2.2.1 → (x.1.1 ≠ 11 ∨ x.1.2.2.2 ≠ 3) →
      LocalQuote (xPlan win704014) m x (scopedPlainCeiling (xPlan win704014)))
    (projected : HighTailProjections) (isolated : IsolatedJet22JSpec7014) :
    WindowBound 3101 3200 middleCap :=
  high_tail_window_of_budget w14_window_dimensions w14_high_tail_funding
    (fun _ hl hh => Or.inr (regular hl hh))
    (high_tail_budget_of_service w14_high_tail_funding (w14_eleven_service otherQuotes) projected) isolated

#print axioms w14_fractional_middle_with_eleven

end
end Koala7039
