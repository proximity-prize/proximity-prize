import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Omitted7039
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.MiddleNumerics7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Anchor25QCert Koala7000.MiddleBanks Koala7000.Cascade26A
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact Projection

def UpperDirectQuotes7045 (lo hi : ℕ) : Prop :=
  ∀ {m d : ℕ}, lo ≤ m → m ≤ hi → 9 ≤ d → d ≤ 11 →
    Quote true m d 2 1 (466, 148, 74, 2350000)

theorem upper_budget_7045 {W : WindowCert} {pairFee triadFee : ℕ}
    (hWL : 2901 ≤ W.lo) (hWH : W.hi ≤ 3100)
    (sizes : sizeOK7045 W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (seed : (W.ones 9).A / ((W.ones 9).g + 1) ≤ 490)
    (plain : feasible7045 W .plain 50000000000)
    (pair : feasible7045 W (.custom 1 1 2) pairFee)
    (triad : feasible7045 W (.custom 5 2 3) triadFee)
    (pairCap : 20500000000000000 ≤ pairFee) (triadCap : 36500000000000000 ≤ triadFee)
    (pencilProjection : TwoBound 2901 3100 8 20500000000000000)
    (triadProjection : TriBound 2901 3100 11 36500000000000000)
    (quotes : UpperDirectQuotes7045 W.lo W.hi) : Budget39 W := by
  classical
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  have hSeed : (exactClass4 p).2 ≤ 490 := hp.rowNineSeed7045.trans seed
  have hS : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
  have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
    fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
  have hz : p.degreeOf 2 = 1 := by rw [degreeOf_eq_sup]; exact hu
  by_cases hpencil : (exactClass4 p).1.2.2.2 = 2 ∧ (exactClass4 p).1.1 ≤ 8
  · obtain ⟨hr, hd⟩ := hpencil
    have pen : Pencil p 8 (exactClass4 p).2 := by
      refine ⟨hi, hz, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩
      refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 2
      omega
    refine paid_settled b pair ?_ ?_
    · have ha := hp.a
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact (pencilProjection hlo (by omega) (hWL.trans hl) (hh.trans hWH) pen rfl hp.a hSeed hS hv).trans
        pairCap
  by_cases htriad : (exactClass4 p).1.2.2.2 = 3
  · have hd : (exactClass4 p).1.1 ≤ 11 := by omega
    have wide : Triad p 11 (exactClass4 p).2 := by
      refine ⟨⟨hi, hz, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩, htriad⟩
      refine ⟨⟨hd, ?_, hu.le, htriad.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 3
      omega
    refine paid_settled b triad ?_ ?_
    · have ha := hp.a
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact (triadProjection hlo (by omega) (hWL.trans hl) (hh.trans hWH) wide rfl hp.a hSeed hS hv).trans
        triadCap
  have hr : (exactClass4 p).1.2.2.2 = 2 := by omega
  have hq := quotes (d := (exactClass4 p).1.1) hl hh (by omega) (by omega)
  have hFlag : 2600 < W.hi := by omega
  apply menu_settled b hp
  unfold handled
  rw [decide_eq_true hFlag, hu, hr]
  exact hq

#print axioms upper_budget_7045

end Koala7039
