import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039
import ProximityPrize.SubmissionLower.Omitted7039
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.MiddleFunding7045W151
import ProximityPrize.SubmissionLower.MiddleFunding7045W152
import ProximityPrize.SubmissionLower.MiddleFunding7045W153

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Anchor25QCert Koala7000.MiddleBanks Koala7000.Cascade26A Koala7000.Closing
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7024 Koala7024.Contact Projection

def W15DirectQuotes7045 : Prop :=
  ∀ {m d : ℕ}, 2341 ≤ m → m ≤ 2600 → 9 ≤ d → d ≤ 11 →
    Quote false m d 2 1 (383, 122, 58, 2350000)

private theorem w15Budget7045 {W : WindowCert}
    (hWL : 2341 ≤ W.lo) (hWH : W.hi ≤ 2600)
    (sizes : sizeOK7045 W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (seed : (W.ones 9).A / ((W.ones 9).g + 1) ≤ 490)
    (plain : feasible7045 W .plain 50000000000)
    (pair : feasible7045 W (.custom 1 1 2) 38400000000000000)
    (triad : feasible7045 W (.custom 5 2 3) 57200000000000000)
    (pencilProjection : TwoBound 2341 2600 8 38400000000000000)
    (triadProjection : TriBound 2341 2600 11 57200000000000000)
    (quotes : W15DirectQuotes7045) : Budget39 W := by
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
    · exact pencilProjection hlo (by omega) (hWL.trans hl) (hh.trans hWH) pen rfl hp.a hSeed hS hv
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
    · exact triadProjection hlo (by omega) (hWL.trans hl) (hh.trans hWH) wide rfl hp.a hSeed hS hv
  have hr : (exactClass4 p).1.2.2.2 = 2 := by omega
  have hq := quotes (d := (exactClass4 p).1.1) (hWL.trans hl) (hh.trans hWH) (by omega) (by omega)
  apply menu_settled b hp
  unfold handled
  rw [decide_eq_false (not_lt_of_ge hWH), hu, hr]
  exact hq

private theorem w15Slice7045 {W : WindowCert}
    (hWL : 2341 ≤ W.lo) (hWH : W.hi ≤ 2600)
    (dimensions : windowCheck W = true) (budget : Budget39 W)
    (coverage : ∀ m : ℕ, 2341 ≤ m → m ≤ 2600 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) :
    WindowBound (W.lo : ℤ) (W.hi : ℤ) 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := by omega
  have hm : M.overhead ≤ 3439 := by omega
  have low : W.lo ≤ M.overhead.toNat := by omega
  have high : M.overhead.toNat ≤ W.hi := by omega
  obtain ⟨banks⟩ := middle_banks_of_checks W dimensions M F h122 hm low high
  exact Koala7000.MiddleWindow7000.middle_from_banks h22J M F
    (coverage _ (hWL.trans low) (high.trans hWH)) h122 hm W banks budget

theorem window_2341_2600_of_projections_7045
    (coverage : ∀ m : ℕ, 2341 ≤ m → m ≤ 2600 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W15DirectQuotes7045)
    (pencil : TwoBound 2341 2600 8 38400000000000000)
    (triad : TriBound 2341 2600 11 57200000000000000) :
    WindowBound 2341 2600 272878210606244935 := by
  have a : WindowBound 2341 2466 272878210606244935 :=
    w15Slice7045 (by decide : 2341 ≤ win704651.lo) (by decide) w151_7045_window_dimensions
      (w15Budget7045 (by decide) (by decide) w151_7045_sizes (by decide +kernel)
        w151_7045_plain w151_7045_pair w151_7045_triad pencil triad quotes) coverage h22J
  have b : WindowBound 2467 2533 272878210606244935 :=
    w15Slice7045 (by decide : 2341 ≤ win704652.lo) (by decide) w152_7045_window_dimensions
      (w15Budget7045 (by decide) (by decide) w152_7045_sizes (by decide +kernel)
        w152_7045_plain w152_7045_pair w152_7045_triad pencil triad quotes) coverage h22J
  have c : WindowBound 2534 2600 272878210606244935 :=
    w15Slice7045 (by decide : 2341 ≤ win704653.lo) (by decide) w153_7045_window_dimensions
      (w15Budget7045 (by decide) (by decide) w153_7045_sizes (by decide +kernel)
        w153_7045_plain w153_7045_pair w153_7045_triad pencil triad quotes) coverage h22J
  intro u D M Γ F hLo hHi
  by_cases hA : M.overhead ≤ 2466
  · exact a u D M Γ F hLo hA
  by_cases hB : M.overhead ≤ 2533
  · exact b u D M Γ F (by omega) hB
  · exact c u D M Γ F (by omega) hHi

#print axioms window_2341_2600_of_projections_7045

end Koala7039
