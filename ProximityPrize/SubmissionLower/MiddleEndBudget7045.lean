import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.EndPairProjection7045
import ProximityPrize.SubmissionLower.EndTriad8Projection7045
import ProximityPrize.SubmissionLower.EndTriad9Projection7045
import ProximityPrize.SubmissionLower.EndTriad11Projection7045
import ProximityPrize.SubmissionLower.Packed7045Independent_38d210e68eeaeebc_0Bundle000

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Anchor25QCert Koala7000.Closing Koala7000.Cascade26A Koala7000.MiddleBanks
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact Projection

theorem end_budget_7045 {W : WindowCert}
    (wl : 3201 ≤ W.lo) (wh : W.hi ≤ 3439)
    (sizes : sizeOK W ∧ W.ones 4 = W.ones 5 ∧ common (xPlan W) ∧ W.h0.A ≤ 25000)
    (seed : (W.ones 9).A / ((W.ones 9).g + 1) ≤ 490)
    (plain : feasible W .plain 50000000000)
    (pairFee : feasible W (.custom 2 1 2) 16240000000000000)
    (triFee : feasible W (.custom 5 2 3) 23750000000000000)
    (nineFee : feasible W (.custom 9 2 3) 26700000000000000)
    (longFee : feasible W (.custom 10 2 3) 29800000000000000) : Budget39 W := by
  classical
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  have ml := wl.trans hl
  have mh := hh.trans wh
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  have ha := hp.a
  have hm : (exactClass4 p).2 ≤ 490 := hp.rowNineSeed7045.trans seed
  have hz : p.degreeOf 2 = 1 := by rw [degreeOf_eq_sup]; exact hu
  have hA : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
  have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
    fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
  by_cases pair : (exactClass4 p).1.2.2.2 = 2 ∧ 2 ≤ (exactClass4 p).1.1 ∧ (exactClass4 p).1.1 ≤ 8
  · obtain ⟨hr, _, hd⟩ := pair
    have pencil : Pencil p 8 (exactClass4 p).2 := by
      refine ⟨hi, hz, hasCap4_mono ?_ (hasCap4_exactClass4 p), by decide⟩
      refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 2
      omega
    refine paid_settled b pairFee ?_ ?_
    · simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected3201_pair8_3439_7045 hlo hhi ml mh pencil rfl ha hm hA hv
  by_cases triad : (exactClass4 p).1.2.2.2 = 3
  · have lift (d : ℕ) (hd : (exactClass4 p).1.1 ≤ d) : Triad p d (exactClass4 p).2 := by
      refine ⟨⟨hi, hz, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩, triad⟩
      refine ⟨⟨hd, ?_, hu.le, triad.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 3
      omega
    by_cases short : (exactClass4 p).1.1 ≤ 8
    · refine paid_settled b triFee ?_ ?_
      · simp only [Reserve.loss, leClass4, leCap4]
        omega
      · exact projected3201_triad8_3439_7045 hlo hhi ml mh (lift _ short) rfl ha hm hA hv
    by_cases nine : (exactClass4 p).1.1 ≤ 9
    · refine paid_settled b nineFee ?_ ?_
      · simp only [Reserve.loss, leClass4, leCap4]
        omega
      · exact projected3201_triad9_3439_7045 hlo hhi ml mh (lift _ nine) rfl ha hm hA hv
    · refine paid_settled b longFee ?_ ?_
      · simp only [Reserve.loss, leClass4, leCap4]
        omega
      · exact projected3201_triad11_3439_7045 hlo hhi ml mh (lift _ (by omega)) rfl ha hm hA hv
  have hr : (exactClass4 p).1.2.2.2 = 2 := by omega
  apply menu_settled b hp
  unfold handled
  have large : 2600 < W.hi := by omega
  rw [decide_eq_true large, hu, hr]
  by_cases tiny : (exactClass4 p).1.1 = 1
  · rw [tiny]
    exact Upper3201DirectQuotes7045.d1r2h1Quote ml mh
  · exact Upper3201DirectQuotes7045.quote ml mh (by omega) (by omega)

#print axioms end_budget_7045

end Koala7039
