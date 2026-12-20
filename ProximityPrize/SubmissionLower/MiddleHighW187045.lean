import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.Packed7045Independent_3cf63136ff35819c_0Bundle000
import ProximityPrize.SubmissionLower.Upper2901ProjectionD87045
import ProximityPrize.SubmissionLower.Upper2901ProjectionD117045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Anchor25QCert Koala7000.MiddleBanks Koala7000.Cascade26A Koala7000.Closing
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7024 Koala7024.Contact Projection

def W18DirectQuotes7045 : Prop :=
  ∀ {m d : ℕ}, 2901 ≤ m → m ≤ 3000 → 9 ≤ d → d ≤ 11 →
    Quote true m d 2 1 (466, 148, 74, 2350000)

private theorem w18_budget_7045
    (quotes : W18DirectQuotes7045) : Budget39 win704518 := by
  classical
  have sizes := w18_7045_sizes
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, w18_7045_plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  change 2901 ≤ M.overhead.toNat at hl
  change M.overhead.toNat ≤ 3000 at hh
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  have hSeed : (exactClass4 p).2 ≤ 490 := hp.rowNineSeed7045.trans (by decide +kernel)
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
    refine paid_settled b w18_7045_pencil ?_ ?_
    · have ha := hp.a
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact (projected2901_8_7045 hlo (by omega) hl (by omega) pen rfl hp.a hSeed hS hv).trans (by decide)
  by_cases htriad : (exactClass4 p).1.2.2.2 = 3
  · have hd : (exactClass4 p).1.1 ≤ 11 := by omega
    have wide : Triad p 11 (exactClass4 p).2 := by
      refine ⟨⟨hi, hz, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩, htriad⟩
      refine ⟨⟨hd, ?_, hu.le, htriad.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 3
      omega
    refine paid_settled b w18_7045_triad ?_ ?_
    · have ha := hp.a
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected2901_11_7045 hlo (by omega) hl (by omega) wide rfl hp.a hSeed hS hv
  have hr : (exactClass4 p).1.2.2.2 = 2 := by omega
  have hq := quotes (d := (exactClass4 p).1.1) hl hh (by omega) (by omega)
  apply menu_settled b hp
  unfold handled
  rw [decide_eq_true (by decide : 2600 < win704518.hi), hu, hr]
  exact hq

theorem window_2901_3000_7045
    (coverage : ∀ m : ℕ, 2901 ≤ m → m ≤ 3000 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W18DirectQuotes7045) :
    WindowBound 2901 3000 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := (by decide : (122 : ℤ) ≤ 2901).trans hlo
  have hm : M.overhead ≤ 3439 := by omega
  have low : win704518.lo ≤ M.overhead.toNat := by change 2901 ≤ M.overhead.toNat; omega
  have high : M.overhead.toNat ≤ win704518.hi := by change M.overhead.toNat ≤ 3000; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704518 w18_7045_window_dimensions M F h122 hm low high
  exact Koala7000.MiddleWindow7000.middle_from_banks h22J M F (coverage _ low high)
    h122 hm win704518 banks (w18_budget_7045 quotes)

#print axioms window_2901_3000_7045

end Koala7039
