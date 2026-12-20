import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.Packed7045Independent_92f3d16a3fdc0b13_0Bundle000
import ProximityPrize.SubmissionLower.W14BroadPencilProjection7045
import ProximityPrize.SubmissionLower.W14BroadTriadProjection7045
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Anchor25QCert Koala7000.MiddleBanks Koala7000.Cascade26A Koala7000.Closing
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7024 Koala7024.Contact Projection

def W142DirectQuotes : Prop :=
  ∀ {m d r : ℕ}, 2101 ≤ m → m ≤ 2170 →
    (r = 2 ∧ 9 ≤ d ∧ d ≤ 11 ∨ r = 3 ∧ 10 ≤ d ∧ d ≤ 11) →
    Quote false m d r 1 (383, 122, 58, 2350000)

theorem w142_7045_budget (quotes : W142DirectQuotes) : Budget39 win704642 := by
  classical
  have sizes := w142_7045_sizes
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, w142_7045_plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  change 2101 ≤ M.overhead.toNat at hl
  change M.overhead.toNat ≤ 2170 at hh
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  have hSeed : (exactClass4 p).2 ≤ 490 := hp.rowNineSeed7045.trans (by decide +kernel)
  have hS : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
  have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
    fun γ hγ => RingHom.mem_ker.mp (mem_filter.mp hγ).2
  by_cases pair : (exactClass4 p).1.2.2.2 = 2 ∧ (exactClass4 p).1.1 ≤ 8
  · obtain ⟨hr, hd⟩ := pair
    have pencil : Pencil p 8 (exactClass4 p).2 := by
      refine ⟨hi, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩
      · rw [degreeOf_eq_sup]
        exact hu
      · refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
        change (exactClass4 p).1.2.1 ≤ 2
        omega
    refine paid_settled b w142_7045_pencil ?_ ?_
    · have ha := hp.a
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected2031_8_2340_7045 hlo (by omega) (by omega) (by omega) pencil rfl hp.a hSeed hS hv
  by_cases triple : (exactClass4 p).1.2.2.2 = 3 ∧ (exactClass4 p).1.1 ≤ 9
  · obtain ⟨hr, hd⟩ := triple
    have triad : Triad p 9 (exactClass4 p).2 := by
      refine ⟨⟨hi, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩, hr⟩
      · rw [degreeOf_eq_sup]
        exact hu
      · refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
        change (exactClass4 p).1.2.1 ≤ 3
        omega
    refine paid_settled b w142_7045_triad ?_ ?_
    · have ha := hp.a
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected2031_9_2340_7045 hlo (by omega) (by omega) (by omega) triad rfl hp.a hSeed hS hv
  have hq := quotes (d := (exactClass4 p).1.1) (r := (exactClass4 p).1.2.2.2) hl hh (by omega)
  apply menu_settled b hp
  unfold handled
  rw [decide_eq_false (by decide : ¬2600 < win704642.hi), hu]
  exact hq

theorem window_2101_2170_7045
    (coverage : ∀ m : ℕ, 2101 ≤ m → m ≤ 2170 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W142DirectQuotes) :
    WindowBound 2101 2170 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := (by decide : (122 : ℤ) ≤ 2101).trans hlo
  have hm : M.overhead ≤ 3439 := by omega
  have low : win704642.lo ≤ M.overhead.toNat := by change 2101 ≤ M.overhead.toNat; omega
  have high : M.overhead.toNat ≤ win704642.hi := by change M.overhead.toNat ≤ 2170; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704642 w142_7045_window_dimensions M F
    h122 hm low high
  exact Koala7000.MiddleWindow7000.middle_from_banks h22J M F (coverage _ low high)
    h122 hm win704642 banks (w142_7045_budget quotes)

#print axioms window_2101_2170_7045

end Koala7039
