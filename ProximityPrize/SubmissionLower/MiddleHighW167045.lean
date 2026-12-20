import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.Close7039
import ProximityPrize.SubmissionLower.BankWitness7039
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.Packed7045Independent_9792a071d0a40ada_0Bundle000
import ProximityPrize.SubmissionLower.W16ProjectionD87045
import ProximityPrize.SubmissionLower.W16ProjectionD97045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Anchor25QCert Koala7000.Closing Koala7000.Cascade26A Koala7000.MiddleBanks
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact Projection

def W16DirectQuotes7045 : Prop :=
  ∀ {m d r : ℕ}, 2601 ≤ m → m ≤ 2750 →
    (r = 2 ∧ (d = 1 ∨ 9 ≤ d ∧ d ≤ 11) ∨ r = 3 ∧ 10 ≤ d ∧ d ≤ 11) →
    Quote true m d r 1 (466,148,74,2350000)

theorem w16_budget_7045 (quotes : W16DirectQuotes7045) : Budget39 win704516 := by
  classical
  have sizes := w16_7045_sizes
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, w16_7045_plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  change 2601 ≤ M.overhead.toNat at hl
  change M.overhead.toNat ≤ 2750 at hh
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  have ha := hp.a
  have hm : (exactClass4 p).2 ≤ 485 := hp.rowNineSeed7045.trans (by decide +kernel)
  have hz : p.degreeOf 2 = 1 := by rw [degreeOf_eq_sup]; exact hu
  have hA : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
  have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
    fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
  by_cases pair : (exactClass4 p).1.2.2.2 = 2 ∧ 2 ≤ (exactClass4 p).1.1 ∧ (exactClass4 p).1.1 ≤ 8
  · obtain ⟨hr, _, hd⟩ := pair
    have pencil : Pencil p 8 (exactClass4 p).2 := by
      refine ⟨hi,hz,hasCap4_mono ?_ (hasCap4_exactClass4 p),by decide⟩
      refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 2
      omega
    refine paid_settled b w16_7045_pencil ?_ ?_
    · simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected2601_8_7045 hlo (by omega) hl hh pencil rfl ha hm hA hv
  by_cases triad : (exactClass4 p).1.2.2.2 = 3 ∧ (exactClass4 p).1.1 ≤ 9
  · obtain ⟨hr,hd⟩ := triad
    have wide : Triad p 9 (exactClass4 p).2 := by
      refine ⟨⟨hi,hz,hasCap4_mono ?_ (hasCap4_exactClass4 p),by decide⟩,hr⟩
      refine ⟨⟨hd, ?_, hu.le, hr.le⟩, le_rfl⟩
      change (exactClass4 p).1.2.1 ≤ 3
      omega
    refine paid_settled b w16_7045_triad36 ?_ ?_
    · simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected2601_9_7045 hlo (by omega) hl hh wide rfl ha hm hA hv
  have q := quotes (d := (exactClass4 p).1.1) (r := (exactClass4 p).1.2.2.2) hl hh (by omega)
  apply menu_settled b hp
  unfold handled
  rw [decide_eq_true (by decide : 2600 < win704516.hi), hu]
  exact q

theorem window_2601_2750_7045
    (coverage : ∀ m : ℕ, 2601 ≤ m → m ≤ 2750 → Coverage44 m)
    (h22J : IsolatedJet22JSpec7014) (quotes : W16DirectQuotes7045) :
    WindowBound 2601 2750 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := (by decide : (122 : ℤ) ≤ 2601).trans hlo
  have hm : M.overhead ≤ 3439 := by omega
  have low : win704516.lo ≤ M.overhead.toNat := by change 2601 ≤ M.overhead.toNat; omega
  have high : M.overhead.toNat ≤ win704516.hi := by change M.overhead.toNat ≤ 2750; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704516 w16_7045_window_dimensions M F h122 hm low high
  exact Koala7000.MiddleWindow7000.middle_from_banks h22J M F (coverage _ low high)
    h122 hm win704516 banks (w16_budget_7045 quotes)

#print axioms window_2601_2750_7045

end Koala7039
