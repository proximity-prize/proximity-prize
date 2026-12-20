import ProximityPrize.SubmissionLower.Funding7039
import ProximityPrize.SubmissionLower.EarlyPairProjection7045
import ProximityPrize.SubmissionLower.TerminalRowNine7045
import ProximityPrize.SubmissionLower.Packed7045Independent_9295757969e9274e_0Bundle000

set_option autoImplicit false

namespace Koala7039

open Finset MvPolynomial
open Koala7000.Anchor25QCert Koala7000.MiddleBanks Koala7000.Cascade26A
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7024 Koala7024.Contact Projection

def PencilWindowQuotes7045 : Prop :=
  ∀ {m d r : ℕ}, 1761 ≤ m → m ≤ 2030 →
    (r = 2 ∧ 1 ≤ d ∧ d ≤ 11 ∧ ¬(4 ≤ d ∧ d ≤ 7) ∨
      r = 3 ∧ 5 ≤ d ∧ d ≤ 11) →
    ∃ cap : Ceiling, Quote false m d r 1 cap ∧
      leClass4 (bankCap cap) (bankCap (388,122,58,2350000))

theorem w13_budget_narrow_7045 (quotes : PencilWindowQuotes7045) : Budget39 win704631 := by
  classical
  have sizes := w131_7045_sizes
  refine ⟨sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, w131_7045_plain, ?_⟩
  intro u del M Γ F A D hlo hhi hl hh hs b p hi hp _ he
  change 1761 ≤ M.overhead.toNat at hl
  change M.overhead.toNat ≤ 2030 at hh
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold exceptional bonus wideCase at he
  have hu : (exactClass4 p).1.2.2.1 = 1 := by omega
  by_cases special : (exactClass4 p).1.2.2.2 = 2 ∧
      4 ≤ (exactClass4 p).1.1 ∧ (exactClass4 p).1.1 ≤ 7
  · obtain ⟨hr, hfour, hseven⟩ := special
    have pencil : Pencil p 7 (exactClass4 p).2 := by
      refine ⟨hi, ?_, hasCap4_mono ?_ (hasCap4_exactClass4 p), by omega⟩
      · rw [degreeOf_eq_sup]
        exact hu
      · refine ⟨⟨hseven, ?_, hu.le, hr.le⟩, le_rfl⟩
        change (exactClass4 p).1.2.1 ≤ 2
        omega
    have hSeed : (exactClass4 p).2 ≤ 390 := hp.rowNineSeed7045.trans (by decide +kernel)
    have hS : locus A (kernels M F) p ⊆ Γ := (Finset.filter_subset _ _).trans hs
    have hv : ∀ γ ∈ locus A (kernels M F) p, MvPolynomial.eval (jetPoint M F γ) p = 0 :=
      fun γ hγ => RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2
    refine paid_settled b w131_7045_early_pair ?_ ?_
    · have ha := hp.a
      simp only [Reserve.loss, leClass4, leCap4]
      omega
    · exact projected1761_7_7045 hlo (by omega) hl hh pencil rfl hp.a hSeed hS hv
  · obtain ⟨cap, hq, hcap⟩ :=
      quotes (d := (exactClass4 p).1.1) (r := (exactClass4 p).1.2.2.2) hl hh (by omega)
    refine menu_settled_with b hp (cap := cap) ?_ ?_
    · rw [decide_eq_false (by decide : ¬2600 < win704631.hi), hu]
      exact hq
    · change leClass4 (bankCap cap) (bankCap (388,122,58,2350000))
      exact hcap

#print axioms w13_budget_narrow_7045

end Koala7039
