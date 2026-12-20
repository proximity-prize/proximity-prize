import ProximityPrize.SubmissionLower.W11Width128Budget7040
import ProximityPrize.SubmissionLower.ScopedClose7040
import ProximityPrize.SubmissionLower.W11RegularRatedQuote7040

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000

namespace Koala7039

open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (jetPoint)
open Koala7000.MiddleBanks
open Koala7000.Cascade26A
open Koala7000.Anchor25QCert
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open scoped Classical

noncomputable section

theorem w11_cover {u del} (M : P1.ModelAt 35115 u del)
    (hl : win704011.lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ win704011.hi) :
    ScopedCover M win704011 := by
  refine Or.inr ?_
  intro x hn H hH hd hr hu
  obtain ⟨hmLo,hmHi⟩ := w11_heights hl hh
  change QuoteWithin true M.overhead.toNat x.1.1 x.1.2.2.2 x.1.2.2.1 H (384,128,62,4200000)
  have reg : W11Regular7040.Regular x.1.1 x.1.2.2.2 x.1.2.2.1 := by
    unfold W11Regular7040.Regular
    unfold exceptional bonus wideCase at hn
    omega
  exact W11Regular7040.regular_quote_within hmLo hmHi hH hd hr hu reg

theorem w11_width128_count {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (hFam : P1.FamilyAt Koala7000.StaticDiff.T7000 M Γ) (hlo : 349 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (h22J : Koala7014.IsolatedJet22J.IsolatedJet22JSpec7014)
    (banks : MiddleBanksData M hFam win704011) : Γ.card ≤ middleCap :=
  Koala7000.MiddleWindow7000.scoped_middle_from_banks h22J M hFam hlo hhi win704011
    (w11_cover M banks.hlo banks.hhi) banks w11_budget

theorem w11_fractional_middle (isolated : Koala7014.IsolatedJet22J.IsolatedJet22JSpec7014) :
    Koala7000.Closing.WindowBound 2751 2900 middleCap := by
  intro u del M Γ F hlo hhi
  have hl : win704011.lo ≤ M.overhead.toNat := by change 2751 ≤ M.overhead.toNat; omega
  have hh : M.overhead.toNat ≤ win704011.hi := by change M.overhead.toNat ≤ 2900; omega
  have h349 : 349 ≤ M.overhead := by omega
  have h3349 : M.overhead ≤ 3349 := by omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704011 w11_window_dimensions M F h349 h3349 hl hh
  exact w11_width128_count M F h349 h3349 isolated banks

#print axioms w11_cover
#print axioms w11_width128_count
#print axioms w11_fractional_middle

end
end Koala7039
