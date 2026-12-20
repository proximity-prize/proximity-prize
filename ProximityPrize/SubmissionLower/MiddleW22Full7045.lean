import ProximityPrize.SubmissionLower.MiddleScopedEndBudget7045
import ProximityPrize.SubmissionLower.ScopedClose7045
import ProximityPrize.SubmissionLower.EndW22TightPairProjection7045
import ProximityPrize.SubmissionLower.EndW22TightTriad8Projection7045
import ProximityPrize.SubmissionLower.EndW22LongProjection7045
import ProximityPrize.SubmissionLower.MiddleFunding7045W22
import ProximityPrize.SubmissionLower.MiddleClosingRegularQuotes7045
import ProximityPrize.SubmissionLower.W22RatedRankFour7045
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Cascade26A Koala7000.Closing Koala7000.MiddleBanks
open Koala7014.ReverseCheck (Reserve)

private theorem w22_coverage_7045 {m : ℕ} (ml : 3281 ≤ m) (mh : m ≤ 3349) : Coverage44 m := by
  refine ⟨?_, ?_, ?_⟩
  · intro d r h hlo hhi
    omega
  · intro d r h hlo hhi regular hp
    exact ClosingRegular7045.quote (by omega) (by omega) regular hp
  · intro d r h hlo hhi hp
    unfold patch at hp
    rcases hp with ⟨rfl, shape⟩
    simpa only [patchBank, Reserve.closingBank22, if_neg (by omega : ¬ m ≤ 3100),
      if_neg (by omega : ¬ m ≤ 3200), if_neg (by omega : ¬ m ≤ 3280), if_pos mh] using
      W22RatedRankFour7045.quote (d := d) (h := h) ml mh (by
        rcases shape with ⟨rfl, dl, dh⟩ | ⟨rfl, dl, dh⟩ <;> omega)

theorem middle_3281_3349_7045 : WindowBound 3281 3349 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := by omega
  have hm : M.overhead ≤ 3439 := by omega
  have ml : win704522.lo ≤ M.overhead.toNat := by change 3281 ≤ M.overhead.toNat; omega
  have mh : M.overhead.toNat ≤ win704522.hi := by change M.overhead.toNat ≤ 3349; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704522 w22_7045_window_dimensions M F h122 hm ml mh
  refine Koala7000.MiddleWindow7000.scoped_middle_from_banks
    Koala7014.IsolatedJet22J.isolated_jet_22J_7014 M F (w22_coverage_7045 ml mh) h122 hm win704522 banks ?_
  exact scoped_end_budget_7045 (by decide) (by decide) w22_7045_sizes (by decide +kernel)
    w22_7045_plain w22_7045_pair w22_7045_triad w22_7045_nine w22_7045_long
    @Projection.projected3281_pair8_3349_7045 @Projection.projected3281_triad8_3349_7045
    (by
      intro u del M Γ F p a hlo hhi ml mh hp ha hpos hmax Δ hs hz
      change 3281 ≤ _ at ml
      change _ ≤ 3349 at mh
      exact Projection.projected3201_triad9_3439_7045 hlo hhi (by omega) (by omega) hp ha hpos hmax hs hz)
    @Projection.projected3281_triad11_3349_7045

#print axioms middle_3281_3349_7045

end Koala7039
