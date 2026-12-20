import ProximityPrize.SubmissionLower.MiddleEndBudget7045
import ProximityPrize.SubmissionLower.MiddleFunding7045W21
import ProximityPrize.SubmissionLower.MiddleClosingRegularQuotes7045
import ProximityPrize.SubmissionLower.Upper3201NarrowRankFour7045Dispatch
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Cascade26A Koala7000.Closing Koala7000.MiddleBanks
open Koala7014.ReverseCheck (Reserve)

private theorem w21_coverage_7045 {m : ℕ} (ml : 3201 ≤ m) (mh : m ≤ 3280) : Coverage44 m := by
  refine ⟨?_, ?_, ?_⟩
  · intro d r h hlo hhi
    omega
  · intro d r h hlo hhi regular hp
    exact ClosingRegular7045.quote ml (by omega) regular hp
  · intro d r h hlo hhi hp
    unfold patch at hp
    rcases hp with ⟨rfl, shape⟩
    simpa only [patchBank, Reserve.closingBank21, if_neg (by omega : ¬ m ≤ 3100),
      if_neg (by omega : ¬ m ≤ 3200), if_pos mh] using
      Upper3201NarrowRankFour7045Dispatch.quote ml mh shape

theorem middle_3201_3280_7045 : WindowBound 3201 3280 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := by omega
  have hm : M.overhead ≤ 3439 := by omega
  have ml : win704521.lo ≤ M.overhead.toNat := by change 3201 ≤ M.overhead.toNat; omega
  have mh : M.overhead.toNat ≤ win704521.hi := by change M.overhead.toNat ≤ 3280; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704521 w21_7045_window_dimensions M F h122 hm ml mh
  refine Koala7000.MiddleWindow7000.middle_from_banks
    Koala7014.IsolatedJet22J.isolated_jet_22J_7014 M F (w21_coverage_7045 ml mh) h122 hm win704521 banks ?_
  exact end_budget_7045 (by decide) (by decide) w21_7045_sizes (by decide +kernel)
    w21_7045_plain w21_7045_pair w21_7045_triad w21_7045_nine w21_7045_long

#print axioms middle_3201_3280_7045

end Koala7039
