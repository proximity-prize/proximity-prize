import ProximityPrize.SubmissionLower.MiddleScopedEndBudget7045
import ProximityPrize.SubmissionLower.ScopedClose7045
import ProximityPrize.SubmissionLower.MiddleFunding7045W23
import ProximityPrize.SubmissionLower.EndW23PairProjection7045
import ProximityPrize.SubmissionLower.EndW23Triad8Projection7045
import ProximityPrize.SubmissionLower.EndW23Triad9Projection7045
import ProximityPrize.SubmissionLower.EndW23LongProjection7045
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Anchor25QCert Koala7000.Closing Koala7000.MiddleBanks Koala7000.Cascade26A

theorem window_3350_3439_regular_7045
    (coverage : ∀ m : ℕ, 3350 ≤ m → m ≤ 3439 → Coverage44 m) :
    WindowBound 3350 3439 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := by omega
  have hm : M.overhead ≤ 3439 := by omega
  have ml : win704523.lo ≤ M.overhead.toNat := by change 3350 ≤ M.overhead.toNat; omega
  have mh : M.overhead.toNat ≤ win704523.hi := by change M.overhead.toNat ≤ 3439; omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704523 w23_7045_window_dimensions M F h122 hm ml mh
  refine Koala7000.MiddleWindow7000.scoped_middle_from_banks
    Koala7014.IsolatedJet22J.isolated_jet_22J_7014 M F (coverage _ ml mh) h122 hm win704523 banks ?_
  exact scoped_end_budget_7045 (by decide) (by decide) w23_7045_sizes (by decide +kernel)
    w23_7045_plain w23_7045_pair w23_7045_triad w23_7045_nine w23_7045_long
    @Projection.projected3350_pair8_3439_7045 @Projection.projected3350_triad8_3439_7045
    @Projection.projected3350_triad9_3439_7045 @Projection.projected3350_triad11_3439_7045

#print axioms window_3350_3439_regular_7045

end Koala7039
