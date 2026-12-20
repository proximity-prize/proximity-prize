import ProximityPrize.SubmissionLower.MiddleW23Cell7045
import ProximityPrize.SubmissionLower.MiddleClosingRegularQuotes7045
import ProximityPrize.SubmissionLower.W23NarrowOracle7045
import ProximityPrize.SubmissionLower.W23HardDispatch7045
import ProximityPrize.SubmissionLower.W23WideSingletonQuotes7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset Koala7000.Anchor25QCert Koala7000.Cascade26A Koala7000.Closing Koala7000.MiddleBanks
open Koala7014.Bezout4Cap Koala7014.ReverseCheck Koala7024 Koala7024.Contact

structure W23Payment7045 : Prop where
  joint : ∃ ss, (∀ s ∈ ss, scopedReady win704523 s) ∧
    scopedListOK win704523 .plain win704523.skI.A ss ∧
    jointSingletonChecks win704523 w23JointLow w23JointX w23JointY w23JointX ss ∧
    singletonGuards (pricing (xPlan win704523)) w23JointX w23JointY w23JointX ∧
    checks (xPlan win704523) (.custom 11 2 4) ∧
    jointSingletonTotal win704523 (.custom 11 2 4) w23JointLow w23JointX w23JointY w23JointX ss ≤ middleCap
  pencils : scopedFeasible win704523 (.custom 11 2 4) 27760000000000000

theorem middle_3350_3439_7045 (payment : W23Payment7045) :
    WindowBound 3350 3439 272878210606244935 := by
  intro u d M Γ F hlo hhi
  have h122 : (122 : ℤ) ≤ M.overhead := by omega
  have ml : 3350 ≤ M.overhead.toNat := by omega
  have mh : M.overhead.toNat ≤ 3439 := by omega
  obtain ⟨banks⟩ := middle_banks_of_checks win704523 w23_7045_window_dimensions M F h122 hhi ml mh
  refine Koala7000.MiddleWindow7000.scoped_middle_with_completion
    Koala7014.IsolatedJet22J.isolated_jet_22J_7014 M F h122 hhi win704523 banks
    w23_7045_sizes.1 w23_7045_sizes.2.1 w23_7045_sizes.2.2.1 w23_7045_sizes.2.2.2 ?_
  intro A D hA hg8 hg9 copy initial dataP offer
  have regular : W23RegularQuotes M.overhead.toNat := fun hreg hpatch =>
    ClosingRegular7045.quote (by omega) mh hreg hpatch
  obtain ⟨menu, narrow⟩ := w23_narrow_oracle M F regular ml mh win704523 (by decide) (by decide)
    banks.P1 banks.P1_ne banks.P1_amb hA D hg8 hg9
  let start : OmissionStart D := ⟨copy, w23_7045_sizes.2.1, initial⟩
  have pack : W23StageSource F A := by
    intro ss ready
    exact ⟨dataP.last, dataP.headChamber, fun s hs => offer s (ready s hs), dataP.quote⟩
  have paid {e k} (h : scopedFeasible win704523 e k) : ScopedPayable M F A win704523 e k :=
    scoped_offer_paid dataP offer h
  apply scopedCompleteOmissions start (paid w23_7045_plain) narrow
  refine w23_omission_dispatch start menu pack payment.joint payment.pencils hA h122 hhi ml mh
    W23WideSingletonQuotes7045.quote @Projection.projected3350_pair8_3439_7045 narrow ?_
  intro p hi hp _ he
  exact scoped_end_settle_7045 (by decide) (by decide) (by decide +kernel)
    w23_7045_pair w23_7045_triad w23_7045_nine w23_7045_long
    @Projection.projected3350_pair8_3439_7045 @Projection.projected3350_triad8_3439_7045
    @Projection.projected3350_triad9_3439_7045 @Projection.projected3350_triad11_3439_7045
    h122 hhi ml mh hA menu (w23_small_value M F ml banks.Dpole banks.hres hA) paid hi hp he

#print axioms middle_3350_3439_7045

end Koala7039
