import ProximityPrize.SubmissionLower.Band78A1_ClassCert
import ProximityPrize.SubmissionLower.Band78A1_DegreeIntro

namespace Band78A1


/-!
# C15 - kernel-checkable certificate for the degree-split loss cell (`C15.DegreePointwise`)

Fork of the last part of `C10_ClassCert` (generator).  Reused unchanged from C10: the grid
lemmas, `gridOK` / `grid_sound`, `class_cost`, `tail_bound`, `Tied`, `billA` / `billB`.

Changes with respect to `C10.classPointwise_of_grid`:
* the stage bill is the bill of the base tier (`Tier.base`), with its own affine majorant `αN + β·r`;
* the surcharge bill of the first class has its own affine majorant `αSN + βS·rA`
  (`rA = headMass − headExit`), so the first class is priced with slopes `β + βS` (`gridGD`), the later
  classes with `β` (the shipped `Tied` data);
* `tierValid_of_fast`: the side conditions `TierValid` from Boolean checks.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace C15
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.WideData (freeShape reserve introIndices)
open Koala6978.Band78A1.WideShrink
open Koala6978.Band2429.ExactRank (rank)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open K1_14 (Shape)
open K1_14_2_2_2 (ordinaryBudget)
open P1_7_4 (Mass running weightedBill degreeVector introWeight dotQ dotQ_mono_mass)
open P1_7_4_3 (mix)
open C10

/-! ## Tier side conditions from Boolean checks -/

/-- A dummy profile with zero history: `rate_spec_of_fast` on it yields `RateOK` for arbitrary rate lists
(the soundness lemma of `checkRateOKListNear` is private in `Band78_WideShrink`). -/
def rateProf (rs hs : List ℕ) : Profile :=
  ⟨fun _ => ⟨0, 0, 0, 0⟩, List.replicate 25 (fun _ => 0), rs, hs, fun _ => 0, 0, 0, 0, 0⟩

theorem rateProf_history (rs hs : List ℕ) (i : ℕ) (hi : i < 25) :
    (rateProf rs hs).history i = fun _ => 0 := by
  interval_cases i <;> rfl

theorem rateOK_of_fast (rs hs : List ℕ) (h : checkRateOKListNear rs hs 25 = true) (i : Fin 25) :
    Band.near.RateOK ((rs.getD i.val 0 : ℕ) : ℚ) ((hs.getD i.val 0 : ℕ) : ℚ) :=
  (rate_spec_of_fast (rateProf rs hs) _ rfl h (List.all_eq_true.mpr fun j hj => decide_eq_true (by
    refine (min_le_right _ _).trans ?_
    rw [rateProf_history rs hs j (List.mem_range.mp hj)]
    unfold dot4
    simp only [mul_zero, add_zero]
    exact Nat.cast_nonneg _)) i).1

/-! ## Affine majorant of a stage bill with arbitrary weights -/

/-! ## The first class with its surcharge -/

end

end C15

end Band78A1
