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

theorem tierValid_of_fast (prof : Profile) (t : Tier) (i1 : Fin 25) (is : List (Fin 25))
    (cA cB : Fin 4 → ℕ) (hint : introIndices = i1 :: is)
    (hcA : ∀ k, capA i1 k ≤ cA k) (hcB : ∀ k, capB (prof.movingShape 0) i1 is k ≤ cB k)
    (hmono : (List.range 25).all (fun i => Nat.ble (t.aB i) (t.aA i)) = true)
    (hrB : checkRateOKListNear t.rateB t.height 25 = true)
    (hrA : checkRateOKListNear t.rateA t.height 25 = true)
    (hdB : (List.range 25).all (fun i => decide (dot4 (prof.cutWeight 0 i)
      (fun k => min (prof.history i k) ((cB k : ℕ) : ℚ)) ≤ ((t.aB i : ℕ) : ℚ))) = true)
    (hdA : (List.range 25).all (fun i => decide (dot4 (prof.cutWeight 0 i)
      (fun k => min (prof.history i k) ((cA k : ℕ) : ℚ)) ≤ ((t.aA i : ℕ) : ℚ))) = true) :
    TierValid prof t i1 is where
  intro := hint
  mono i := Nat.le_of_ble_eq_true (List.all_eq_true.mp hmono i.val (List.mem_range.mpr i.isLt))
  okB i := rateOK_of_fast _ _ hrB i
  okA i := rateOK_of_fast _ _ hrA i
  specB i := by
    have h := of_decide_eq_true (List.all_eq_true.mp hdB i.val (List.mem_range.mpr i.isLt))
    rw [← dotQ_eq_dot4] at h
    exact (dotQ_mono_mass (fun _ => Nat.cast_nonneg _)
      (fun k => min_le_min le_rfl ((Nat.cast_le (α := ℚ)).mpr (hcB k)))).trans h
  specA i := by
    have h := of_decide_eq_true (List.all_eq_true.mp hdA i.val (List.mem_range.mpr i.isLt))
    rw [← dotQ_eq_dot4] at h
    exact (dotQ_mono_mass (fun _ => Nat.cast_nonneg _)
      (fun k => min_le_min le_rfl ((Nat.cast_le (α := ℚ)).mpr (hcA k)))).trans h

/-! ## Affine majorant of a stage bill with arbitrary weights -/







































/-! ## The first class with its surcharge -/

/-- Grid data of the first class: the shipped `Tied` data `g` (slopes `β` of the base bill) with the
surcharge slopes added, and the bound `L`. -/
def gridGD (g : GD) (βS : Fin 4 → ℕ) (L : ℕ) : GD :=
  ⟨g.U, g.J, g.B, g.c0, g.c1, g.c2, g.β0 + βS 0, g.β1 + βS 1, g.β2 + βS 2, g.β3 + βS 3, L⟩

/-- Linear part of the surcharge bill. -/
def headSur (βS : Fin 4 → ℕ) (i1 : Fin 25) (cl : List ClassData) : ℕ :=
  βS 0 * (headMass i1 cl 0 - headExit cl 0) + βS 1 * (headMass i1 cl 1 - headExit cl 1) +
  βS 2 * (headMass i1 cl 2 - headExit cl 2) + βS 3 * (headMass i1 cl 3 - headExit cl 3)













































































































































end

end C15

end Band78A1
