import ProximityPrize.SubmissionLower.Band2327_NearModel
import ProximityPrize.SubmissionLower.Seed12Rescue2295
import ProximityPrize.SubmissionLower.Z6969Pack0724

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6971.Band2327

open _root_.Lower6960.Far6969RescueGeometry (Model Family)
open K1 (K I p)
open K1_14 (Jet jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open _root_.Research6969
open Polynomial
open scoped Classical

/-- Complete Route-A count theorem on `[2326, 2329]` (`A = 179,720`, `H = 33,775`) given ONLY
the one-shot `Seed 1..18` zero-locus rescue bound (`Order2` Mechanism 1, `P.rescue = ∅`,
ZERO `HighTerminal` tables!). -/
theorem count_of_seedRescue
    (hRescue : Koala6971.Band2327.NearModel.SeedZeroRescue 2326 2329)
    {u del} (M : Model u del) {Γ : Finset K}
    (F : Family M Γ) (lo : 2326 ≤ M.overhead) (hi : M.overhead ≤ 2329) :
    Γ.card ≤ 274817704529640950 := by
  obtain ⟨D, ⟨Crt⟩, safe, res⟩ := _root_.Lower6960.Far6969PoleChart.of_family M F
  obtain ⟨out⟩ := NearModel.route hRescue F Crt (by omega) (by omega) safe res
  have nodes : ∀ i : I, (poleProduct D).eval (algebraMap K K1_14.L (K1.node i)) ≠ 0 := by
    intro i
    change (poleProduct D).eval (nodeL i) ≠ 0
    rw [poleProduct, eval_mul]
    exact mul_ne_zero (safe 0 i) (safe 1 i)
  cases out with
  | ordinary P =>
    exact OrdinaryClaim.count_near F Crt P (by omega) (by omega) nodes res
  | quadratic19 P =>
    exact OrdinaryClaim.count_quad19 F Crt P (by omega) (by omega) nodes res

private theorem seedCap_le_budget_1_18 {s : ℕ} (hs1 : 1 ≤ s) (hs18 : s ≤ 18) :
    Koala6971.Order2.seedCap s ≤ NearModel.seedZeroBudget s := by
  interval_cases s <;> decide

/-- **UNCONDITIONAL `[2326, 2329]` COUNT THEOREM (`A = 179,720`, `H = 33,775`):**
Closes all 4 heights `2326 ≤ M.overhead ≤ 2329` with `Γ.card ≤ 274817704529640950`,
discharging `Seed 1..18` unconditionally via `Koala6971.Order2.seed_zero_card_le`
(`Seed12Rescue2295.lean`, `+18.9 Q .. +34.2 Q` margin, ZERO `HighTerminal` tables,
only `[propext, Classical.choice, Quot.sound]`). -/
theorem count {u del} (M : Model u del) (Γ : Finset K)
    (F : Family M Γ) (lo : 2326 ≤ M.overhead) (hi : M.overhead ≤ 2329) :
    Γ.card ≤ 274817704529640950 := by
  apply count_of_seedRescue _ M F lo hi
  intro u' del' M' Γ' F' D' Crt' _hlo hhi hnoPole hres G hprime hslope hjet hs1 hs18
  exact (Koala6971.Order2.seed_zero_card_le F' (Finset.filter_subset _ Γ') Crt'
    (by omega) hhi hnoPole hres hs1 hs18 hprime hslope hjet le_rfl
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)).trans (seedCap_le_budget_1_18 hs1 hs18)

end Koala6971.Band2327
