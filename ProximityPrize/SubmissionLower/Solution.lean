import ProximityPrize.SubmissionLower.Low6978Below2350
import ProximityPrize.SubmissionLower.Band78D_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option autoImplicit false
set_option Elab.async false

/-!
KoalaBear lower bound at agreement 179652.
The low window adapts the shadow filtration from proximity-prize PR 770
to degree 133421. The transition from 2351 through 2428 uses Band78D
from PR 769. Both build on earlier KoalaBear work including PRs 755 and 766.
PR 777 also guided changes to the descent and rank arguments.
Some inherited names and comments in the Jet4 modules refer to the
original 69.77 construction. Here below_2350 is applied at agreement
179652, with degree at most 133421 and overhead at most 2350.
-/
namespace ProximityPrize.Benchmark
open Koala6978.Closing

theorem candidate : ProtocolClaim 6978 45 143 := by
  apply protocol_of_positive_cover
  intro u D M Γ family pos upper
  by_cases a : M.overhead ≤ 2350
  · refine ⟨1, pos, ?_⟩
    rw [windowBudget_1_eq]
    exact Koala6978.LowBelow2350.below_2350 M Γ family pos a
  by_cases b : M.overhead ≤ 2428
  · refine ⟨2351, by omega, ?_⟩
    exact (Koala6978.Band78D.count_window M Γ family (by change 2351 ≤ M.overhead; omega) b).trans (by decide)
  by_cases c : M.overhead ≤ 2580
  · refine ⟨2429, by omega, ?_⟩
    exact (Koala6978.Band2429.count_window M Γ family (by change 2429 ≤ M.overhead; omega) c).trans (by decide)
  refine ⟨2581, by omega, ?_⟩
  exact (Koala6978.Band2581.count_window M Γ family (by change 2581 ≤ M.overhead; omega) upper).trans (by decide)

end ProximityPrize.Benchmark
