import ProximityPrize.SubmissionLower.Band78A1_Count
import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Low6978Below2324
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option autoImplicit false
set_option Elab.async false

/-!
# KoalaBear lower bound at radius 305/969

The proof uses agreement 179633. The low-height descent reaches 2331.
One transition proof covers 2332 through 2467. In that proof the two
graphs of incompatible pairs use separate seed-degree thresholds.
The remaining windows reach 2620 and 2775, followed by the far bound
inside the closing reduction. Module names retain the prior proof lineage.
-/

namespace ProximityPrize.Benchmark
open Koala6978
theorem candidate :
    ProtocolClaim 6980 305 969 := by
  apply Closing.protocol_of_positive_cover
  intro u D M Γ F h1 hi
  by_cases h : M.overhead ≤ 2331
  · exact ⟨1, h1, Closing.windowBudget_1_eq.symm ▸
      LowBelow2324.lowWindow2324 u D M Γ F h1 h⟩
  · have hM : M.overhead = P1.ModelAt.overhead M := rfl
    by_cases hm : M.overhead ≤ 2467
    · exact ⟨2332, by omega, (Band78A1.count_window M Γ F (by omega) hm).trans (by
        unfold Closing.windowBudget Closing.anchorReserve; decide)⟩
    · by_cases hn : M.overhead ≤ 2620
      · exact ⟨2468, by omega, (Band2429.count_window M Γ F (by omega) (by omega)).trans (by
          unfold Closing.windowBudget Closing.anchorReserve; decide)⟩
      · exact ⟨2621, by omega, (Band2581.count_window M Γ F (by omega) (by omega)).trans (by
          unfold Closing.windowBudget Closing.anchorReserve; decide)⟩
end ProximityPrize.Benchmark
