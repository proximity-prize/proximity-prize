import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Low6978Below2324
import ProximityPrize.SubmissionLower.Band78A1_Count
import ProximityPrize.SubmissionLower.Band78A2_Count
import ProximityPrize.SubmissionLower.Band78B_Count
import ProximityPrize.SubmissionLower.Band78D_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option autoImplicit false
set_option Elab.async false

/-!
# IRS reduction threshold lower bound at 69.79 bits

The candidate covers the positive overhead interval through 2,753.
The closing theorem supplies the remaining interval through 33,929.

The proof adapts the public Koala submissions by SinatrasC (PR 755),
jonashertner (PR 769) and Mahmoud514 (PR 770).
-/

namespace ProximityPrize.Benchmark

private theorem wb_2343 : 274800562983241736 ≤ Koala6978.Closing.windowBudget 2343 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2347 : 274800567244654602 ≤ Koala6978.Closing.windowBudget 2347 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2350 : 274800571506067468 ≤ Koala6978.Closing.windowBudget 2350 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2369 : 274800590682425365 ≤ Koala6978.Closing.windowBudget 2369 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2447 : 274800673779976252 ≤ Koala6978.Closing.windowBudget 2447 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2600 : 274800837844371593 ≤ Koala6978.Closing.windowBudget 2600 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

theorem candidate : ProtocolClaim 6979 1843 5856 := by
  apply Koala6978.Closing.protocol_of_positive_cover
  intro u D M Γ hFam h1 h2753
  by_cases h2342 : M.overhead ≤ 2342
  · exact ⟨1, h1, Koala6978.Closing.windowBudget_1_eq.symm ▸
      Koala6978.LowBelow2324.lowWindow2324 u D M Γ hFam h1 h2342⟩
  · have hM : M.overhead = P1.ModelAt.overhead M := rfl
    by_cases h2346 : M.overhead ≤ 2346
    · exact ⟨2343, by omega, (Koala6978.Band78A1.count_window M Γ hFam (by omega) (by omega)).trans wb_2343⟩
    · by_cases h2349 : M.overhead ≤ 2349
      · exact ⟨2347, by omega, (Koala6978.Band78A2.count_window M Γ hFam (by omega) (by omega)).trans wb_2347⟩
      · by_cases h2368 : M.overhead ≤ 2368
        · exact ⟨2350, by omega, (Koala6978.Band78B.count_window M Γ hFam (by omega) (by omega)).trans wb_2350⟩
        · by_cases h2446 : M.overhead ≤ 2446
          · exact ⟨2369, by omega, (Koala6978.Band78D.count_window M Γ hFam (by omega) (by omega)).trans wb_2369⟩
          · by_cases h2599 : M.overhead ≤ 2599
            · exact ⟨2447, by omega, (Koala6978.Band2429.count_window M Γ hFam (by omega) (by omega)).trans wb_2447⟩
            · exact ⟨2600, by omega, (Koala6978.Band2581.count_window M Γ hFam (by omega) (by omega)).trans wb_2600⟩

end ProximityPrize.Benchmark
