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
# IRS reduction threshold lower bound at 69.81 bits

The agreement threshold is 179,623 and the radius is 283/899.
The low window uses seed degrees at most 16,800 and 28,800, contact order 13,370
and a partition of the divisor estimates into nine cases.
Six intermediate windows cover heights 2,381 through 2,798.
The terminal theorem covers the remaining heights through 33,969.

The proof builds on the public Koala submissions by SinatrasC (PR 755),
jonashertner (PR 769) and Mahmoud514 (PR 770). A preliminary search also
used an estimate from patternrecognition9-del (PR 775).
-/

namespace ProximityPrize.Benchmark

private theorem wb_2381 : 274794844868529405 ≤ Koala6978.Closing.windowBudget 2381 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2385 : 274794849129942271 ≤ Koala6978.Closing.windowBudget 2385 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2388 : 274794853391355137 ≤ Koala6978.Closing.windowBudget 2388 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2407 : 274794872567713034 ≤ Koala6978.Closing.windowBudget 2407 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2487 : 274794957795970354 ≤ Koala6978.Closing.windowBudget 2487 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2642 : 274795123991072128 ≤ Koala6978.Closing.windowBudget 2642 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

theorem candidate : ProtocolClaim 6981 283 899 := by
  apply Koala6978.Closing.protocol_of_positive_cover
  intro u D M Γ hFam h1 h2798
  by_cases h2380 : M.overhead ≤ 2380
  · exact ⟨1, h1, Koala6978.Closing.windowBudget_1_eq.symm ▸
      Koala6978.LowBelow2324.lowWindow2324 u D M Γ hFam h1 h2380⟩
  · have hM : M.overhead = P1.ModelAt.overhead M := rfl
    by_cases h2384 : M.overhead ≤ 2384
    · exact ⟨2381, by omega,
        (Koala6978.Band78A1.count_window M Γ hFam (by omega) (by omega)).trans wb_2381⟩
    by_cases h2387 : M.overhead ≤ 2387
    · exact ⟨2385, by omega,
        (Koala6978.Band78A2.count_window M Γ hFam (by omega) (by omega)).trans wb_2385⟩
    by_cases h2406 : M.overhead ≤ 2406
    · exact ⟨2388, by omega,
        (Koala6978.Band78B.count_window M Γ hFam (by omega) (by omega)).trans wb_2388⟩
    by_cases h2486 : M.overhead ≤ 2486
    · exact ⟨2407, by omega,
        (Koala6978.Band78D.count_window M Γ hFam (by omega) (by omega)).trans wb_2407⟩
    by_cases h2641 : M.overhead ≤ 2641
    · exact ⟨2487, by omega,
        (Koala6978.Band2429.count_window M Γ hFam (by omega) (by omega)).trans wb_2487⟩
    exact ⟨2642, by omega,
        (Koala6978.Band2581.count_window M Γ hFam (by omega) (by omega)).trans wb_2642⟩

end ProximityPrize.Benchmark
