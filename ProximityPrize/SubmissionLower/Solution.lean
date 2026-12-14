import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Low6978Below2324
import ProximityPrize.SubmissionLower.Band78A1_Count
import ProximityPrize.SubmissionLower.Band78D_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option autoImplicit false
set_option Elab.async false

/-!
# IRS reduction threshold lower bound at 69.82 bits

The agreement threshold is 179,613 and the radius is 295/937.
The low window uses seed degrees at most 16,600 and 29,400, contact order 13,063
and a partition of the divisor estimates into nine cases.
Four intermediate windows cover heights 2,370 through 2,821.
The terminal theorem covers the remaining heights through 33,989.

The proof builds on the public Koala submissions by SinatrasC (PRs 755 and 784),
jonashertner (PR 769) and Mahmoud514 (PR 770). A preliminary search also
used an estimate from patternrecognition9-del (PR 775).
-/

namespace ProximityPrize.Benchmark

private theorem wb_2370 : 274794713974911639 ≤ Koala6978.Closing.windowBudget 2370 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2427 : 274794773634691763 ≤ Koala6978.Closing.windowBudget 2427 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2507 : 274794858862949083 ≤ Koala6978.Closing.windowBudget 2507 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

private theorem wb_2663 : 274795025058050857 ≤ Koala6978.Closing.windowBudget 2663 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve
  decide

theorem candidate : ProtocolClaim 6982 295 937 := by
  apply Koala6978.Closing.protocol_of_positive_cover
  intro u D M Γ hFam h1 h2821
  by_cases h2369 : M.overhead ≤ 2369
  · exact ⟨1, h1, Koala6978.Closing.windowBudget_1_eq.symm ▸
      Koala6978.LowBelow2324.lowWindow2324 u D M Γ hFam h1 h2369⟩
  · have hM : M.overhead = P1.ModelAt.overhead M := rfl
    by_cases h2426 : M.overhead ≤ 2426
    · exact ⟨2370, by omega,
        (Koala6978.Band78A1.count_window M Γ hFam (by omega) (by omega)).trans wb_2370⟩
    by_cases h2506 : M.overhead ≤ 2506
    · exact ⟨2427, by omega,
        (Koala6978.Band78D.count_window M Γ hFam (by omega) (by omega)).trans wb_2427⟩
    by_cases h2662 : M.overhead ≤ 2662
    · exact ⟨2507, by omega,
        (Koala6978.Band2429.count_window M Γ hFam (by omega) (by omega)).trans wb_2507⟩
    exact ⟨2663, by omega,
        (Koala6978.Band2581.count_window M Γ hFam (by omega) (by omega)).trans wb_2663⟩

end ProximityPrize.Benchmark
