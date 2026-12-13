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
# IRS Reduction Threshold Lower Bound: `69.78` Bits (`ProtocolClaim 6978 45 143`)

Complete unconditional Lean 4 proof of `ProximityPrize.Benchmark.ProtocolClaim 6978 45 143`
(`A = 179,652`, `H = 33,911`, `radius = 45/143`) covering all `33,911` positive-overhead
heights across 8 windows:
- `[1, 2324]`: `Koala6978.LowBelow2324.lowWindow2324` (`Jet4` row-4 descent)
- `[2325, 2328]`: `Koala6978.Band78A1.count_window`
- `[2329, 2331]`: `Koala6978.Band78A2.count_window`
- `[2332, 2350]`: `Koala6978.Band78B.count_window`
- `[2351, 2428]`: `Koala6978.Band78D.count_window`
- `[2429, 2580]`: `Koala6978.Band2429.count_window`
- `[2581, 2733]`: `Koala6978.Band2581.count_window`
- `[2734, 33911]`: `Koala6978.Closing.far_window_33911` (`Far6978Geometry`)
-/

namespace ProximityPrize.Benchmark

private theorem wb_2325 : 274800623181535979 ≤ Koala6978.Closing.windowBudget 2325 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2329 : 274800627442948845 ≤ Koala6978.Closing.windowBudget 2329 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2332 : 274800631704361711 ≤ Koala6978.Closing.windowBudget 2332 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2351 : 274800650880719608 ≤ Koala6978.Closing.windowBudget 2351 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2429 : 274800733978270495 ≤ Koala6978.Closing.windowBudget 2429 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2581 : 274800895911959403 ≤ Koala6978.Closing.windowBudget 2581 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

theorem candidate : ProtocolClaim 6978 45 143 := by
  apply Koala6978.Closing.protocol_of_positive_cover
  intro u D M Γ hFam h1 h2733
  by_cases h2324 : M.overhead ≤ 2324
  · exact ⟨1, h1, Koala6978.Closing.windowBudget_1_eq.symm ▸
      Koala6978.LowBelow2324.lowWindow2324 u D M Γ hFam h1 h2324⟩
  · have hM : M.overhead = P1.ModelAt.overhead M := rfl
    by_cases h2328 : M.overhead ≤ 2328
    · exact ⟨2325, by omega, (Koala6978.Band78A1.count_window M Γ hFam (by omega) (by omega)).trans wb_2325⟩
    · by_cases h2331 : M.overhead ≤ 2331
      · exact ⟨2329, by omega, (Koala6978.Band78A2.count_window M Γ hFam (by omega) (by omega)).trans wb_2329⟩
      · by_cases h2350 : M.overhead ≤ 2350
        · exact ⟨2332, by omega, (Koala6978.Band78B.count_window M Γ hFam (by omega) (by omega)).trans wb_2332⟩
        · by_cases h2428 : M.overhead ≤ 2428
          · exact ⟨2351, by omega, (Koala6978.Band78D.count_window M Γ hFam (by omega) (by omega)).trans wb_2351⟩
          · by_cases h2580 : M.overhead ≤ 2580
            · exact ⟨2429, by omega, (Koala6978.Band2429.count_window M Γ hFam (by omega) (by omega)).trans wb_2429⟩
            · exact ⟨2581, by omega, (Koala6978.Band2581.count_window M Γ hFam (by omega) (by omega)).trans wb_2581⟩

end ProximityPrize.Benchmark
