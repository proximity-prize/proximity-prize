import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Low6978Below2324
import ProximityPrize.SubmissionLower.Band78A1_Count
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count

set_option autoImplicit false
set_option Elab.async false

/-!
# IRS Reduction Threshold Lower Bound: `69.79` Bits (`ProtocolClaim 6979 1843 5856`)

Lean 4 candidate for `ProximityPrize.Benchmark.ProtocolClaim 6979 1843 5856`
(`A = 179,643`, `H = 33,929`, `radius = 1843/5856`) covering all `33,929` positive-overhead
heights across 5 windows:
- `[1, 2344]`: `Koala6978.LowBelow2324.lowWindow2324` (`Jet4` row-4 descent)
- `[2345, 2448]`: `Koala6978.Band78A1.count_window` (one band from the start height to the top of the old `D` window)
- `[2449, 2600]`: `Koala6978.Band2429.count_window`
- `[2601, 2753]`: `Koala6978.Band2581.count_window`
- `[2754, 33929]`: `Koala6978.Closing.far_window_33911` (`Far6978Geometry`)
-/

namespace ProximityPrize.Benchmark

private theorem wb_2325 : 274800565113948169 ≤ Koala6978.Closing.windowBudget 2345 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2429 : 274800654603618355 ≤ Koala6978.Closing.windowBudget 2449 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

private theorem wb_2581 : 274800816537307263 ≤ Koala6978.Closing.windowBudget 2601 := by
  unfold Koala6978.Closing.windowBudget Koala6978.Closing.anchorReserve; decide

theorem candidate : ProtocolClaim 6979 1843 5856 := by
  apply Koala6978.Closing.protocol_of_positive_cover
  intro u D M Γ hFam h1 h2753
  by_cases h2324 : M.overhead ≤ 2344
  · exact ⟨1, h1, Koala6978.Closing.windowBudget_1_eq.symm ▸
      Koala6978.LowBelow2324.lowWindow2324 u D M Γ hFam h1 h2324⟩
  · have hM : M.overhead = P1.ModelAt.overhead M := rfl
    by_cases h2428 : M.overhead ≤ 2448
    · exact ⟨2345, by omega, (Koala6978.Band78A1.count_window M Γ hFam (by omega) (by omega)).trans wb_2325⟩
    · by_cases h2580 : M.overhead ≤ 2600
      · exact ⟨2449, by omega, (Koala6978.Band2429.count_window M Γ hFam (by omega) (by omega)).trans wb_2429⟩
      · exact ⟨2601, by omega, (Koala6978.Band2581.count_window M Γ hFam (by omega) (by omega)).trans wb_2581⟩

end ProximityPrize.Benchmark
