import ProximityPrize.SubmissionLower.MasterBridge6977
import ProximityPrize.SubmissionLower.Band2429_Count
import ProximityPrize.SubmissionLower.Band2581_Count
import ProximityPrize.SubmissionLower.Low6977Below2370
import ProximityPrize.SubmissionLower.Band2351_Count

set_option Elab.async false

open Koala6977.Closing in
theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6977 174 553 := by
  apply protocol_of_positive_cover
  intro u D M Γ F lo hi
  by_cases h : M.overhead ≤ 2428
  · by_cases h0 : M.overhead ≤ 2370
    · refine ⟨1, lo, ?_⟩
      rw [windowBudget_1_eq]
      exact Koala6977.LowPrefix.below_2370 M Γ F lo h0
    · refine ⟨2371, by omega, ?_⟩
      rw [windowBudget_2371_eq]
      exact (Koala6976.Band2351.count_window M Γ F (by omega) h).trans (by decide)
  by_cases h' : M.overhead ≤ 2580
  · refine ⟨2429, by omega, ?_⟩
    rw [windowBudget_2429_eq]
    exact Koala6978.Band2429.count_window M Γ F (by omega) h'
  · refine ⟨2581, by omega, ?_⟩
    rw [windowBudget_2581_eq]
    exact Koala6978.Band2581.count_window M Γ F (by omega) hi
