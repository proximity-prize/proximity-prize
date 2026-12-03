import ProximityPrize.SubmissionLower.MasterBridge6971
import ProximityPrize.SubmissionLower.Low6971Below2294
import ProximityPrize.SubmissionLower.Band2295_Count
import ProximityPrize.SubmissionLower.Band2327_Count
import ProximityPrize.SubmissionLower.M6971MiddleWindow

set_option Elab.async false

theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6971 194 617 := by
  refine Koala6971.Closing.protocol_of_2294_and_2295 ?_ ?_
  · intro _ _ M _ F lo hi
    exact Koala6971.LowBelow2294.below_2294 M F lo hi
  · intro u D M Γ F lo hi
    by_cases h1 : P1.ModelAt.overhead M ≤ 2325
    · exact Koala6971.Band2295.count M Γ F lo h1
    · by_cases h2 : P1.ModelAt.overhead M ≤ 2329
      · exact Koala6971.Band2327.count M Γ F (by omega) h2
      · exact Koala6971.MiddleWindow.MiddleWindow2579 u D M Γ F (by omega) hi

#print axioms ProximityPrize.Benchmark.candidate
