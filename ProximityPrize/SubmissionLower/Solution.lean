import ProximityPrize.SubmissionLower.Closing6973Middle
import ProximityPrize.SubmissionLower.M6973MiddleWindow

set_option Elab.async false

theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6973 423 1345 :=
  Koala6973.Closing.protocol_of_middle (by
    intro u D M Γ F lo hi
    exact Koala6973.MiddleWindow.MiddleWindow2622 u D M Γ F lo hi)

#print axioms ProximityPrize.Benchmark.candidate
