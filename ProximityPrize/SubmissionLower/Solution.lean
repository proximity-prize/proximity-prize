import ProximityPrize.SubmissionLower.CP_Protocol6971
set_option Elab.async false

theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6971 337612799 1073741824 :=
  Checkpoint.protocol6971

#print axioms ProximityPrize.Benchmark.candidate
