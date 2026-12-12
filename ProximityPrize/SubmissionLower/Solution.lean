import ProximityPrize.SubmissionLower.Closing6977
import ProximityPrize.SubmissionLower.Low6977Below2370

set_option Elab.async false

-- 69.77 (`A = 179,662`), submitted against `irs-reduction-threshold-v31`.

theorem ProximityPrize.Benchmark.candidate :
    ProximityPrize.Benchmark.ProtocolClaim 6977 174 553 :=
  Koala6977.Closing6977.claim_of_low Koala6977.LowWindow.lowWindow2370
