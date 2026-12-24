import ProximityPrize.SubmissionLower.Brook7101
import ProximityPrize.SubmissionLower.Grove7101

set_option autoImplicit false

/-- Split the last interval at the common boundary of the two certificates. -/
theorem Aster71.lastBands : Aster71.LastBands := by
  intro fam B V F a w h lo hi _
  by_cases small : B.natDegree ≤ a + 890
  · exact Aster71.through890 h fam.count fam.mass (by omega) small
  exact Iris71.Geo.high891 h fam.count fam.mass (by omega) (by omega)

theorem Koala7101.claim : ProximityPrize.Benchmark.ProtocolClaim 7101 566 1773 :=
  Koala7101.claim_of_last Aster71.lastBands
