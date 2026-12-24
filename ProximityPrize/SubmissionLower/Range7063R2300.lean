import ProximityPrize.SubmissionLower.Band7063R2300to2322
import ProximityPrize.SubmissionLower.Band7063R2323to2345
import ProximityPrize.SubmissionLower.Band7063R2346to2368
import ProximityPrize.SubmissionLower.Band7063R2369to2391
import ProximityPrize.SubmissionLower.Band7063R2392to2414
import ProximityPrize.SubmissionLower.Band7063R2415to2437
import ProximityPrize.SubmissionLower.Band7063R2438to2459
import ProximityPrize.SubmissionLower.Band7063R2460to2481
import ProximityPrize.SubmissionLower.Band7063R2482to2503
import ProximityPrize.SubmissionLower.Band7063R2504to2525
import ProximityPrize.SubmissionLower.Band7063R2526to2547
import ProximityPrize.SubmissionLower.Band7063R2548to2569
import ProximityPrize.SubmissionLower.Band7063R2570to2592
import ProximityPrize.SubmissionLower.Band7063R2593to2615
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range2300 : Works 2300 2615 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h2322 : (P1.ModelAt.overhead M).toNat ≤ 2322
  · exact Scan2300to2322.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2345 : (P1.ModelAt.overhead M).toNat ≤ 2345
  · exact Scan2323to2345.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2368 : (P1.ModelAt.overhead M).toNat ≤ 2368
  · exact Scan2346to2368.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2391 : (P1.ModelAt.overhead M).toNat ≤ 2391
  · exact Scan2369to2391.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2414 : (P1.ModelAt.overhead M).toNat ≤ 2414
  · exact Scan2392to2414.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2437 : (P1.ModelAt.overhead M).toNat ≤ 2437
  · exact Scan2415to2437.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2459 : (P1.ModelAt.overhead M).toNat ≤ 2459
  · exact Scan2438to2459.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2481 : (P1.ModelAt.overhead M).toNat ≤ 2481
  · exact Scan2460to2481.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2503 : (P1.ModelAt.overhead M).toNat ≤ 2503
  · exact Scan2482to2503.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2525 : (P1.ModelAt.overhead M).toNat ≤ 2525
  · exact Scan2504to2525.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2547 : (P1.ModelAt.overhead M).toNat ≤ 2547
  · exact Scan2526to2547.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2569 : (P1.ModelAt.overhead M).toNat ≤ 2569
  · exact Scan2548to2569.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2592 : (P1.ModelAt.overhead M).toNat ≤ 2592
  · exact Scan2570to2592.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2593to2615.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range2300
end Koala7054
