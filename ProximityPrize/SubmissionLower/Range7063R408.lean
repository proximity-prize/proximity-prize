import ProximityPrize.SubmissionLower.Band7063R408to414
import ProximityPrize.SubmissionLower.Band7063R415to422
import ProximityPrize.SubmissionLower.Band7063R423to429
import ProximityPrize.SubmissionLower.Band7063R430to437
import ProximityPrize.SubmissionLower.Band7063R438to445
import ProximityPrize.SubmissionLower.Band7063R446to453
import ProximityPrize.SubmissionLower.Band7063R454to461
import ProximityPrize.SubmissionLower.Band7063R462to470
import ProximityPrize.SubmissionLower.Band7063R471to478
import ProximityPrize.SubmissionLower.Band7063R479to486
import ProximityPrize.SubmissionLower.Band7063R487to494
import ProximityPrize.SubmissionLower.Band7063R495to503
import ProximityPrize.SubmissionLower.Band7063R504to512
import ProximityPrize.SubmissionLower.Band7063R513to521
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range408 : Works 408 521 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h414 : (P1.ModelAt.overhead M).toNat ≤ 414
  · exact Scan408to414.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h422 : (P1.ModelAt.overhead M).toNat ≤ 422
  · exact Scan415to422.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h429 : (P1.ModelAt.overhead M).toNat ≤ 429
  · exact Scan423to429.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h437 : (P1.ModelAt.overhead M).toNat ≤ 437
  · exact Scan430to437.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h445 : (P1.ModelAt.overhead M).toNat ≤ 445
  · exact Scan438to445.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h453 : (P1.ModelAt.overhead M).toNat ≤ 453
  · exact Scan446to453.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h461 : (P1.ModelAt.overhead M).toNat ≤ 461
  · exact Scan454to461.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h470 : (P1.ModelAt.overhead M).toNat ≤ 470
  · exact Scan462to470.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h478 : (P1.ModelAt.overhead M).toNat ≤ 478
  · exact Scan471to478.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h486 : (P1.ModelAt.overhead M).toNat ≤ 486
  · exact Scan479to486.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h494 : (P1.ModelAt.overhead M).toNat ≤ 494
  · exact Scan487to494.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h503 : (P1.ModelAt.overhead M).toNat ≤ 503
  · exact Scan495to503.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h512 : (P1.ModelAt.overhead M).toNat ≤ 512
  · exact Scan504to512.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan513to521.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range408
end Koala7054
