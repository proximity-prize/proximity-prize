import ProximityPrize.SubmissionLower.Band7063R522to530
import ProximityPrize.SubmissionLower.Band7063R531to539
import ProximityPrize.SubmissionLower.Band7063R540to549
import ProximityPrize.SubmissionLower.Band7063R550to559
import ProximityPrize.SubmissionLower.Band7063R560to569
import ProximityPrize.SubmissionLower.Band7063R570to579
import ProximityPrize.SubmissionLower.Band7063R580to589
import ProximityPrize.SubmissionLower.Band7063R590to599
import ProximityPrize.SubmissionLower.Band7063R600to609
import ProximityPrize.SubmissionLower.Band7063R610to619
import ProximityPrize.SubmissionLower.Band7063R620to629
import ProximityPrize.SubmissionLower.Band7063R630to639
import ProximityPrize.SubmissionLower.Band7063R640to649
import ProximityPrize.SubmissionLower.Band7063R650to658
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range522 : Works 522 658 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h530 : (P1.ModelAt.overhead M).toNat ≤ 530
  · exact Scan522to530.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h539 : (P1.ModelAt.overhead M).toNat ≤ 539
  · exact Scan531to539.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h549 : (P1.ModelAt.overhead M).toNat ≤ 549
  · exact Scan540to549.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h559 : (P1.ModelAt.overhead M).toNat ≤ 559
  · exact Scan550to559.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h569 : (P1.ModelAt.overhead M).toNat ≤ 569
  · exact Scan560to569.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h579 : (P1.ModelAt.overhead M).toNat ≤ 579
  · exact Scan570to579.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h589 : (P1.ModelAt.overhead M).toNat ≤ 589
  · exact Scan580to589.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h599 : (P1.ModelAt.overhead M).toNat ≤ 599
  · exact Scan590to599.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h609 : (P1.ModelAt.overhead M).toNat ≤ 609
  · exact Scan600to609.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h619 : (P1.ModelAt.overhead M).toNat ≤ 619
  · exact Scan610to619.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h629 : (P1.ModelAt.overhead M).toNat ≤ 629
  · exact Scan620to629.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h639 : (P1.ModelAt.overhead M).toNat ≤ 639
  · exact Scan630to639.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h649 : (P1.ModelAt.overhead M).toNat ≤ 649
  · exact Scan640to649.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan650to658.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range522
end Koala7054
