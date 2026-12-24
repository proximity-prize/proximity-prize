import ProximityPrize.SubmissionLower.Band7063R659to668
import ProximityPrize.SubmissionLower.Band7063R669to677
import ProximityPrize.SubmissionLower.Band7063R678to687
import ProximityPrize.SubmissionLower.Band7063R688to697
import ProximityPrize.SubmissionLower.Band7063R698to706
import ProximityPrize.SubmissionLower.Band7063R707to716
import ProximityPrize.SubmissionLower.Band7063R717to725
import ProximityPrize.SubmissionLower.Band7063R726to735
import ProximityPrize.SubmissionLower.Band7063R736to745
import ProximityPrize.SubmissionLower.Band7063R746to754
import ProximityPrize.SubmissionLower.Band7063R755to764
import ProximityPrize.SubmissionLower.Band7063R765to774
import ProximityPrize.SubmissionLower.Band7063R775to788
import ProximityPrize.SubmissionLower.Band7063R789to803
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range659 : Works 659 803 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h668 : (P1.ModelAt.overhead M).toNat ≤ 668
  · exact Scan659to668.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h677 : (P1.ModelAt.overhead M).toNat ≤ 677
  · exact Scan669to677.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h687 : (P1.ModelAt.overhead M).toNat ≤ 687
  · exact Scan678to687.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h697 : (P1.ModelAt.overhead M).toNat ≤ 697
  · exact Scan688to697.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h706 : (P1.ModelAt.overhead M).toNat ≤ 706
  · exact Scan698to706.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h716 : (P1.ModelAt.overhead M).toNat ≤ 716
  · exact Scan707to716.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h725 : (P1.ModelAt.overhead M).toNat ≤ 725
  · exact Scan717to725.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h735 : (P1.ModelAt.overhead M).toNat ≤ 735
  · exact Scan726to735.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h745 : (P1.ModelAt.overhead M).toNat ≤ 745
  · exact Scan736to745.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h754 : (P1.ModelAt.overhead M).toNat ≤ 754
  · exact Scan746to754.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h764 : (P1.ModelAt.overhead M).toNat ≤ 764
  · exact Scan755to764.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h774 : (P1.ModelAt.overhead M).toNat ≤ 774
  · exact Scan765to774.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h788 : (P1.ModelAt.overhead M).toNat ≤ 788
  · exact Scan775to788.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan789to803.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range659
end Koala7054
