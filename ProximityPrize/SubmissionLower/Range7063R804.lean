import ProximityPrize.SubmissionLower.Band7063R804to817
import ProximityPrize.SubmissionLower.Band7063R818to832
import ProximityPrize.SubmissionLower.Band7063R833to846
import ProximityPrize.SubmissionLower.Band7063R847to861
import ProximityPrize.SubmissionLower.Band7063R862to875
import ProximityPrize.SubmissionLower.Band7063R876to890
import ProximityPrize.SubmissionLower.Band7063R891to904
import ProximityPrize.SubmissionLower.Band7063R905to919
import ProximityPrize.SubmissionLower.Band7063R920to934
import ProximityPrize.SubmissionLower.Band7063R935to949
import ProximityPrize.SubmissionLower.Band7063R950to964
import ProximityPrize.SubmissionLower.Band7063R965to979
import ProximityPrize.SubmissionLower.Band7063R980to994
import ProximityPrize.SubmissionLower.Band7063R995to1009
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range804 : Works 804 1009 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h817 : (P1.ModelAt.overhead M).toNat ≤ 817
  · exact Scan804to817.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h832 : (P1.ModelAt.overhead M).toNat ≤ 832
  · exact Scan818to832.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h846 : (P1.ModelAt.overhead M).toNat ≤ 846
  · exact Scan833to846.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h861 : (P1.ModelAt.overhead M).toNat ≤ 861
  · exact Scan847to861.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h875 : (P1.ModelAt.overhead M).toNat ≤ 875
  · exact Scan862to875.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h890 : (P1.ModelAt.overhead M).toNat ≤ 890
  · exact Scan876to890.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h904 : (P1.ModelAt.overhead M).toNat ≤ 904
  · exact Scan891to904.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h919 : (P1.ModelAt.overhead M).toNat ≤ 919
  · exact Scan905to919.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h934 : (P1.ModelAt.overhead M).toNat ≤ 934
  · exact Scan920to934.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h949 : (P1.ModelAt.overhead M).toNat ≤ 949
  · exact Scan935to949.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h964 : (P1.ModelAt.overhead M).toNat ≤ 964
  · exact Scan950to964.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h979 : (P1.ModelAt.overhead M).toNat ≤ 979
  · exact Scan965to979.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h994 : (P1.ModelAt.overhead M).toNat ≤ 994
  · exact Scan980to994.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan995to1009.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range804
end Koala7054
