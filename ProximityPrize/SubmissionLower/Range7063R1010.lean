import ProximityPrize.SubmissionLower.Band7063R1010to1024
import ProximityPrize.SubmissionLower.Band7063R1025to1039
import ProximityPrize.SubmissionLower.Band7063R1040to1054
import ProximityPrize.SubmissionLower.Band7063R1055to1069
import ProximityPrize.SubmissionLower.Band7063R1070to1084
import ProximityPrize.SubmissionLower.Band7063R1085to1099
import ProximityPrize.SubmissionLower.Band7063R1100to1115
import ProximityPrize.SubmissionLower.Band7063R1116to1131
import ProximityPrize.SubmissionLower.Band7063R1132to1147
import ProximityPrize.SubmissionLower.Band7063R1148to1163
import ProximityPrize.SubmissionLower.Band7063R1164to1179
import ProximityPrize.SubmissionLower.Band7063R1180to1195
import ProximityPrize.SubmissionLower.Band7063R1196to1211
import ProximityPrize.SubmissionLower.Band7063R1212to1227
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range1010 : Works 1010 1227 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1024 : (P1.ModelAt.overhead M).toNat ≤ 1024
  · exact Scan1010to1024.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1039 : (P1.ModelAt.overhead M).toNat ≤ 1039
  · exact Scan1025to1039.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1054 : (P1.ModelAt.overhead M).toNat ≤ 1054
  · exact Scan1040to1054.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1069 : (P1.ModelAt.overhead M).toNat ≤ 1069
  · exact Scan1055to1069.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1084 : (P1.ModelAt.overhead M).toNat ≤ 1084
  · exact Scan1070to1084.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1099 : (P1.ModelAt.overhead M).toNat ≤ 1099
  · exact Scan1085to1099.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1115 : (P1.ModelAt.overhead M).toNat ≤ 1115
  · exact Scan1100to1115.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1131 : (P1.ModelAt.overhead M).toNat ≤ 1131
  · exact Scan1116to1131.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1147 : (P1.ModelAt.overhead M).toNat ≤ 1147
  · exact Scan1132to1147.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1163 : (P1.ModelAt.overhead M).toNat ≤ 1163
  · exact Scan1148to1163.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1179 : (P1.ModelAt.overhead M).toNat ≤ 1179
  · exact Scan1164to1179.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1195 : (P1.ModelAt.overhead M).toNat ≤ 1195
  · exact Scan1180to1195.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1211 : (P1.ModelAt.overhead M).toNat ≤ 1211
  · exact Scan1196to1211.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan1212to1227.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range1010
end Koala7054
