import ProximityPrize.SubmissionLower.Band7063R361to365
import ProximityPrize.SubmissionLower.Band7063R366to370
import ProximityPrize.SubmissionLower.Band7063R371to375
import ProximityPrize.SubmissionLower.Band7063R376to380
import ProximityPrize.SubmissionLower.Band7063R381to385
import ProximityPrize.SubmissionLower.Band7063R386to390
import ProximityPrize.SubmissionLower.Band7063R391to395
import ProximityPrize.SubmissionLower.Band7063R396to400
import ProximityPrize.SubmissionLower.Band7063R401to407
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range361 : Works 361 407 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h365 : (P1.ModelAt.overhead M).toNat ≤ 365
  · exact Scan361to365.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h370 : (P1.ModelAt.overhead M).toNat ≤ 370
  · exact Scan366to370.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h375 : (P1.ModelAt.overhead M).toNat ≤ 375
  · exact Scan371to375.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h380 : (P1.ModelAt.overhead M).toNat ≤ 380
  · exact Scan376to380.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h385 : (P1.ModelAt.overhead M).toNat ≤ 385
  · exact Scan381to385.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h390 : (P1.ModelAt.overhead M).toNat ≤ 390
  · exact Scan386to390.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h395 : (P1.ModelAt.overhead M).toNat ≤ 395
  · exact Scan391to395.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h400 : (P1.ModelAt.overhead M).toNat ≤ 400
  · exact Scan396to400.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan401to407.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range361
end Koala7054
