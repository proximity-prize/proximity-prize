import ProximityPrize.SubmissionLower.Band7063R1228to1243
import ProximityPrize.SubmissionLower.Band7063R1244to1259
import ProximityPrize.SubmissionLower.Band7063R1260to1274
import ProximityPrize.SubmissionLower.Band7063R1275to1290
import ProximityPrize.SubmissionLower.Band7063R1291to1306
import ProximityPrize.SubmissionLower.Band7063R1307to1322
import ProximityPrize.SubmissionLower.Band7063R1323to1338
import ProximityPrize.SubmissionLower.Band7063R1339to1354
import ProximityPrize.SubmissionLower.Band7063R1355to1369
import ProximityPrize.SubmissionLower.Band7063R1370to1385
import ProximityPrize.SubmissionLower.Band7063R1386to1401
import ProximityPrize.SubmissionLower.Band7063R1402to1417
import ProximityPrize.SubmissionLower.Band7063R1418to1433
import ProximityPrize.SubmissionLower.Band7063R1434to1449
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range1228 : Works 1228 1449 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1243 : (P1.ModelAt.overhead M).toNat ≤ 1243
  · exact Scan1228to1243.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1259 : (P1.ModelAt.overhead M).toNat ≤ 1259
  · exact Scan1244to1259.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1274 : (P1.ModelAt.overhead M).toNat ≤ 1274
  · exact Scan1260to1274.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1290 : (P1.ModelAt.overhead M).toNat ≤ 1290
  · exact Scan1275to1290.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1306 : (P1.ModelAt.overhead M).toNat ≤ 1306
  · exact Scan1291to1306.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1322 : (P1.ModelAt.overhead M).toNat ≤ 1322
  · exact Scan1307to1322.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1338 : (P1.ModelAt.overhead M).toNat ≤ 1338
  · exact Scan1323to1338.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1354 : (P1.ModelAt.overhead M).toNat ≤ 1354
  · exact Scan1339to1354.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1369 : (P1.ModelAt.overhead M).toNat ≤ 1369
  · exact Scan1355to1369.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1385 : (P1.ModelAt.overhead M).toNat ≤ 1385
  · exact Scan1370to1385.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1401 : (P1.ModelAt.overhead M).toNat ≤ 1401
  · exact Scan1386to1401.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1417 : (P1.ModelAt.overhead M).toNat ≤ 1417
  · exact Scan1402to1417.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1433 : (P1.ModelAt.overhead M).toNat ≤ 1433
  · exact Scan1418to1433.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan1434to1449.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range1228
end Koala7054
