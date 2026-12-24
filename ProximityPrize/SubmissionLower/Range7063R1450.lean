import ProximityPrize.SubmissionLower.Band7063R1450to1474
import ProximityPrize.SubmissionLower.Band7063R1475to1499
import ProximityPrize.SubmissionLower.Band7063R1500to1524
import ProximityPrize.SubmissionLower.Band7063R1525to1549
import ProximityPrize.SubmissionLower.Band7063R1550to1574
import ProximityPrize.SubmissionLower.Band7063R1575to1599
import ProximityPrize.SubmissionLower.Band7063R1600to1624
import ProximityPrize.SubmissionLower.Band7063R1625to1649
import ProximityPrize.SubmissionLower.Band7063R1650to1674
import ProximityPrize.SubmissionLower.Band7063R1675to1699
import ProximityPrize.SubmissionLower.Band7063R1700to1724
import ProximityPrize.SubmissionLower.Band7063R1725to1749
import ProximityPrize.SubmissionLower.Band7063R1750to1774
import ProximityPrize.SubmissionLower.Band7063R1775to1799
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range1450 : Works 1450 1799 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1474 : (P1.ModelAt.overhead M).toNat ≤ 1474
  · exact Scan1450to1474.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1499 : (P1.ModelAt.overhead M).toNat ≤ 1499
  · exact Scan1475to1499.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1524 : (P1.ModelAt.overhead M).toNat ≤ 1524
  · exact Scan1500to1524.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1549 : (P1.ModelAt.overhead M).toNat ≤ 1549
  · exact Scan1525to1549.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1574 : (P1.ModelAt.overhead M).toNat ≤ 1574
  · exact Scan1550to1574.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1599 : (P1.ModelAt.overhead M).toNat ≤ 1599
  · exact Scan1575to1599.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1624 : (P1.ModelAt.overhead M).toNat ≤ 1624
  · exact Scan1600to1624.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1649 : (P1.ModelAt.overhead M).toNat ≤ 1649
  · exact Scan1625to1649.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1674 : (P1.ModelAt.overhead M).toNat ≤ 1674
  · exact Scan1650to1674.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1699 : (P1.ModelAt.overhead M).toNat ≤ 1699
  · exact Scan1675to1699.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1724 : (P1.ModelAt.overhead M).toNat ≤ 1724
  · exact Scan1700to1724.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1749 : (P1.ModelAt.overhead M).toNat ≤ 1749
  · exact Scan1725to1749.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1774 : (P1.ModelAt.overhead M).toNat ≤ 1774
  · exact Scan1750to1774.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan1775to1799.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range1450
end Koala7054
