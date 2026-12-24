import ProximityPrize.SubmissionLower.SemiBand7063R1501to1525
import ProximityPrize.SubmissionLower.SemiBand7063R1526to1550
import ProximityPrize.SubmissionLower.SemiBand7063R1551to1575
import ProximityPrize.SubmissionLower.SemiBand7063R1576to1600
import ProximityPrize.SubmissionLower.SemiBand7063R1601to1625
import ProximityPrize.SubmissionLower.SemiBand7063R1626to1650
import ProximityPrize.SubmissionLower.SemiBand7063R1651to1675
import ProximityPrize.SubmissionLower.SemiBand7063R1676to1700
import ProximityPrize.SubmissionLower.SemiBand7063R1701to1725
import ProximityPrize.SubmissionLower.SemiBand7063R1726to1750
import ProximityPrize.SubmissionLower.SemiBand7063R1751to1775
import ProximityPrize.SubmissionLower.SemiBand7063R1776to1800

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_1501 : Works 1501 1800 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1525 : (P1.ModelAt.overhead M).toNat ≤ 1525
  · exact Scan1501to1525.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1550 : (P1.ModelAt.overhead M).toNat ≤ 1550
  · exact Scan1526to1550.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1575 : (P1.ModelAt.overhead M).toNat ≤ 1575
  · exact Scan1551to1575.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1600 : (P1.ModelAt.overhead M).toNat ≤ 1600
  · exact Scan1576to1600.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1625 : (P1.ModelAt.overhead M).toNat ≤ 1625
  · exact Scan1601to1625.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1650 : (P1.ModelAt.overhead M).toNat ≤ 1650
  · exact Scan1626to1650.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1675 : (P1.ModelAt.overhead M).toNat ≤ 1675
  · exact Scan1651to1675.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1700 : (P1.ModelAt.overhead M).toNat ≤ 1700
  · exact Scan1676to1700.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1725 : (P1.ModelAt.overhead M).toNat ≤ 1725
  · exact Scan1701to1725.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1750 : (P1.ModelAt.overhead M).toNat ≤ 1750
  · exact Scan1726to1750.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1775 : (P1.ModelAt.overhead M).toNat ≤ 1775
  · exact Scan1751to1775.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan1776to1800.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_1501
end Koala7054
