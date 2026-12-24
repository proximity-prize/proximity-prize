import ProximityPrize.SubmissionLower.SemiBand7063R1801to1825
import ProximityPrize.SubmissionLower.SemiBand7063R1826to1850
import ProximityPrize.SubmissionLower.SemiBand7063R1851to1875
import ProximityPrize.SubmissionLower.SemiBand7063R1876to1900
import ProximityPrize.SubmissionLower.SemiBand7063R1901to1925
import ProximityPrize.SubmissionLower.SemiBand7063R1926to1950
import ProximityPrize.SubmissionLower.SemiBand7063R1951to1975
import ProximityPrize.SubmissionLower.SemiBand7063R1976to2000
import ProximityPrize.SubmissionLower.SemiBand7063R2001to2025
import ProximityPrize.SubmissionLower.SemiBand7063R2026to2050
import ProximityPrize.SubmissionLower.SemiBand7063R2051to2075
import ProximityPrize.SubmissionLower.SemiBand7063R2076to2100

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_1801 : Works 1801 2100 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1825 : (P1.ModelAt.overhead M).toNat ≤ 1825
  · exact Scan1801to1825.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1850 : (P1.ModelAt.overhead M).toNat ≤ 1850
  · exact Scan1826to1850.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1875 : (P1.ModelAt.overhead M).toNat ≤ 1875
  · exact Scan1851to1875.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1900 : (P1.ModelAt.overhead M).toNat ≤ 1900
  · exact Scan1876to1900.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1925 : (P1.ModelAt.overhead M).toNat ≤ 1925
  · exact Scan1901to1925.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1950 : (P1.ModelAt.overhead M).toNat ≤ 1950
  · exact Scan1926to1950.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1975 : (P1.ModelAt.overhead M).toNat ≤ 1975
  · exact Scan1951to1975.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2000 : (P1.ModelAt.overhead M).toNat ≤ 2000
  · exact Scan1976to2000.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2025 : (P1.ModelAt.overhead M).toNat ≤ 2025
  · exact Scan2001to2025.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2050 : (P1.ModelAt.overhead M).toNat ≤ 2050
  · exact Scan2026to2050.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2075 : (P1.ModelAt.overhead M).toNat ≤ 2075
  · exact Scan2051to2075.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2076to2100.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_1801
end Koala7054
