import ProximityPrize.SubmissionLower.Band7063R1800to1824
import ProximityPrize.SubmissionLower.Band7063R1825to1849
import ProximityPrize.SubmissionLower.Band7063R1850to1874
import ProximityPrize.SubmissionLower.Band7063R1875to1899
import ProximityPrize.SubmissionLower.Band7063R1900to1924
import ProximityPrize.SubmissionLower.Band7063R1925to1949
import ProximityPrize.SubmissionLower.Band7063R1950to1974
import ProximityPrize.SubmissionLower.Band7063R1975to1999
import ProximityPrize.SubmissionLower.Band7063R2000to2024
import ProximityPrize.SubmissionLower.Band7063R2025to2049
import ProximityPrize.SubmissionLower.Band7063R2050to2074
import ProximityPrize.SubmissionLower.Band7063R2075to2099
import ProximityPrize.SubmissionLower.Band7063R2100to2124
import ProximityPrize.SubmissionLower.Band7063R2125to2149
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range1800 : Works 1800 2149 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1824 : (P1.ModelAt.overhead M).toNat ≤ 1824
  · exact Scan1800to1824.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1849 : (P1.ModelAt.overhead M).toNat ≤ 1849
  · exact Scan1825to1849.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1874 : (P1.ModelAt.overhead M).toNat ≤ 1874
  · exact Scan1850to1874.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1899 : (P1.ModelAt.overhead M).toNat ≤ 1899
  · exact Scan1875to1899.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1924 : (P1.ModelAt.overhead M).toNat ≤ 1924
  · exact Scan1900to1924.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1949 : (P1.ModelAt.overhead M).toNat ≤ 1949
  · exact Scan1925to1949.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1974 : (P1.ModelAt.overhead M).toNat ≤ 1974
  · exact Scan1950to1974.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1999 : (P1.ModelAt.overhead M).toNat ≤ 1999
  · exact Scan1975to1999.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2024 : (P1.ModelAt.overhead M).toNat ≤ 2024
  · exact Scan2000to2024.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2049 : (P1.ModelAt.overhead M).toNat ≤ 2049
  · exact Scan2025to2049.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2074 : (P1.ModelAt.overhead M).toNat ≤ 2074
  · exact Scan2050to2074.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2099 : (P1.ModelAt.overhead M).toNat ≤ 2099
  · exact Scan2075to2099.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2124 : (P1.ModelAt.overhead M).toNat ≤ 2124
  · exact Scan2100to2124.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2125to2149.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range1800
end Koala7054
