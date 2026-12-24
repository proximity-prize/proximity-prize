import ProximityPrize.SubmissionLower.Band7063R2150to2174
import ProximityPrize.SubmissionLower.Band7063R2175to2199
import ProximityPrize.SubmissionLower.Band7063R2200to2224
import ProximityPrize.SubmissionLower.Band7063R2225to2249
import ProximityPrize.SubmissionLower.Band7063R2250to2279
import ProximityPrize.SubmissionLower.Band7063R2280to2299
namespace Koala7054
open Columns.Range
theorem range2150 : Works 2150 2299 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h2174 : (P1.ModelAt.overhead M).toNat ≤ 2174
  · exact Scan2150to2174.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2199 : (P1.ModelAt.overhead M).toNat ≤ 2199
  · exact Scan2175to2199.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2224 : (P1.ModelAt.overhead M).toNat ≤ 2224
  · exact Scan2200to2224.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2249 : (P1.ModelAt.overhead M).toNat ≤ 2249
  · exact Scan2225to2249.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2279 : (P1.ModelAt.overhead M).toNat ≤ 2279
  · exact Scan2250to2279.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2280to2299.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range2150
end Koala7054
