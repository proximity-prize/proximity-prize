import ProximityPrize.SubmissionLower.Band7063R3125to3149
import ProximityPrize.SubmissionLower.Band7063R3150to3174
import ProximityPrize.SubmissionLower.Band7063R3175to3199
import ProximityPrize.SubmissionLower.Band7063R3200to3224
import ProximityPrize.SubmissionLower.Band7063R3225to3249
import ProximityPrize.SubmissionLower.Band7063R3250to3274
import ProximityPrize.SubmissionLower.Band7063R3275to3299
import ProximityPrize.SubmissionLower.Band7063R3300to3324
import ProximityPrize.SubmissionLower.Band7063R3325to3349
import ProximityPrize.SubmissionLower.Band7063R3350to3374
import ProximityPrize.SubmissionLower.Band7063R3375to3399
import ProximityPrize.SubmissionLower.Band7063R3400to3424
import ProximityPrize.SubmissionLower.Band7063R3425to3449
import ProximityPrize.SubmissionLower.Band7063R3450to3474
set_option maxHeartbeats 1700000
namespace Koala7054
open Columns.Range
theorem range3125 : Works 3125 3474 271049453323771183 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h3149 : (P1.ModelAt.overhead M).toNat ≤ 3149
  · exact Scan3125to3149.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3174 : (P1.ModelAt.overhead M).toNat ≤ 3174
  · exact Scan3150to3174.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3199 : (P1.ModelAt.overhead M).toNat ≤ 3199
  · exact Scan3175to3199.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3224 : (P1.ModelAt.overhead M).toNat ≤ 3224
  · exact Scan3200to3224.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3249 : (P1.ModelAt.overhead M).toNat ≤ 3249
  · exact Scan3225to3249.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3274 : (P1.ModelAt.overhead M).toNat ≤ 3274
  · exact Scan3250to3274.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3299 : (P1.ModelAt.overhead M).toNat ≤ 3299
  · exact Scan3275to3299.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3324 : (P1.ModelAt.overhead M).toNat ≤ 3324
  · exact Scan3300to3324.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3349 : (P1.ModelAt.overhead M).toNat ≤ 3349
  · exact Scan3325to3349.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3374 : (P1.ModelAt.overhead M).toNat ≤ 3374
  · exact Scan3350to3374.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3399 : (P1.ModelAt.overhead M).toNat ≤ 3399
  · exact Scan3375to3399.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3424 : (P1.ModelAt.overhead M).toNat ≤ 3424
  · exact Scan3400to3424.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3449 : (P1.ModelAt.overhead M).toNat ≤ 3449
  · exact Scan3425to3449.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan3450to3474.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
#print axioms range3125
end Koala7054
