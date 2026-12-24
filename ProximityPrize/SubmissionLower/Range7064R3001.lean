import ProximityPrize.SubmissionLower.SemiBand7063R3001to3025
import ProximityPrize.SubmissionLower.SemiBand7063R3026to3050
import ProximityPrize.SubmissionLower.SemiBand7063R3051to3075
import ProximityPrize.SubmissionLower.SemiBand7063R3076to3100
import ProximityPrize.SubmissionLower.SemiBand7063R3101to3125
import ProximityPrize.SubmissionLower.SemiBand7063R3126to3150
import ProximityPrize.SubmissionLower.SemiBand7063R3151to3175
import ProximityPrize.SubmissionLower.SemiBand7063R3176to3200
import ProximityPrize.SubmissionLower.SemiBand7063R3201to3225
import ProximityPrize.SubmissionLower.SemiBand7063R3226to3250
import ProximityPrize.SubmissionLower.SemiBand7063R3251to3275
import ProximityPrize.SubmissionLower.SemiBand7063R3276to3300

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_3001 : Works 3001 3300 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h3025 : (P1.ModelAt.overhead M).toNat ≤ 3025
  · exact Scan3001to3025.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3050 : (P1.ModelAt.overhead M).toNat ≤ 3050
  · exact Scan3026to3050.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3075 : (P1.ModelAt.overhead M).toNat ≤ 3075
  · exact Scan3051to3075.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3100 : (P1.ModelAt.overhead M).toNat ≤ 3100
  · exact Scan3076to3100.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3125 : (P1.ModelAt.overhead M).toNat ≤ 3125
  · exact Scan3101to3125.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3150 : (P1.ModelAt.overhead M).toNat ≤ 3150
  · exact Scan3126to3150.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3175 : (P1.ModelAt.overhead M).toNat ≤ 3175
  · exact Scan3151to3175.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3200 : (P1.ModelAt.overhead M).toNat ≤ 3200
  · exact Scan3176to3200.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3225 : (P1.ModelAt.overhead M).toNat ≤ 3225
  · exact Scan3201to3225.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3250 : (P1.ModelAt.overhead M).toNat ≤ 3250
  · exact Scan3226to3250.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3275 : (P1.ModelAt.overhead M).toNat ≤ 3275
  · exact Scan3251to3275.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan3276to3300.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_3001
end Koala7054
