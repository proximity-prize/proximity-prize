import ProximityPrize.SubmissionLower.SemiBand7063R3301to3325
import ProximityPrize.SubmissionLower.SemiBand7063R3326to3350
import ProximityPrize.SubmissionLower.SemiBand7063R3351to3375
import ProximityPrize.SubmissionLower.SemiBand7063R3376to3400
import ProximityPrize.SubmissionLower.SemiBand7063R3401to3425
import ProximityPrize.SubmissionLower.SemiBand7063R3426to3450
import ProximityPrize.SubmissionLower.SemiBand7063R3451to3475
import ProximityPrize.SubmissionLower.SemiBand7063R3476to3500
import ProximityPrize.SubmissionLower.SemiBand7063R3501to3525
import ProximityPrize.SubmissionLower.SemiBand7063R3526to3550
import ProximityPrize.SubmissionLower.SemiBand7063R3551to3575
import ProximityPrize.SubmissionLower.SemiBand7063R3576to3600

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_3301 : Works 3301 3600 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h3325 : (P1.ModelAt.overhead M).toNat ≤ 3325
  · exact Scan3301to3325.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3350 : (P1.ModelAt.overhead M).toNat ≤ 3350
  · exact Scan3326to3350.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3375 : (P1.ModelAt.overhead M).toNat ≤ 3375
  · exact Scan3351to3375.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3400 : (P1.ModelAt.overhead M).toNat ≤ 3400
  · exact Scan3376to3400.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3425 : (P1.ModelAt.overhead M).toNat ≤ 3425
  · exact Scan3401to3425.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3450 : (P1.ModelAt.overhead M).toNat ≤ 3450
  · exact Scan3426to3450.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3475 : (P1.ModelAt.overhead M).toNat ≤ 3475
  · exact Scan3451to3475.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3500 : (P1.ModelAt.overhead M).toNat ≤ 3500
  · exact Scan3476to3500.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3525 : (P1.ModelAt.overhead M).toNat ≤ 3525
  · exact Scan3501to3525.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3550 : (P1.ModelAt.overhead M).toNat ≤ 3550
  · exact Scan3526to3550.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3575 : (P1.ModelAt.overhead M).toNat ≤ 3575
  · exact Scan3551to3575.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan3576to3600.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_3301
end Koala7054
