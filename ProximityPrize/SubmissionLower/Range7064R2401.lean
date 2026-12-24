import ProximityPrize.SubmissionLower.SemiBand7063R2401to2425
import ProximityPrize.SubmissionLower.SemiBand7063R2426to2450
import ProximityPrize.SubmissionLower.SemiBand7063R2451to2475
import ProximityPrize.SubmissionLower.SemiBand7063R2476to2500
import ProximityPrize.SubmissionLower.SemiBand7063R2501to2525
import ProximityPrize.SubmissionLower.SemiBand7063R2526to2550
import ProximityPrize.SubmissionLower.SemiBand7063R2551to2575
import ProximityPrize.SubmissionLower.SemiBand7063R2576to2600
import ProximityPrize.SubmissionLower.SemiBand7063R2601to2625
import ProximityPrize.SubmissionLower.SemiBand7063R2626to2650
import ProximityPrize.SubmissionLower.SemiBand7063R2651to2675
import ProximityPrize.SubmissionLower.SemiBand7063R2676to2700

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_2401 : Works 2401 2700 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h2425 : (P1.ModelAt.overhead M).toNat ≤ 2425
  · exact Scan2401to2425.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2450 : (P1.ModelAt.overhead M).toNat ≤ 2450
  · exact Scan2426to2450.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2475 : (P1.ModelAt.overhead M).toNat ≤ 2475
  · exact Scan2451to2475.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2500 : (P1.ModelAt.overhead M).toNat ≤ 2500
  · exact Scan2476to2500.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2525 : (P1.ModelAt.overhead M).toNat ≤ 2525
  · exact Scan2501to2525.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2550 : (P1.ModelAt.overhead M).toNat ≤ 2550
  · exact Scan2526to2550.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2575 : (P1.ModelAt.overhead M).toNat ≤ 2575
  · exact Scan2551to2575.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2600 : (P1.ModelAt.overhead M).toNat ≤ 2600
  · exact Scan2576to2600.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2625 : (P1.ModelAt.overhead M).toNat ≤ 2625
  · exact Scan2601to2625.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2650 : (P1.ModelAt.overhead M).toNat ≤ 2650
  · exact Scan2626to2650.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2675 : (P1.ModelAt.overhead M).toNat ≤ 2675
  · exact Scan2651to2675.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2676to2700.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_2401
end Koala7054
