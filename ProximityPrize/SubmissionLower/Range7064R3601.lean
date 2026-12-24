import ProximityPrize.SubmissionLower.SemiBand7063R3601to3625
import ProximityPrize.SubmissionLower.SemiBand7063R3626to3650
import ProximityPrize.SubmissionLower.SemiBand7063R3651to3675
import ProximityPrize.SubmissionLower.SemiBand7063R3676to3684
import ProximityPrize.SubmissionLower.SemiBand7063R3685to3699
import ProximityPrize.SubmissionLower.SemiBand7063R3700to3719

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_3601 : Works 3601 3719 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h3625 : (P1.ModelAt.overhead M).toNat ≤ 3625
  · exact Scan3601to3625.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3650 : (P1.ModelAt.overhead M).toNat ≤ 3650
  · exact Scan3626to3650.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3675 : (P1.ModelAt.overhead M).toNat ≤ 3675
  · exact Scan3651to3675.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3684 : (P1.ModelAt.overhead M).toNat ≤ 3684
  · exact Scan3676to3684.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h3699 : (P1.ModelAt.overhead M).toNat ≤ 3699
  · exact Scan3685to3699.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan3700to3719.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_3601
end Koala7054
