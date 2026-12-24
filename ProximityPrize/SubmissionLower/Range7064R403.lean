import ProximityPrize.SubmissionLower.SemiBand7063R403to409
import ProximityPrize.SubmissionLower.SemiBand7063R410to416
import ProximityPrize.SubmissionLower.SemiBand7063R417to423
import ProximityPrize.SubmissionLower.SemiBand7063R424to424

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_403 : Works 403 424 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h409 : (P1.ModelAt.overhead M).toNat ≤ 409
  · exact Scan403to409.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h416 : (P1.ModelAt.overhead M).toNat ≤ 416
  · exact Scan410to416.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h423 : (P1.ModelAt.overhead M).toNat ≤ 423
  · exact Scan417to423.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan424to424.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_403
end Koala7054
