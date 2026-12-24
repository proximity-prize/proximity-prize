import ProximityPrize.SubmissionLower.SemiBand7063R1167to1179
import ProximityPrize.SubmissionLower.SemiBand7063R1180to1189
import ProximityPrize.SubmissionLower.SemiBand7063R1190to1200

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_1167 : Works 1167 1200 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1179 : (P1.ModelAt.overhead M).toNat ≤ 1179
  · exact Scan1167to1179.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1189 : (P1.ModelAt.overhead M).toNat ≤ 1189
  · exact Scan1180to1189.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan1190to1200.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_1167
end Koala7054
