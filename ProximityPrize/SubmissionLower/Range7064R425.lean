import ProximityPrize.SubmissionLower.SemiBand7063R425to431
import ProximityPrize.SubmissionLower.SemiBand7063R432to438
import ProximityPrize.SubmissionLower.SemiBand7063R439to445
import ProximityPrize.SubmissionLower.SemiBand7063R446to459
import ProximityPrize.SubmissionLower.SemiBand7063R460to473
import ProximityPrize.SubmissionLower.SemiBand7063R474to487
import ProximityPrize.SubmissionLower.SemiBand7063R488to501
import ProximityPrize.SubmissionLower.SemiBand7063R502to515
import ProximityPrize.SubmissionLower.SemiBand7063R516to524
import ProximityPrize.SubmissionLower.SemiBand7063R525to550
import ProximityPrize.SubmissionLower.SemiBand7063R551to576
import ProximityPrize.SubmissionLower.SemiBand7063R577to602

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_425 : Works 425 602 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h431 : (P1.ModelAt.overhead M).toNat ≤ 431
  · exact Scan425to431.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h438 : (P1.ModelAt.overhead M).toNat ≤ 438
  · exact Scan432to438.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h445 : (P1.ModelAt.overhead M).toNat ≤ 445
  · exact Scan439to445.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h459 : (P1.ModelAt.overhead M).toNat ≤ 459
  · exact Scan446to459.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h473 : (P1.ModelAt.overhead M).toNat ≤ 473
  · exact Scan460to473.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h487 : (P1.ModelAt.overhead M).toNat ≤ 487
  · exact Scan474to487.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h501 : (P1.ModelAt.overhead M).toNat ≤ 501
  · exact Scan488to501.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h515 : (P1.ModelAt.overhead M).toNat ≤ 515
  · exact Scan502to515.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h524 : (P1.ModelAt.overhead M).toNat ≤ 524
  · exact Scan516to524.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h550 : (P1.ModelAt.overhead M).toNat ≤ 550
  · exact Scan525to550.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h576 : (P1.ModelAt.overhead M).toNat ≤ 576
  · exact Scan551to576.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan577to602.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_425
end Koala7054
