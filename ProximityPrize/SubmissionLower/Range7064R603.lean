import ProximityPrize.SubmissionLower.SemiBand7063R603to628
import ProximityPrize.SubmissionLower.SemiBand7063R629to654
import ProximityPrize.SubmissionLower.SemiBand7063R655to680
import ProximityPrize.SubmissionLower.SemiBand7063R681to706
import ProximityPrize.SubmissionLower.SemiBand7063R707to732
import ProximityPrize.SubmissionLower.SemiBand7063R733to758
import ProximityPrize.SubmissionLower.SemiBand7063R759to784
import ProximityPrize.SubmissionLower.SemiBand7063R785to810
import ProximityPrize.SubmissionLower.SemiBand7063R811to836
import ProximityPrize.SubmissionLower.SemiBand7063R837to862
import ProximityPrize.SubmissionLower.SemiBand7063R863to888
import ProximityPrize.SubmissionLower.SemiBand7063R889to914

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_603 : Works 603 914 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h628 : (P1.ModelAt.overhead M).toNat ≤ 628
  · exact Scan603to628.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h654 : (P1.ModelAt.overhead M).toNat ≤ 654
  · exact Scan629to654.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h680 : (P1.ModelAt.overhead M).toNat ≤ 680
  · exact Scan655to680.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h706 : (P1.ModelAt.overhead M).toNat ≤ 706
  · exact Scan681to706.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h732 : (P1.ModelAt.overhead M).toNat ≤ 732
  · exact Scan707to732.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h758 : (P1.ModelAt.overhead M).toNat ≤ 758
  · exact Scan733to758.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h784 : (P1.ModelAt.overhead M).toNat ≤ 784
  · exact Scan759to784.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h810 : (P1.ModelAt.overhead M).toNat ≤ 810
  · exact Scan785to810.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h836 : (P1.ModelAt.overhead M).toNat ≤ 836
  · exact Scan811to836.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h862 : (P1.ModelAt.overhead M).toNat ≤ 862
  · exact Scan837to862.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h888 : (P1.ModelAt.overhead M).toNat ≤ 888
  · exact Scan863to888.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan889to914.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_603
end Koala7054
