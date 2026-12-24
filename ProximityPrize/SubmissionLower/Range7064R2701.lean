import ProximityPrize.SubmissionLower.SemiBand7063R2701to2725
import ProximityPrize.SubmissionLower.SemiBand7063R2726to2750
import ProximityPrize.SubmissionLower.SemiBand7063R2751to2775
import ProximityPrize.SubmissionLower.SemiBand7063R2776to2800
import ProximityPrize.SubmissionLower.SemiBand7063R2801to2825
import ProximityPrize.SubmissionLower.SemiBand7063R2826to2850
import ProximityPrize.SubmissionLower.SemiBand7063R2851to2875
import ProximityPrize.SubmissionLower.SemiBand7063R2876to2900
import ProximityPrize.SubmissionLower.SemiBand7063R2901to2925
import ProximityPrize.SubmissionLower.SemiBand7063R2926to2950
import ProximityPrize.SubmissionLower.SemiBand7063R2951to2975
import ProximityPrize.SubmissionLower.SemiBand7063R2976to3000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_2701 : Works 2701 3000 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h2725 : (P1.ModelAt.overhead M).toNat ≤ 2725
  · exact Scan2701to2725.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2750 : (P1.ModelAt.overhead M).toNat ≤ 2750
  · exact Scan2726to2750.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2775 : (P1.ModelAt.overhead M).toNat ≤ 2775
  · exact Scan2751to2775.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2800 : (P1.ModelAt.overhead M).toNat ≤ 2800
  · exact Scan2776to2800.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2825 : (P1.ModelAt.overhead M).toNat ≤ 2825
  · exact Scan2801to2825.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2850 : (P1.ModelAt.overhead M).toNat ≤ 2850
  · exact Scan2826to2850.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2875 : (P1.ModelAt.overhead M).toNat ≤ 2875
  · exact Scan2851to2875.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2900 : (P1.ModelAt.overhead M).toNat ≤ 2900
  · exact Scan2876to2900.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2925 : (P1.ModelAt.overhead M).toNat ≤ 2925
  · exact Scan2901to2925.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2950 : (P1.ModelAt.overhead M).toNat ≤ 2950
  · exact Scan2926to2950.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2975 : (P1.ModelAt.overhead M).toNat ≤ 2975
  · exact Scan2951to2975.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2976to3000.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_2701
end Koala7054
