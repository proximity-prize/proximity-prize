import ProximityPrize.SubmissionLower.SemiBand7063R915to940
import ProximityPrize.SubmissionLower.SemiBand7063R941to966
import ProximityPrize.SubmissionLower.SemiBand7063R967to992
import ProximityPrize.SubmissionLower.SemiBand7063R993to1018
import ProximityPrize.SubmissionLower.SemiBand7063R1019to1044
import ProximityPrize.SubmissionLower.SemiBand7063R1045to1070
import ProximityPrize.SubmissionLower.SemiBand7063R1071to1096
import ProximityPrize.SubmissionLower.SemiBand7063R1097to1122
import ProximityPrize.SubmissionLower.SemiBand7063R1123to1148
import ProximityPrize.SubmissionLower.SemiBand7063R1149to1154
import ProximityPrize.SubmissionLower.SemiBand7063R1155to1160
import ProximityPrize.SubmissionLower.SemiBand7063R1161to1166

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_915 : Works 915 1166 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h940 : (P1.ModelAt.overhead M).toNat ≤ 940
  · exact Scan915to940.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h966 : (P1.ModelAt.overhead M).toNat ≤ 966
  · exact Scan941to966.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h992 : (P1.ModelAt.overhead M).toNat ≤ 992
  · exact Scan967to992.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1018 : (P1.ModelAt.overhead M).toNat ≤ 1018
  · exact Scan993to1018.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1044 : (P1.ModelAt.overhead M).toNat ≤ 1044
  · exact Scan1019to1044.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1070 : (P1.ModelAt.overhead M).toNat ≤ 1070
  · exact Scan1045to1070.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1096 : (P1.ModelAt.overhead M).toNat ≤ 1096
  · exact Scan1071to1096.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1122 : (P1.ModelAt.overhead M).toNat ≤ 1122
  · exact Scan1097to1122.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1148 : (P1.ModelAt.overhead M).toNat ≤ 1148
  · exact Scan1123to1148.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1154 : (P1.ModelAt.overhead M).toNat ≤ 1154
  · exact Scan1149to1154.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1160 : (P1.ModelAt.overhead M).toNat ≤ 1160
  · exact Scan1155to1160.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan1161to1166.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_915
end Koala7054
