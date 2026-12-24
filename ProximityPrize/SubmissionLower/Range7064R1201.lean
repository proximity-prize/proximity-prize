import ProximityPrize.SubmissionLower.SemiBand7063R1201to1225
import ProximityPrize.SubmissionLower.SemiBand7063R1226to1250
import ProximityPrize.SubmissionLower.SemiBand7063R1251to1275
import ProximityPrize.SubmissionLower.SemiBand7063R1276to1300
import ProximityPrize.SubmissionLower.SemiBand7063R1301to1325
import ProximityPrize.SubmissionLower.SemiBand7063R1326to1350
import ProximityPrize.SubmissionLower.SemiBand7063R1351to1375
import ProximityPrize.SubmissionLower.SemiBand7063R1376to1400
import ProximityPrize.SubmissionLower.SemiBand7063R1401to1425
import ProximityPrize.SubmissionLower.SemiBand7063R1426to1450
import ProximityPrize.SubmissionLower.SemiBand7063R1451to1475
import ProximityPrize.SubmissionLower.SemiBand7063R1476to1500

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_1201 : Works 1201 1500 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h1225 : (P1.ModelAt.overhead M).toNat ≤ 1225
  · exact Scan1201to1225.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1250 : (P1.ModelAt.overhead M).toNat ≤ 1250
  · exact Scan1226to1250.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1275 : (P1.ModelAt.overhead M).toNat ≤ 1275
  · exact Scan1251to1275.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1300 : (P1.ModelAt.overhead M).toNat ≤ 1300
  · exact Scan1276to1300.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1325 : (P1.ModelAt.overhead M).toNat ≤ 1325
  · exact Scan1301to1325.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1350 : (P1.ModelAt.overhead M).toNat ≤ 1350
  · exact Scan1326to1350.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1375 : (P1.ModelAt.overhead M).toNat ≤ 1375
  · exact Scan1351to1375.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1400 : (P1.ModelAt.overhead M).toNat ≤ 1400
  · exact Scan1376to1400.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1425 : (P1.ModelAt.overhead M).toNat ≤ 1425
  · exact Scan1401to1425.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1450 : (P1.ModelAt.overhead M).toNat ≤ 1450
  · exact Scan1426to1450.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h1475 : (P1.ModelAt.overhead M).toNat ≤ 1475
  · exact Scan1451to1475.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan1476to1500.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_1201
end Koala7054
