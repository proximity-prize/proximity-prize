import ProximityPrize.SubmissionLower.SemiBand7063R2101to2125
import ProximityPrize.SubmissionLower.SemiBand7063R2126to2150
import ProximityPrize.SubmissionLower.SemiBand7063R2151to2175
import ProximityPrize.SubmissionLower.SemiBand7063R2176to2200
import ProximityPrize.SubmissionLower.SemiBand7063R2201to2225
import ProximityPrize.SubmissionLower.SemiBand7063R2226to2250
import ProximityPrize.SubmissionLower.SemiBand7063R2251to2275
import ProximityPrize.SubmissionLower.SemiBand7063R2276to2300
import ProximityPrize.SubmissionLower.SemiBand7063R2301to2325
import ProximityPrize.SubmissionLower.SemiBand7063R2326to2350
import ProximityPrize.SubmissionLower.SemiBand7063R2351to2375
import ProximityPrize.SubmissionLower.SemiBand7063R2376to2400

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_2101 : Works 2101 2400 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h2125 : (P1.ModelAt.overhead M).toNat ≤ 2125
  · exact Scan2101to2125.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2150 : (P1.ModelAt.overhead M).toNat ≤ 2150
  · exact Scan2126to2150.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2175 : (P1.ModelAt.overhead M).toNat ≤ 2175
  · exact Scan2151to2175.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2200 : (P1.ModelAt.overhead M).toNat ≤ 2200
  · exact Scan2176to2200.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2225 : (P1.ModelAt.overhead M).toNat ≤ 2225
  · exact Scan2201to2225.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2250 : (P1.ModelAt.overhead M).toNat ≤ 2250
  · exact Scan2226to2250.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2275 : (P1.ModelAt.overhead M).toNat ≤ 2275
  · exact Scan2251to2275.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2300 : (P1.ModelAt.overhead M).toNat ≤ 2300
  · exact Scan2276to2300.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2325 : (P1.ModelAt.overhead M).toNat ≤ 2325
  · exact Scan2301to2325.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2350 : (P1.ModelAt.overhead M).toNat ≤ 2350
  · exact Scan2326to2350.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h2375 : (P1.ModelAt.overhead M).toNat ≤ 2375
  · exact Scan2351to2375.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan2376to2400.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_2101
end Koala7054
