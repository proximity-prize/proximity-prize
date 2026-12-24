import ProximityPrize.SubmissionLower.SemiBand7063R347to347
import ProximityPrize.SubmissionLower.SemiBand7063R348to354
import ProximityPrize.SubmissionLower.SemiBand7063R355to361
import ProximityPrize.SubmissionLower.SemiBand7063R362to364
import ProximityPrize.SubmissionLower.SemiBand7063R365to367
import ProximityPrize.SubmissionLower.SemiBand7063R368to368
import ProximityPrize.SubmissionLower.SemiBand7063R369to371
import ProximityPrize.SubmissionLower.SemiBand7063R372to376
import ProximityPrize.SubmissionLower.SemiBand7063R377to381
import ProximityPrize.SubmissionLower.SemiBand7063R382to388
import ProximityPrize.SubmissionLower.SemiBand7063R389to395
import ProximityPrize.SubmissionLower.SemiBand7063R396to402

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala7054
open Columns.Range

theorem range7064_347 : Works 347 402 270444635826093711 := by
  constructor
  intro _ _ M g p jet hm
  obtain ⟨hlo,hhi,hbase,htop⟩ := hm
  by_cases h347 : (P1.ModelAt.overhead M).toNat ≤ 347
  · exact Scan347to347.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h354 : (P1.ModelAt.overhead M).toNat ≤ 354
  · exact Scan348to354.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h361 : (P1.ModelAt.overhead M).toNat ≤ 361
  · exact Scan355to361.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h364 : (P1.ModelAt.overhead M).toNat ≤ 364
  · exact Scan362to364.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h367 : (P1.ModelAt.overhead M).toNat ≤ 367
  · exact Scan365to367.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h368 : (P1.ModelAt.overhead M).toNat ≤ 368
  · exact Scan368to368.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h371 : (P1.ModelAt.overhead M).toNat ≤ 371
  · exact Scan369to371.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h376 : (P1.ModelAt.overhead M).toNat ≤ 376
  · exact Scan372to376.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h381 : (P1.ModelAt.overhead M).toNat ≤ 381
  · exact Scan377to381.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h388 : (P1.ModelAt.overhead M).toNat ≤ 388
  · exact Scan382to388.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  by_cases h395 : (P1.ModelAt.overhead M).toNat ≤ 395
  · exact Scan389to395.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩
  exact Scan396to402.cert.run p jet ⟨hlo,hhi,by omega,by omega⟩

#print axioms range7064_347
end Koala7054
