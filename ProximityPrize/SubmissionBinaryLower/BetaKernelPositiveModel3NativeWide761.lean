import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3NativeBudget761
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3Wide761
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 7200
set_option maxHeartbeats 4100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeWide120 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 120 := by
  rw [actual_packed]
  exact packedWide120 (nativeInput B hm) hm (pointB S kd) (by rfl) (nativeBudget120 B hm kd cap primitive)

theorem nativeWide121 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 121 := by
  rw [actual_packed]
  exact packedWide121 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget121 B hm kd cap primitive)

theorem nativeWide123 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 123 := by
  rw [actual_packed]
  exact packedWide123 (nativeInput B hm) hm (pointB S kd) (nativeBudget123 B hm kd cap primitive)

theorem nativeWide223 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 223 := by
  rw [actual_packed]
  exact packedWide223 (nativeInput B hm) hm (pointB S kd) (nativeBudget223 B hm kd cap primitive)

theorem nativeWide249 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 249 := by
  rw [actual_packed]
  exact packedWide249 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget249 B hm kd cap primitive)

theorem nativeWide257 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 257 := by
  rw [actual_packed]
  exact packedWide257 (nativeInput B hm) hm (pointB S kd) (nativeBudget257 B hm kd cap primitive)

theorem nativeWide760 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 760 := by
  rw [actual_packed]
  exact packedWide760 (nativeInput B hm) hm (pointB S kd) (nativeBudget760 B hm kd cap primitive)

theorem nativeWide761 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta3.Holds (actual B hm kd) 761 := by
  rw [actual_packed]
  exact packedWide761 (nativeInput B hm) hm (pointB S kd) (nativeBudget761 B hm kd cap primitive)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
