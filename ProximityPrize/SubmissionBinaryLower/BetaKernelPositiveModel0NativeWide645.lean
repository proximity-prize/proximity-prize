import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0NativeBudget645
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0Wide645
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 7200
set_option maxHeartbeats 4100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeWide108 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 108 := by
  rw [actual_packed]
  exact packedWide108 (nativeInput B hm) hm (pointB S kd) (nativeBudget108 B hm kd cap primitive)

theorem nativeWide111 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 111 := by
  rw [actual_packed]
  exact packedWide111 (nativeInput B hm) hm (pointB S kd) (nativeBudget111 B hm kd cap primitive)

theorem nativeWide125 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 125 := by
  rw [actual_packed]
  exact packedWide125 (nativeInput B hm) hm (pointB S kd) (by rfl) (nativeBudget125 B hm kd cap primitive)

theorem nativeWide126 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 126 := by
  rw [actual_packed]
  exact packedWide126 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget126 B hm kd cap primitive)

theorem nativeWide128 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 128 := by
  rw [actual_packed]
  exact packedWide128 (nativeInput B hm) hm (pointB S kd) (nativeBudget128 B hm kd cap primitive)

theorem nativeWide240 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 240 := by
  rw [actual_packed]
  exact packedWide240 (nativeInput B hm) hm (pointB S kd) (nativeBudget240 B hm kd cap primitive)

theorem nativeWide266 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 266 := by
  rw [actual_packed]
  exact packedWide266 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget266 B hm kd cap primitive)

theorem nativeWide269 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 269 := by
  rw [actual_packed]
  exact packedWide269 (nativeInput B hm) hm (pointB S kd) (nativeBudget269 B hm kd cap primitive)

theorem nativeWide644 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 644 := by
  rw [actual_packed]
  exact packedWide644 (nativeInput B hm) hm (pointB S kd) (nativeBudget644 B hm kd cap primitive)

theorem nativeWide645 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta0.Holds (actual B hm kd) 645 := by
  rw [actual_packed]
  exact packedWide645 (nativeInput B hm) hm (pointB S kd) (nativeBudget645 B hm kd cap primitive)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
