import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1NativeBudget657
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Wide657
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 7200
set_option maxHeartbeats 4100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeWide107 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 107 := by
  rw [actual_packed]
  exact packedWide107 (nativeInput B hm) hm (pointB S kd) (nativeBudget107 B hm kd cap primitive)

theorem nativeWide108 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 108 := by
  rw [actual_packed]
  exact packedWide108 (nativeInput B hm) hm (pointB S kd) (nativeBudget108 B hm kd cap primitive)

theorem nativeWide119 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 119 := by
  rw [actual_packed]
  exact packedWide119 (nativeInput B hm) hm (pointB S kd) (by rfl) (nativeBudget119 B hm kd cap primitive)

theorem nativeWide120 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 120 := by
  rw [actual_packed]
  exact packedWide120 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget120 B hm kd cap primitive)

theorem nativeWide122 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 122 := by
  rw [actual_packed]
  exact packedWide122 (nativeInput B hm) hm (pointB S kd) (nativeBudget122 B hm kd cap primitive)

theorem nativeWide234 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 234 := by
  rw [actual_packed]
  exact packedWide234 (nativeInput B hm) hm (pointB S kd) (nativeBudget234 B hm kd cap primitive)

theorem nativeWide259 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 259 := by
  rw [actual_packed]
  exact packedWide259 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget259 B hm kd cap primitive)

theorem nativeWide262 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 262 := by
  rw [actual_packed]
  exact packedWide262 (nativeInput B hm) hm (pointB S kd) (nativeBudget262 B hm kd cap primitive)

theorem nativeWide656 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 656 := by
  rw [actual_packed]
  exact packedWide656 (nativeInput B hm) hm (pointB S kd) (nativeBudget656 B hm kd cap primitive)

theorem nativeWide657 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta1.Holds (actual B hm kd) 657 := by
  rw [actual_packed]
  exact packedWide657 (nativeInput B hm) hm (pointB S kd) (nativeBudget657 B hm kd cap primitive)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
