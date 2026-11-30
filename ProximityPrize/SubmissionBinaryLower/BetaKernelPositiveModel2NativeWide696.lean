import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2NativeBudget696
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Wide696
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 7200
set_option maxHeartbeats 4100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeWide95 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 95 := by
  rw [actual_packed]
  exact packedWide95 (nativeInput B hm) hm (pointB S kd) (nativeBudget95 B hm kd cap primitive)

theorem nativeWide98 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 98 := by
  rw [actual_packed]
  exact packedWide98 (nativeInput B hm) hm (pointB S kd) (nativeBudget98 B hm kd cap primitive)

theorem nativeWide121 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 121 := by
  rw [actual_packed]
  exact packedWide121 (nativeInput B hm) hm (pointB S kd) (by rfl) (nativeBudget121 B hm kd cap primitive)

theorem nativeWide122 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 122 := by
  rw [actual_packed]
  exact packedWide122 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget122 B hm kd cap primitive)

theorem nativeWide124 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 124 := by
  rw [actual_packed]
  exact packedWide124 (nativeInput B hm) hm (pointB S kd) (nativeBudget124 B hm kd cap primitive)

theorem nativeWide237 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 237 := by
  rw [actual_packed]
  exact packedWide237 (nativeInput B hm) hm (pointB S kd) (nativeBudget237 B hm kd cap primitive)

theorem nativeWide262 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 262 := by
  rw [actual_packed]
  exact packedWide262 (nativeInput B hm) hm (pointB S kd) (by rfl) (by rfl) (nativeBudget262 B hm kd cap primitive)

theorem nativeWide270 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 270 := by
  rw [actual_packed]
  exact packedWide270 (nativeInput B hm) hm (pointB S kd) (nativeBudget270 B hm kd cap primitive)

theorem nativeWide695 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 695 := by
  rw [actual_packed]
  exact packedWide695 (nativeInput B hm) hm (pointB S kd) (nativeBudget695 B hm kd cap primitive)

theorem nativeWide696 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) : positiveBeta2.Holds (actual B hm kd) 696 := by
  rw [actual_packed]
  exact packedWide696 (nativeInput B hm) hm (pointB S kd) (nativeBudget696 B hm kd cap primitive)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
