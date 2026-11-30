import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0WideDefinitions
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveHighCount
set_option Elab.async false

-- merged module BetaKernelPositiveModel0NativeBudget108
section Merged_BetaKernelPositiveModel0NativeBudget108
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

theorem nativeBudget108 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; (packedExcess P 2:ℚ)/2≤P.scalar 13 := by
  dsimp only
  have orderEq : B.level.modeledOrder=2 := B.order_eq.trans (by rw [hm]; decide +kernel)
  have ext := exterior_bucket_linear B .largeOrder ⟨-2,1,0,0,0⟩
  have orig := original_bucket_linear B .largeOrder ⟨-2,1,0,0,0⟩
  have e : packedExcess (nativeInput B hm) 2=largeRootExcess B.level := by
    unfold packedExcess largeRootExcess
    simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates]
    rw [orderEq]
    apply congrArg₂ (· + ·)
    · simpa only [AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul,sub_eq_add_neg,add_comm,Nat.cast_ofNat] using ext
    · simpa only [AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul,sub_eq_add_neg,add_comm,Nat.cast_ofNat] using orig
  rw [e]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates,orderEq,Nat.cast_ofNat,le_refl]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget108

-- merged module BetaKernelPositiveModel0NativeBudget111
section Merged_BetaKernelPositiveModel0NativeBudget111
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

theorem nativeBudget111 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; ((packedExteriorFold P (fun c => c.leading+c.middle) ⟨0,0,1,1,0⟩+packedOriginalFold P (fun c => c.leading+c.middle-1) ⟨-1,0,1,1,0⟩:ℤ):ℚ)≤2*P.scalar 6 := by
  dsimp only
  rw [packedExteriorFold_eq,packedOriginalFold_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates,AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul]
  have eq : (fun i : I => -1+nodeLeading D i+nodeMiddle D i)=
      (fun i => nodeLeading D i+nodeMiddle D i-1) := by funext i; ring
  rw [eq]
  exact_mod_cast B.phi_fold_bound

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget111

-- merged module BetaKernelPositiveModel0NativeBudget125
section Merged_BetaKernelPositiveModel0NativeBudget125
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

theorem nativeBudget125 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; (packedOriginalCost P 2:ℚ)≤P.scalar 665 := by
  dsimp only
  have eq2 : ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=2).card=D.n0 := by
    unfold KerD45Data.n0
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold nodeKindIndex; split_ifs <;> first | decide | omega
  have bound2 := B.original_count_budget 2
  rw [eq2] at bound2
  unfold packedOriginalCost
  simp only [packedOriginalCount_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates]
  push_cast
  have h2 := (Int.cast_le (R:=ℚ)).2 bound2
  push_cast at h2
  linarith only [h2]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget125

-- merged module BetaKernelPositiveModel0NativeBudget126
section Merged_BetaKernelPositiveModel0NativeBudget126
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

theorem nativeBudget126 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; ((packedOriginalCost P 1+packedOriginalCost P 2:ℤ):ℚ)≤P.scalar 10 := by
  dsimp only
  have eq2 : ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=2).card=D.n0 := by
    unfold KerD45Data.n0
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold nodeKindIndex; split_ifs <;> first | decide | omega
  have bound2 := B.original_count_budget 2
  rw [eq2] at bound2
  have eq1 : ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=1).card=D.n1 := by
    unfold KerD45Data.n1
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold nodeKindIndex; split_ifs <;> first | decide | omega
  have bound1 := B.original_count_budget 1
  rw [eq1] at bound1
  unfold packedOriginalCost
  simp only [packedOriginalCount_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates]
  push_cast
  have h2 := (Int.cast_le (R:=ℚ)).2 bound2
  have h1 := (Int.cast_le (R:=ℚ)).2 bound1
  push_cast at h2 h1
  linarith only [h2,h1]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget126

-- merged module BetaKernelPositiveModel0NativeBudget128
section Merged_BetaKernelPositiveModel0NativeBudget128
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

theorem nativeBudget128 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; ((∑ i,(exteriorPalette i).sourceOrder*P.extPole i : ℤ):ℚ)+((∑ k,packedOriginalCount P k:ℤ):ℚ)≤8*P.scalar 4+P.scalar 5 := by
  dsimp only
  simp only [packedOriginalCount_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates]
  have h := (Int.cast_le (R:=ℚ)).2 B.source_count_budget
  push_cast at h ⊢
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget128

-- merged module BetaKernelPositiveModel0NativeBudget240
section Merged_BetaKernelPositiveModel0NativeBudget240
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

theorem nativeBudget240 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; ((packedExteriorFold P (fun _ => 2) ⟨0,1,0,0,0⟩+packedOriginalFold P (fun _ => 2) ⟨0,1,0,0,0⟩ : ℤ):ℚ)=262144+P.scalar 4 := by
  dsimp only
  have orderEq : B.level.modeledOrder=2 := B.order_eq.trans (by rw [hm]; decide +kernel)
  rw [packedExteriorFold_eq,packedOriginalFold_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates,AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul]
  have h := congrArg (fun a : ℤ => (a:ℚ)) B.tau_fold_exact
  rw [orderEq] at h
  push_cast at h ⊢
  have d : (data.d.natDegree:ℚ)=262144+data.e.natDegree := by exact_mod_cast data.degree_d
  linarith only [h,d]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget240

-- merged module BetaKernelPositiveModel0NativeBudget266
section Merged_BetaKernelPositiveModel0NativeBudget266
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

theorem nativeBudget266 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; P.scalar 2=((packedExteriorFold P (LevelOneRootColumn.leading) ⟨0,0,1,0,0⟩+packedOriginalFold P (LevelOneRootColumn.leading) ⟨0,0,1,0,0⟩ : ℤ):ℚ)+packedPoleLeading P+P.scalar 9 := by
  dsimp only
  rw [packedExteriorFold_eq,packedOriginalFold_eq,packedPoleLeading_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates,AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul,PositiveLedger.foldedLeadingResidual]
  push_cast
  ring

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget266

-- merged module BetaKernelPositiveModel0NativeBudget269
section Merged_BetaKernelPositiveModel0NativeBudget269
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

theorem nativeBudget269 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; P.scalar 11=((packedExteriorFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩+packedOriginalFold P (LevelOneRootColumn.order) ⟨0,0,0,0,1⟩ : ℤ):ℚ)+packedPoleR P+P.scalar 8 := by
  dsimp only
  rw [packedExteriorFold_eq,packedOriginalFold_eq]
  simp only [packedPoleR,nativeInput,nativeScalar,J0Ledger.scalarCoordinates,AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul]
  have h := congrArg (fun a : ℤ => (a:ℚ)) B.signed_R_fold
  push_cast at h ⊢
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget269

-- merged module BetaKernelPositiveModel0NativeBudget644
section Merged_BetaKernelPositiveModel0NativeBudget644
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

theorem nativeBudget644 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; P.scalar 674+((packedExteriorFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩+packedOriginalFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩ : ℤ):ℚ)+packedPoleEven P≤P.scalar 2 := by
  dsimp only
  rw [packedExteriorFold_eq,packedOriginalFold_eq,packedPoleEven_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates,AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul]
  have eqE : (fun x : AlgebraicClosure Fld => -1+leadingOrder D x)=
      (fun x => leadingOrder D x-1) := by funext x; ring
  have eqN : (fun i : I => -1+nodeLeading D i)=
      (fun i => nodeLeading D i-1) := by funext i; ring
  rw [eqE,eqN]
  have h := (Int.cast_le (R:=ℚ)).2 B.even_total_degree_budget
  push_cast at h ⊢
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget644

-- merged module BetaKernelPositiveModel0NativeBudget645
section Merged_BetaKernelPositiveModel0NativeBudget645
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

theorem nativeBudget645 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; P.scalar 666≤P.scalar 8+(packedEligibleHigh P:ℚ) := by
  dsimp only
  simp only [packedEligibleHigh,nativeInput,nativeScalar,J0Ledger.scalarCoordinates]
  have h := (Int.cast_le (R:=ℚ)).2 (B.eligible_high_budget cap primitive)
  unfold PositiveLedger.eligibleBoundedColumns PositiveLedger.highAggregateCount at h
  push_cast at h ⊢
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0

end Merged_BetaKernelPositiveModel0NativeBudget645
