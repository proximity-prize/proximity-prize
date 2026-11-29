import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3WideDefinitions
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveHighCount
set_option Elab.async false

-- merged module BetaKernelPositiveModel3NativeBudget223
section Merged_BetaKernelPositiveModel3NativeBudget223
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

theorem nativeBudget120 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; (packedOriginalCost P 2:ℚ)≤P.scalar 852 := by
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

theorem nativeBudget121 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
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

theorem nativeBudget123 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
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

theorem nativeBudget223 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; ((packedExteriorFold P (fun _ => 16) ⟨0,1,0,0,0⟩+packedOriginalFold P (fun _ => 16) ⟨0,1,0,0,0⟩ : ℤ):ℚ)=262144+P.scalar 4 := by
  dsimp only
  have orderEq : B.level.modeledOrder=16 := B.order_eq.trans (by rw [hm]; decide +kernel)
  rw [packedExteriorFold_eq,packedOriginalFold_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates,AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul]
  have h := congrArg (fun a : ℤ => (a:ℚ)) B.tau_fold_exact
  rw [orderEq] at h
  push_cast at h ⊢
  have d : (data.d.natDegree:ℚ)=262144+data.e.natDegree := by exact_mod_cast data.degree_d
  linarith only [h,d]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3NativeBudget223

-- merged module BetaKernelPositiveModel3NativeBudget761
section Merged_BetaKernelPositiveModel3NativeBudget761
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

theorem nativeBudget249 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; P.scalar 2=((packedExteriorFold P (LevelOneRootColumn.leading) ⟨0,0,1,0,0⟩+packedOriginalFold P (LevelOneRootColumn.leading) ⟨0,0,1,0,0⟩ : ℤ):ℚ)+packedPoleLeading P+P.scalar 9 := by
  dsimp only
  rw [packedExteriorFold_eq,packedOriginalFold_eq,packedPoleLeading_eq]
  simp only [nativeInput,nativeScalar,J0Ledger.scalarCoordinates,AggregateWeights.measure,zero_mul,one_mul,mul_one,zero_add,add_zero,neg_mul,PositiveLedger.foldedLeadingResidual]
  push_cast
  ring

theorem nativeBudget257 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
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

theorem nativeBudget760 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; P.scalar 861+((packedExteriorFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩+packedOriginalFold P (fun c => PositiveLedger.evenOrder c.leading) ⟨-1,0,1,0,0⟩ : ℤ):ℚ)+packedPoleEven P≤P.scalar 2 := by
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

theorem nativeBudget761 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (kd : KerD45KData S) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let P := nativeInput B hm; P.scalar 853≤P.scalar 8+(packedEligibleHigh P:ℚ) := by
  dsimp only
  simp only [packedEligibleHigh,nativeInput,nativeScalar,J0Ledger.scalarCoordinates]
  have h := (Int.cast_le (R:=ℚ)).2 (B.eligible_high_budget cap primitive)
  unfold PositiveLedger.eligibleBoundedColumns PositiveLedger.highAggregateCount at h
  push_cast at h ⊢
  linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3NativeBudget761
