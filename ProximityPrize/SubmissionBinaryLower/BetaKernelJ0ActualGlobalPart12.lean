import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Physical
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Sums
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Scalar
set_option Elab.async false

-- merged module BetaKernelJ0ActualGlobalPart0
section Merged_BetaKernelJ0ActualGlobalPart0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic4 (x : ℕ → ℚ) (one : x 0=1) (h : (((13 : ℚ) * (x 66)) ≤ (x 65))) :
    j0Physical.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow4 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 4 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic4 (B.assignment kd) (B.assignment_constant kd)
  have coord65 := B.assignment_scalar kd 65 (by decide)
  have coord66 := B.assignment_scalar kd 66 (by decide)
  simp only [coord65,coord66,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((exterior_big_budgets data B.inputs).2.2.2.2.1)
      push_cast at h
      linarith only [h]

end

private theorem semantic5 (x : ℕ → ℚ) (one : x 0=1) (h : (((2 : ℚ) * (x 487)) ≤ ((x 485) + (x 484)))) :
    j0Physical.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow5 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 5 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic5 (B.assignment kd) (B.assignment_constant kd)
  have coord484 := B.assignment_scalar kd 484 (by decide)
  have coord485 := B.assignment_scalar kd 485 (by decide)
  have coord487 := B.assignment_scalar kd 487 (by decide)
  simp only [coord484,coord485,coord487,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((node_big_budgets data B.inputs B.cap 2).2.2.2.2.2.2)
      try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at h
      norm_num [nodeDetAllowance,nodeBigAllowance] at h
      push_cast at h
      linarith only [h]

end

private theorem semantic6 (x : ℕ → ℚ) (one : x 0=1) (h : (((2 : ℚ) * (x 206)) ≤ (x 204))) :
    j0Physical.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow6 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 6 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic6 (B.assignment kd) (B.assignment_constant kd)
  have coord204 := B.assignment_scalar kd 204 (by decide)
  have coord206 := B.assignment_scalar kd 206 (by decide)
  simp only [coord204,coord206,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((node_big_budgets data B.inputs B.cap 0).2.2.2.2.2.2)
      try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at h
      norm_num [nodeDetAllowance,nodeBigAllowance] at h
      push_cast at h
      linarith only [h]

end

private theorem semantic7 (x : ℕ → ℚ) (one : x 0=1) (h : (((2 : ℚ) * (x 347)) ≤ (x 345))) :
    j0Physical.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow7 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 7 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic7 (B.assignment kd) (B.assignment_constant kd)
  have coord345 := B.assignment_scalar kd 345 (by decide)
  have coord347 := B.assignment_scalar kd 347 (by decide)
  simp only [coord345,coord347,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((node_big_budgets data B.inputs B.cap 1).2.2.2.2.2.2)
      try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at h
      norm_num [nodeDetAllowance,nodeBigAllowance] at h
      push_cast at h
      linarith only [h]

end

private theorem semantic27 (x : ℕ → ℚ) (one : x 0=1) (h : (((20 : ℚ) * (x 487)) ≤ (((7 : ℚ) * (x 485)) + ((13 : ℚ) * (x 484))))) :
    j0Physical.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow27 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 27 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic27 (B.assignment kd) (B.assignment_constant kd)
  have coord484 := B.assignment_scalar kd 484 (by decide)
  have coord485 := B.assignment_scalar kd 485 (by decide)
  have coord487 := B.assignment_scalar kd 487 (by decide)
  simp only [coord484,coord485,coord487,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((node_big_budgets data B.inputs B.cap 2).2.2.2.2.2.1)
      try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at h
      norm_num [nodeDetAllowance,nodeBigAllowance] at h
      push_cast at h
      linarith only [h]

end

private theorem semantic28 (x : ℕ → ℚ) (one : x 0=1) (h : (((20 : ℚ) * (x 206)) ≤ ((7 : ℚ) * (x 204)))) :
    j0Physical.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow28 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 28 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic28 (B.assignment kd) (B.assignment_constant kd)
  have coord204 := B.assignment_scalar kd 204 (by decide)
  have coord206 := B.assignment_scalar kd 206 (by decide)
  simp only [coord204,coord206,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((node_big_budgets data B.inputs B.cap 0).2.2.2.2.2.1)
      try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at h
      norm_num [nodeDetAllowance,nodeBigAllowance] at h
      push_cast at h
      linarith only [h]

end

private theorem semantic29 (x : ℕ → ℚ) (one : x 0=1) (h : (((20 : ℚ) * (x 347)) ≤ (((7 : ℚ) * (x 345)) + ((11 : ℚ) * (x 344))))) :
    j0Physical.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow29 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 29 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic29 (B.assignment kd) (B.assignment_constant kd)
  have coord344 := B.assignment_scalar kd 344 (by decide)
  have coord345 := B.assignment_scalar kd 345 (by decide)
  have coord347 := B.assignment_scalar kd 347 (by decide)
  simp only [coord344,coord345,coord347,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((node_big_budgets data B.inputs B.cap 1).2.2.2.2.2.1)
      try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at h
      norm_num [nodeDetAllowance,nodeBigAllowance] at h
      push_cast at h
      linarith only [h]

end

private theorem semantic30 (x : ℕ → ℚ) (one : x 0=1) (h : (((20 : ℚ) * (x 65)) ≤ (((7 : ℚ) * (x 63)) + ((3 : ℚ) * (x 66))))) :
    j0Physical.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow30 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 30 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic30 (B.assignment kd) (B.assignment_constant kd)
  have coord63 := B.assignment_scalar kd 63 (by decide)
  have coord65 := B.assignment_scalar kd 65 (by decide)
  have coord66 := B.assignment_scalar kd 66 (by decide)
  simp only [coord63,coord65,coord66,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 ((exterior_big_budgets data B.inputs).2.2.2.2.2)
      push_cast at h
      linarith only [h]

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart0

-- merged module BetaKernelJ0ActualGlobalPart1
section Merged_BetaKernelJ0ActualGlobalPart1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic87 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 3) + (2 : ℚ)) ≤ (x 1))) :
    j0Physical.Holds x 87 := by
  change r87.Holds x
  norm_num [r87,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow87 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 87 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic87 (B.assignment kd) (B.assignment_constant kd)
  have coord1 := B.assignment_scalar kd 1 (by decide)
  have coord3 := B.assignment_scalar kd 3 (by decide)
  simp only [coord1,coord3,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      exact j0_middle_slack d.D

end

private theorem semantic91 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 491) + ((2 : ℚ) * (x 492)) + ((6 : ℚ) * (x 490))) ≤ (59999 : ℚ))) :
    j0Physical.Holds x 91 := by
  change r91.Holds x
  norm_num [r91,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow91 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 91 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic91 (B.assignment kd) (B.assignment_constant kd)
  have coord490 := B.assignment_scalar kd 490 (by decide)
  have coord491 := B.assignment_scalar kd 491 (by decide)
  have coord492 := B.assignment_scalar kd 492 (by decide)
  simp only [coord490,coord491,coord492,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 (alphabet)
      push_cast at h
      linarith only [h]

end

private theorem semantic206 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 6)) + ((8 : ℚ) * (x 4)) + (x 5)) = ((x 2) + (x 3)))) :
    j0Physical.Holds x 206 := by
  change r206.Holds x
  norm_num [r206,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow206 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 206 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic206 (B.assignment kd) (B.assignment_constant kd)
  have coord2 := B.assignment_scalar kd 2 (by decide)
  have coord3 := B.assignment_scalar kd 3 (by decide)
  have coord4 := B.assignment_scalar kd 4 (by decide)
  have coord5 := B.assignment_scalar kd 5 (by decide)
  have coord6 := B.assignment_scalar kd 6 (by decide)
  simp only [coord2,coord3,coord4,coord5,coord6,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have hInt : ((d.D.gj 2).natDegree:ℤ)+(d.D.gj 1).natDegree-2097152=2*betaFirstDegree data+data.source.natDegree := data.degree_coefficient_source B.inputs.middle
      have h := congrArg (fun v : ℤ => (v:ℚ)) (hInt)
      push_cast at h
      linarith only [h]

end

private theorem semantic207 (x : ℕ → ℚ) (one : x 0=1) (h : (((1048576 : ℚ) + (x 6) + ((4 : ℚ) * (x 4))) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 509)) + ((-2 : ℚ) * (x 517)) + (x 510) + (x 516))))) :
    j0Physical.Holds x 207 := by
  change r207.Holds x
  norm_num [r207,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow207 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 207 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic207 (B.assignment kd) (B.assignment_constant kd)
  have coord4 := B.assignment_scalar kd 4 (by decide)
  have coord6 := B.assignment_scalar kd 6 (by decide)
  have coord509 : B.assignment kd 509 = pointB S kd 9 := B.assignment_table kd 9
  have coord510 : B.assignment kd 510 = pointB S kd 10 := B.assignment_table kd 10
  have coord516 : B.assignment kd 516 = pointB S kd 16 := B.assignment_table kd 16
  have coord517 : B.assignment kd 517 = pointB S kd 17 := B.assignment_table kd 17
  simp only [coord4,coord6,coord509,coord510,coord516,coord517,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c9,c10,c16,c17]
      simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
      have h := (j0_signed_degree_links data B.inputs p0 m21).1
      change _=_ at h
      linarith only [h]

end

private theorem semantic208 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 2) + ((2 : ℚ) * (x 11))) = (((2097152 : ℚ) * ((x 516) + (x 513) + ((x 509) / (2 : ℚ)))) - (2097152 : ℚ)))) :
    j0Physical.Holds x 208 := by
  change r208.Holds x
  norm_num [r208,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow208 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 208 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic208 (B.assignment kd) (B.assignment_constant kd)
  have coord2 := B.assignment_scalar kd 2 (by decide)
  have coord11 := B.assignment_scalar kd 11 (by decide)
  have coord509 : B.assignment kd 509 = pointB S kd 9 := B.assignment_table kd 9
  have coord513 : B.assignment kd 513 = pointB S kd 13 := B.assignment_table kd 13
  have coord516 : B.assignment kd 516 = pointB S kd 16 := B.assignment_table kd 16
  simp only [coord2,coord11,coord509,coord513,coord516,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c9,c13,c16]
      simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
      have h := (j0_signed_degree_links data B.inputs p0 m21).2
      change _=_ at h
      linarith only [h]

end

private theorem semantic231 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) = ((2097152 : ℚ) * (x 511)))) :
    j0Physical.Holds x 231 := by
  change r231.Holds x
  norm_num [r231,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow231 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 231 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic231 (B.assignment kd) (B.assignment_constant kd)
  have coord2 := B.assignment_scalar kd 2 (by decide)
  have coord511 : B.assignment kd 511 = pointB S kd 11 := B.assignment_table kd 11
  simp only [coord2,coord511,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c11]
      simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
      ring

end

private theorem semantic233 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 3) = ((2097152 : ℚ) * ((x 512) - (1 : ℚ))))) :
    j0Physical.Holds x 233 := by
  change r233.Holds x
  norm_num [r233,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow233 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 233 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic233 (B.assignment kd) (B.assignment_constant kd)
  have coord3 := B.assignment_scalar kd 3 (by decide)
  have coord512 : B.assignment kd 512 = pointB S kd 12 := B.assignment_table kd 12
  simp only [coord3,coord512,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c12]
      simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
      ring

end

private theorem semantic234 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 495) = ((x 10) - (x 489)))) :
    j0Physical.Holds x 234 := by
  change r234.Holds x
  norm_num [r234,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow234 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 234 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic234 (B.assignment kd) (B.assignment_constant kd)
  have coord10 := B.assignment_scalar kd 10 (by decide)
  have coord489 := B.assignment_scalar kd 489 (by decide)
  have coord495 := B.assignment_scalar kd 495 (by decide)
  simp only [coord10,coord489,coord495,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      ring

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart1

-- merged module BetaKernelJ0ActualGlobalPart2
section Merged_BetaKernelJ0ActualGlobalPart2
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic236 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 493) = ((1048575 : ℚ) * (x 548)))) :
    j0Physical.Holds x 236 := by
  change r236.Holds x
  norm_num [r236,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow236 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 236 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic236 (B.assignment kd) (B.assignment_constant kd)
  have coord493 := B.assignment_scalar kd 493 (by decide)
  have coord548 : B.assignment kd 548 = pointB S kd 48 := B.assignment_table kd 48
  simp only [coord493,coord548,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
      rw [c48]
      simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
      ring

end

private theorem semantic237 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 493) = ((x 1) + (5242874 : ℚ)))) :
    j0Physical.Holds x 237 := by
  change r237.Holds x
  norm_num [r237,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow237 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 237 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic237 (B.assignment kd) (B.assignment_constant kd)
  have coord1 := B.assignment_scalar kd 1 (by decide)
  have coord493 := B.assignment_scalar kd 493 (by decide)
  simp only [coord1,coord493,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      ring

end

private theorem semantic238 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 488) ≥ (0 : ℚ))) :
    j0Physical.Holds x 238 := by
  change r238.Holds x
  norm_num [r238,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow238 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 238 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic238 (B.assignment kd) (B.assignment_constant kd)
  have coord488 := B.assignment_scalar kd 488 (by decide)
  simp only [coord488,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      exact le_refl _

end

private theorem semantic239 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 348) ≥ (0 : ℚ))) :
    j0Physical.Holds x 239 := by
  change r239.Holds x
  norm_num [r239,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow239 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 239 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic239 (B.assignment kd) (B.assignment_constant kd)
  have coord348 := B.assignment_scalar kd 348 (by decide)
  simp only [coord348,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      exact le_refl _

end

private theorem semantic306 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 8) ≥ (0 : ℚ))) :
    j0Physical.Holds x 306 := by
  change r306.Holds x
  norm_num [r306,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow306 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 306 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic306 (B.assignment kd) (B.assignment_constant kd)
  have coord8 := B.assignment_scalar kd 8 (by decide)
  simp only [coord8,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      exact_mod_cast off_root_zeros_nonnegative data

end

private theorem semantic307 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 9) ≥ (0 : ℚ))) :
    j0Physical.Holds x 307 := by
  change r307.Holds x
  norm_num [r307,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow307 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 307 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic307 (B.assignment kd) (B.assignment_constant kd)
  have coord9 := B.assignment_scalar kd 9 (by decide)
  simp only [coord9,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 (B.leftoverLeading_nonnegative)
      push_cast at h
      linarith only [h]

end

private theorem semantic335 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 22) ≥ (0 : ℚ))) :
    j0Physical.Holds x 335 := by
  change r335.Holds x
  norm_num [r335,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow335 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 335 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic335 (B.assignment kd) (B.assignment_constant kd)
  have coord22 : B.assignment kd 22 = ((B.exterior.totals 1).middle:ℚ) := by
    exact B.assignment_exteriorRoot kd 22 (by decide)
  simp only [coord22,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have nonnegative : 0≤∑ x∈B.exterior.group 1,middleExteriorOrder d.D x := Finset.sum_nonneg (fun x hx => (B.exterior.shape x (Finset.mem_filter.mp hx).1).2.1)
      have hNative : 0≤(B.exterior.totals 1).middle := by
        simpa only [ExteriorRootAssignment.totals] using nonnegative
      exact_mod_cast hNative

end

private theorem semantic336 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 28) ≥ (0 : ℚ))) :
    j0Physical.Holds x 336 := by
  change r336.Holds x
  norm_num [r336,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow336 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 336 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic336 (B.assignment kd) (B.assignment_constant kd)
  have coord28 : B.assignment kd 28 = ((B.exterior.totals 2).middle:ℚ) := by
    exact B.assignment_exteriorRoot kd 28 (by decide)
  simp only [coord28,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have nonnegative : 0≤∑ x∈B.exterior.group 2,middleExteriorOrder d.D x := Finset.sum_nonneg (fun x hx => (B.exterior.shape x (Finset.mem_filter.mp hx).1).2.1)
      have hNative : 0≤(B.exterior.totals 2).middle := by
        simpa only [ExteriorRootAssignment.totals] using nonnegative
      exact_mod_cast hNative

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart2

-- merged module BetaKernelJ0ActualGlobalPart3
section Merged_BetaKernelJ0ActualGlobalPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic343 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 495) ≥ (0 : ℚ))) :
    j0Physical.Holds x 343 := by
  change r343.Holds x
  norm_num [r343,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow343 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 343 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic343 (B.assignment kd) (B.assignment_constant kd)
  have coord495 := B.assignment_scalar kd 495 (by decide)
  simp only [coord495,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      positivity

end

private theorem semantic344 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 484) ≥ (0 : ℚ))) :
    j0Physical.Holds x 344 := by
  change r344.Holds x
  norm_num [r344,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow344 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 344 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic344 (B.assignment kd) (B.assignment_constant kd)
  have coord484 := B.assignment_scalar kd 484 (by decide)
  simp only [coord484,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      exact_mod_cast (node_big_budgets data B.inputs B.cap 2).1

end

private theorem semantic396 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 492) ≥ (0 : ℚ))) :
    j0Physical.Holds x 396 := by
  change r396.Holds x
  norm_num [r396,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow396 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 396 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic396 (B.assignment kd) (B.assignment_constant kd)
  have coord492 := B.assignment_scalar kd 492 (by decide)
  simp only [coord492,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      positivity

end

private theorem semantic397 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 491) ≥ (0 : ℚ))) :
    j0Physical.Holds x 397 := by
  change r397.Holds x
  norm_num [r397,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow397 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 397 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic397 (B.assignment kd) (B.assignment_constant kd)
  have coord491 := B.assignment_scalar kd 491 (by decide)
  simp only [coord491,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      positivity

end

private theorem semantic398 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 489) ≥ (0 : ℚ))) :
    j0Physical.Holds x 398 := by
  change r398.Holds x
  norm_num [r398,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow398 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 398 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic398 (B.assignment kd) (B.assignment_constant kd)
  have coord489 := B.assignment_scalar kd 489 (by decide)
  simp only [coord489,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      positivity

end

private theorem semantic399 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 345) ≥ (0 : ℚ))) :
    j0Physical.Holds x 399 := by
  change r399.Holds x
  norm_num [r399,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow399 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 399 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic399 (B.assignment kd) (B.assignment_constant kd)
  have coord345 := B.assignment_scalar kd 345 (by decide)
  simp only [coord345,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      exact_mod_cast (node_big_budgets data B.inputs B.cap 1).2.1

end

private theorem semantic400 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 63) ≥ (0 : ℚ))) :
    j0Physical.Holds x 400 := by
  change r400.Holds x
  norm_num [r400,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow400 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 400 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic400 (B.assignment kd) (B.assignment_constant kd)
  have coord63 := B.assignment_scalar kd 63 (by decide)
  simp only [coord63,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      exact_mod_cast (exterior_big_budgets data B.inputs).2.1

end

private theorem semantic431 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 19) ≥ (0 : ℚ))) :
    j0Physical.Holds x 431 := by
  change r431.Holds x
  norm_num [r431,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow431 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 431 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic431 (B.assignment kd) (B.assignment_constant kd)
  have coord19 : B.assignment kd 19 = ((B.exterior.totals 1).tau:ℚ) := by
    exact B.assignment_exteriorRoot kd 19 (by decide)
  simp only [coord19,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have nonnegative : 0≤∑ x∈B.exterior.group 1,tauOrder data x := Finset.sum_nonneg (fun x hx => (B.exterior.positive x (Finset.mem_filter.mp hx).1).le)
      have hNative : 0≤(B.exterior.totals 1).tau := by
        simpa only [ExteriorRootAssignment.totals] using nonnegative
      exact_mod_cast hNative

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart3

-- merged module BetaKernelJ0ActualGlobalPart4
section Merged_BetaKernelJ0ActualGlobalPart4
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic432 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 25) ≥ (0 : ℚ))) :
    j0Physical.Holds x 432 := by
  change r432.Holds x
  norm_num [r432,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow432 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 432 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic432 (B.assignment kd) (B.assignment_constant kd)
  have coord25 : B.assignment kd 25 = ((B.exterior.totals 2).tau:ℚ) := by
    exact B.assignment_exteriorRoot kd 25 (by decide)
  simp only [coord25,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have nonnegative : 0≤∑ x∈B.exterior.group 2,tauOrder data x := Finset.sum_nonneg (fun x hx => (B.exterior.positive x (Finset.mem_filter.mp hx).1).le)
      have hNative : 0≤(B.exterior.totals 2).tau := by
        simpa only [ExteriorRootAssignment.totals] using nonnegative
      exact_mod_cast hNative

end

private theorem semantic433 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 5) ≥ (1 : ℚ))) :
    j0Physical.Holds x 433 := by
  change r433.Holds x
  norm_num [r433,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow433 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 433 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic433 (B.assignment kd) (B.assignment_constant kd)
  have coord5 := B.assignment_scalar kd 5 (by decide)
  simp only [coord5,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have v := data.degree_source
      have h : 8*(data.e.natDegree:ℚ)+1≤data.source.natDegree := by exact_mod_cast v
      linarith only [h]

end

private theorem semantic434 (x : ℕ → ℚ) (one : x 0=1) (h : (((27 : ℚ) * (x 498)) ≤ ((-(3984642 : ℚ)) + ((25 : ℚ) * (x 1)) + ((42 : ℚ) * (x 489)) + ((16 : ℚ) * (x 495)) + ((-(16 : ℚ)) * (x 490)) + ((16 : ℚ) * (x 492)) + ((16 : ℚ) * (x 491))))) :
    j0Physical.Holds x 434 := by
  change r434.Holds x
  norm_num [r434,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow434 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 434 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic434 (B.assignment kd) (B.assignment_constant kd)
  have coord1 := B.assignment_scalar kd 1 (by decide)
  have coord489 := B.assignment_scalar kd 489 (by decide)
  have coord490 := B.assignment_scalar kd 490 (by decide)
  have coord491 := B.assignment_scalar kd 491 (by decide)
  have coord492 := B.assignment_scalar kd 492 (by decide)
  have coord495 := B.assignment_scalar kd 495 (by decide)
  have coord498 := B.assignment_scalar kd 498 (by decide)
  simp only [coord1,coord489,coord490,coord491,coord492,coord495,coord498,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 (j0_native_tax d low geom S p0 B.inputs.middle)
      simp only [j0Weight] at h
      push_cast at h
      linarith only [h]

end

private theorem semantic435 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(343726864050 : ℚ)) + ((1363823 : ℚ) * (x 1)) + ((3062315 : ℚ) * (x 489)) + ((1531030 : ℚ) * (x 495)) + ((-(1548125 : ℚ)) * (x 490)) + ((19 : ℚ) * (x 492)) + ((1644 : ℚ) * (x 491)) + ((-(169801 : ℚ)) * (x 498))) ≤ (0 : ℚ))) :
    j0Physical.Holds x 435 := by
  change r435.Holds x
  norm_num [r435,Row.Holds,Form.eval,one]
  linarith only [h]

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow435 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤20999)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤59999)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) 435 := by
  let kd := mkKerD45KData S p0 m21
  apply semantic435 (B.assignment kd) (B.assignment_constant kd)
  have coord1 := B.assignment_scalar kd 1 (by decide)
  have coord489 := B.assignment_scalar kd 489 (by decide)
  have coord490 := B.assignment_scalar kd 490 (by decide)
  have coord491 := B.assignment_scalar kd 491 (by decide)
  have coord492 := B.assignment_scalar kd 492 (by decide)
  have coord495 := B.assignment_scalar kd 495 (by decide)
  have coord498 := B.assignment_scalar kd 498 (by decide)
  simp only [coord1,coord489,coord490,coord491,coord492,coord495,coord498,J0Ledger.scalarCoordinates]
  all_goals
    norm_num only [zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]
    all_goals
      have h := (Int.cast_le (R:=ℚ)).2 (actual_marked_margin_failure d low geom deriv S p0 B.inputs.middle tangent alphabet unpaid)
      simp only [j0Weight] at h
      push_cast at h
      linarith only [h]

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart4

-- merged module BetaKernelJ0ActualGlobalPart5
section Merged_BetaKernelJ0ActualGlobalPart5
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic50 (x : ℕ → ℚ) (one : x 0=1) (h : (((((1 : ℚ) / (2 : ℚ)) * (x 15)) + (((1 : ℚ) / (2 : ℚ)) * (x 16)) + (((1 : ℚ) / (2 : ℚ)) * (x 21)) + (((1 : ℚ) / (2 : ℚ)) * (x 22)) + (((1 : ℚ) / (2 : ℚ)) * (x 27)) + (((1 : ℚ) / (2 : ℚ)) * (x 28)) + (((1 : ℚ) / (2 : ℚ)) * (x 69)) + (((-1 : ℚ) / (2 : ℚ)) * (x 67)) + (((1 : ℚ) / (2 : ℚ)) * (x 70)) + (((1 : ℚ) / (2 : ℚ)) * (x 75)) + (((-1 : ℚ) / (2 : ℚ)) * (x 73)) + (((1 : ℚ) / (2 : ℚ)) * (x 76)) + (((1 : ℚ) / (2 : ℚ)) * (x 81)) + (((-1 : ℚ) / (2 : ℚ)) * (x 79)) + (((1 : ℚ) / (2 : ℚ)) * (x 82)) + (((1 : ℚ) / (2 : ℚ)) * (x 87)) + (((-1 : ℚ) / (2 : ℚ)) * (x 85)) + (((1 : ℚ) / (2 : ℚ)) * (x 88)) + (((1 : ℚ) / (2 : ℚ)) * (x 93)) + (((-1 : ℚ) / (2 : ℚ)) * (x 91)) + (((1 : ℚ) / (2 : ℚ)) * (x 94)) + (((1 : ℚ) / (2 : ℚ)) * (x 99)) + (((-1 : ℚ) / (2 : ℚ)) * (x 97)) + (((1 : ℚ) / (2 : ℚ)) * (x 100)) + (((1 : ℚ) / (2 : ℚ)) * (x 105)) + (((-1 : ℚ) / (2 : ℚ)) * (x 103)) + (((1 : ℚ) / (2 : ℚ)) * (x 106)) + (((1 : ℚ) / (2 : ℚ)) * (x 111)) + (((-1 : ℚ) / (2 : ℚ)) * (x 109)) + (((1 : ℚ) / (2 : ℚ)) * (x 112)) + (((1 : ℚ) / (2 : ℚ)) * (x 117)) + (((-1 : ℚ) / (2 : ℚ)) * (x 115)) + (((1 : ℚ) / (2 : ℚ)) * (x 118)) + (((1 : ℚ) / (2 : ℚ)) * (x 123)) + (((-1 : ℚ) / (2 : ℚ)) * (x 121)) + (((1 : ℚ) / (2 : ℚ)) * (x 124)) + (((1 : ℚ) / (2 : ℚ)) * (x 129)) + (((-1 : ℚ) / (2 : ℚ)) * (x 127)) + (((1 : ℚ) / (2 : ℚ)) * (x 130)) + (((1 : ℚ) / (2 : ℚ)) * (x 135)) + (((-1 : ℚ) / (2 : ℚ)) * (x 133)) + (((1 : ℚ) / (2 : ℚ)) * (x 136)) + (((1 : ℚ) / (2 : ℚ)) * (x 141)) + (((-1 : ℚ) / (2 : ℚ)) * (x 139)) + (((1 : ℚ) / (2 : ℚ)) * (x 142)) + (((1 : ℚ) / (2 : ℚ)) * (x 147)) + (((-1 : ℚ) / (2 : ℚ)) * (x 145)) + (((1 : ℚ) / (2 : ℚ)) * (x 148)) + (((1 : ℚ) / (2 : ℚ)) * (x 153)) + (((-1 : ℚ) / (2 : ℚ)) * (x 151)) + (((1 : ℚ) / (2 : ℚ)) * (x 154)) + (((1 : ℚ) / (2 : ℚ)) * (x 159)) + (((-1 : ℚ) / (2 : ℚ)) * (x 157)) + (((1 : ℚ) / (2 : ℚ)) * (x 160)) + (((1 : ℚ) / (2 : ℚ)) * (x 165)) + (((-1 : ℚ) / (2 : ℚ)) * (x 163)) + (((1 : ℚ) / (2 : ℚ)) * (x 166)) + (((1 : ℚ) / (2 : ℚ)) * (x 171)) + (((-1 : ℚ) / (2 : ℚ)) * (x 169)) + (((1 : ℚ) / (2 : ℚ)) * (x 172)) + (((1 : ℚ) / (2 : ℚ)) * (x 177)) + (((-1 : ℚ) / (2 : ℚ)) * (x 175)) + (((1 : ℚ) / (2 : ℚ)) * (x 178)) + (((1 : ℚ) / (2 : ℚ)) * (x 209)) + ((-1 : ℚ) * (x 207)) + (((1 : ℚ) / (2 : ℚ)) * (x 210)) + (((1 : ℚ) / (2 : ℚ)) * (x 215)) + ((-1 : ℚ) * (x 213)) + (((1 : ℚ) / (2 : ℚ)) * (x 216)) + (((1 : ℚ) / (2 : ℚ)) * (x 221)) + ((-1 : ℚ) * (x 219)) + (((1 : ℚ) / (2 : ℚ)) * (x 222)) + (((1 : ℚ) / (2 : ℚ)) * (x 227)) + ((-1 : ℚ) * (x 225)) + (((1 : ℚ) / (2 : ℚ)) * (x 228)) + (((1 : ℚ) / (2 : ℚ)) * (x 233)) + ((-1 : ℚ) * (x 231)) + (((1 : ℚ) / (2 : ℚ)) * (x 234)) + (((1 : ℚ) / (2 : ℚ)) * (x 239)) + ((-1 : ℚ) * (x 237)) + (((1 : ℚ) / (2 : ℚ)) * (x 240)) + (((1 : ℚ) / (2 : ℚ)) * (x 245)) + ((-1 : ℚ) * (x 243)) + (((1 : ℚ) / (2 : ℚ)) * (x 246)) + (((1 : ℚ) / (2 : ℚ)) * (x 251)) + ((-1 : ℚ) * (x 249)) + (((1 : ℚ) / (2 : ℚ)) * (x 252)) + (((1 : ℚ) / (2 : ℚ)) * (x 257)) + ((-1 : ℚ) * (x 255)) + (((1 : ℚ) / (2 : ℚ)) * (x 258)) + (((1 : ℚ) / (2 : ℚ)) * (x 263)) + ((-1 : ℚ) * (x 261)) + (((1 : ℚ) / (2 : ℚ)) * (x 264)) + (((1 : ℚ) / (2 : ℚ)) * (x 269)) + ((-1 : ℚ) * (x 267)) + (((1 : ℚ) / (2 : ℚ)) * (x 270)) + (((1 : ℚ) / (2 : ℚ)) * (x 275)) + ((-1 : ℚ) * (x 273)) + (((1 : ℚ) / (2 : ℚ)) * (x 276)) + (((1 : ℚ) / (2 : ℚ)) * (x 281)) + ((-1 : ℚ) * (x 279)) + (((1 : ℚ) / (2 : ℚ)) * (x 282)) + (((1 : ℚ) / (2 : ℚ)) * (x 287)) + ((-1 : ℚ) * (x 285)) + (((1 : ℚ) / (2 : ℚ)) * (x 288)) + (((1 : ℚ) / (2 : ℚ)) * (x 293)) + ((-1 : ℚ) * (x 291)) + (((1 : ℚ) / (2 : ℚ)) * (x 294)) + (((1 : ℚ) / (2 : ℚ)) * (x 299)) + ((-1 : ℚ) * (x 297)) + (((1 : ℚ) / (2 : ℚ)) * (x 300)) + (((1 : ℚ) / (2 : ℚ)) * (x 305)) + ((-1 : ℚ) * (x 303)) + (((1 : ℚ) / (2 : ℚ)) * (x 306)) + (((1 : ℚ) / (2 : ℚ)) * (x 311)) + ((-1 : ℚ) * (x 309)) + (((1 : ℚ) / (2 : ℚ)) * (x 312)) + (((1 : ℚ) / (2 : ℚ)) * (x 317)) + ((-1 : ℚ) * (x 315)) + (((1 : ℚ) / (2 : ℚ)) * (x 318)) + (((1 : ℚ) / (2 : ℚ)) * (x 351)) + ((-1 : ℚ) * (x 349)) + (((1 : ℚ) / (2 : ℚ)) * (x 352)) + (((1 : ℚ) / (2 : ℚ)) * (x 357)) + ((-1 : ℚ) * (x 355)) + (((1 : ℚ) / (2 : ℚ)) * (x 358)) + (((1 : ℚ) / (2 : ℚ)) * (x 363)) + ((-1 : ℚ) * (x 361)) + (((1 : ℚ) / (2 : ℚ)) * (x 364)) + (((1 : ℚ) / (2 : ℚ)) * (x 369)) + ((-1 : ℚ) * (x 367)) + (((1 : ℚ) / (2 : ℚ)) * (x 370)) + (((1 : ℚ) / (2 : ℚ)) * (x 375)) + ((-1 : ℚ) * (x 373)) + (((1 : ℚ) / (2 : ℚ)) * (x 376)) + (((1 : ℚ) / (2 : ℚ)) * (x 381)) + ((-1 : ℚ) * (x 379)) + (((1 : ℚ) / (2 : ℚ)) * (x 382)) + (((1 : ℚ) / (2 : ℚ)) * (x 387)) + ((-1 : ℚ) * (x 385)) + (((1 : ℚ) / (2 : ℚ)) * (x 388)) + (((1 : ℚ) / (2 : ℚ)) * (x 393)) + ((-1 : ℚ) * (x 391)) + (((1 : ℚ) / (2 : ℚ)) * (x 394)) + (((1 : ℚ) / (2 : ℚ)) * (x 399)) + ((-1 : ℚ) * (x 397)) + (((1 : ℚ) / (2 : ℚ)) * (x 400)) + (((1 : ℚ) / (2 : ℚ)) * (x 405)) + ((-1 : ℚ) * (x 403)) + (((1 : ℚ) / (2 : ℚ)) * (x 406)) + (((1 : ℚ) / (2 : ℚ)) * (x 411)) + ((-1 : ℚ) * (x 409)) + (((1 : ℚ) / (2 : ℚ)) * (x 412)) + (((1 : ℚ) / (2 : ℚ)) * (x 417)) + ((-1 : ℚ) * (x 415)) + (((1 : ℚ) / (2 : ℚ)) * (x 418)) + (((1 : ℚ) / (2 : ℚ)) * (x 423)) + ((-1 : ℚ) * (x 421)) + (((1 : ℚ) / (2 : ℚ)) * (x 424)) + (((1 : ℚ) / (2 : ℚ)) * (x 429)) + ((-1 : ℚ) * (x 427)) + (((1 : ℚ) / (2 : ℚ)) * (x 430)) + (((1 : ℚ) / (2 : ℚ)) * (x 435)) + ((-1 : ℚ) * (x 433)) + (((1 : ℚ) / (2 : ℚ)) * (x 436)) + (((1 : ℚ) / (2 : ℚ)) * (x 441)) + ((-1 : ℚ) * (x 439)) + (((1 : ℚ) / (2 : ℚ)) * (x 442)) + (((1 : ℚ) / (2 : ℚ)) * (x 447)) + ((-1 : ℚ) * (x 445)) + (((1 : ℚ) / (2 : ℚ)) * (x 448)) + (((1 : ℚ) / (2 : ℚ)) * (x 453)) + ((-1 : ℚ) * (x 451)) + (((1 : ℚ) / (2 : ℚ)) * (x 454)) + (((1 : ℚ) / (2 : ℚ)) * (x 459)) + ((-1 : ℚ) * (x 457)) + (((1 : ℚ) / (2 : ℚ)) * (x 460))) ≤ (x 6))) :
    j0Physical.Holds x 50 := by
  change r50.Holds x
  norm_num [r50,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates50Part0 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord6 : x 6 = (phi:ℚ)
  coord15 : x 15 = ((E 0).leading:ℚ)
  coord16 : x 16 = ((E 0).middle:ℚ)
  coord21 : x 21 = ((E 1).leading:ℚ)
  coord22 : x 22 = ((E 1).middle:ℚ)
  coord27 : x 27 = ((E 2).leading:ℚ)
  coord28 : x 28 = ((E 2).middle:ℚ)
  coord67 : x 67 = ((A 0 0).count:ℚ)

structure Coordinates50Part1 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord69 : x 69 = ((A 0 0).leading:ℚ)
  coord70 : x 70 = ((A 0 0).middle:ℚ)
  coord73 : x 73 = ((A 0 1).count:ℚ)
  coord75 : x 75 = ((A 0 1).leading:ℚ)
  coord76 : x 76 = ((A 0 1).middle:ℚ)
  coord79 : x 79 = (0:ℚ)
  coord81 : x 81 = (0:ℚ)
  coord82 : x 82 = (0:ℚ)

structure Coordinates50Part2 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord85 : x 85 = (0:ℚ)
  coord87 : x 87 = (0:ℚ)
  coord88 : x 88 = (0:ℚ)
  coord91 : x 91 = ((A 0 2).count:ℚ)
  coord93 : x 93 = ((A 0 2).leading:ℚ)
  coord94 : x 94 = ((A 0 2).middle:ℚ)
  coord97 : x 97 = (0:ℚ)
  coord99 : x 99 = (0:ℚ)

structure Coordinates50Part3 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord100 : x 100 = (0:ℚ)
  coord103 : x 103 = (0:ℚ)
  coord105 : x 105 = (0:ℚ)
  coord106 : x 106 = (0:ℚ)
  coord109 : x 109 = ((A 0 3).count:ℚ)
  coord111 : x 111 = ((A 0 3).leading:ℚ)
  coord112 : x 112 = ((A 0 3).middle:ℚ)
  coord115 : x 115 = (0:ℚ)

structure Coordinates50Part4 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord117 : x 117 = (0:ℚ)
  coord118 : x 118 = (0:ℚ)
  coord121 : x 121 = (0:ℚ)
  coord123 : x 123 = (0:ℚ)
  coord124 : x 124 = (0:ℚ)
  coord127 : x 127 = ((A 0 4).count:ℚ)
  coord129 : x 129 = ((A 0 4).leading:ℚ)
  coord130 : x 130 = ((A 0 4).middle:ℚ)

structure Coordinates50Part5 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord133 : x 133 = (0:ℚ)
  coord135 : x 135 = (0:ℚ)
  coord136 : x 136 = (0:ℚ)
  coord139 : x 139 = (0:ℚ)
  coord141 : x 141 = (0:ℚ)
  coord142 : x 142 = (0:ℚ)
  coord145 : x 145 = ((A 0 5).count:ℚ)
  coord147 : x 147 = ((A 0 5).leading:ℚ)

structure Coordinates50Part6 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord148 : x 148 = ((A 0 5).middle:ℚ)
  coord151 : x 151 = (0:ℚ)
  coord153 : x 153 = (0:ℚ)
  coord154 : x 154 = (0:ℚ)
  coord157 : x 157 = (0:ℚ)
  coord159 : x 159 = (0:ℚ)
  coord160 : x 160 = (0:ℚ)
  coord163 : x 163 = ((A 0 6).count:ℚ)

structure Coordinates50Part7 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord165 : x 165 = ((A 0 6).leading:ℚ)
  coord166 : x 166 = ((A 0 6).middle:ℚ)
  coord169 : x 169 = (0:ℚ)
  coord171 : x 171 = (0:ℚ)
  coord172 : x 172 = (0:ℚ)
  coord175 : x 175 = (0:ℚ)
  coord177 : x 177 = (0:ℚ)
  coord178 : x 178 = (0:ℚ)

structure Coordinates50Part8 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord207 : x 207 = ((A 1 0).count:ℚ)
  coord209 : x 209 = ((A 1 0).leading:ℚ)
  coord210 : x 210 = ((A 1 0).middle:ℚ)
  coord213 : x 213 = ((A 1 1).count:ℚ)
  coord215 : x 215 = ((A 1 1).leading:ℚ)
  coord216 : x 216 = ((A 1 1).middle:ℚ)
  coord219 : x 219 = (0:ℚ)
  coord221 : x 221 = (0:ℚ)

structure Coordinates50Part9 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord222 : x 222 = (0:ℚ)
  coord225 : x 225 = (0:ℚ)
  coord227 : x 227 = (0:ℚ)
  coord228 : x 228 = (0:ℚ)
  coord231 : x 231 = ((A 1 2).count:ℚ)
  coord233 : x 233 = ((A 1 2).leading:ℚ)
  coord234 : x 234 = ((A 1 2).middle:ℚ)
  coord237 : x 237 = (0:ℚ)

structure Coordinates50Part10 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord239 : x 239 = (0:ℚ)
  coord240 : x 240 = (0:ℚ)
  coord243 : x 243 = (0:ℚ)
  coord245 : x 245 = (0:ℚ)
  coord246 : x 246 = (0:ℚ)
  coord249 : x 249 = ((A 1 3).count:ℚ)
  coord251 : x 251 = ((A 1 3).leading:ℚ)
  coord252 : x 252 = ((A 1 3).middle:ℚ)

structure Coordinates50Part11 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord255 : x 255 = (0:ℚ)
  coord257 : x 257 = (0:ℚ)
  coord258 : x 258 = (0:ℚ)
  coord261 : x 261 = (0:ℚ)
  coord263 : x 263 = (0:ℚ)
  coord264 : x 264 = (0:ℚ)
  coord267 : x 267 = ((A 1 4).count:ℚ)
  coord269 : x 269 = ((A 1 4).leading:ℚ)

structure Coordinates50Part12 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord270 : x 270 = ((A 1 4).middle:ℚ)
  coord273 : x 273 = (0:ℚ)
  coord275 : x 275 = (0:ℚ)
  coord276 : x 276 = (0:ℚ)
  coord279 : x 279 = (0:ℚ)
  coord281 : x 281 = (0:ℚ)
  coord282 : x 282 = (0:ℚ)
  coord285 : x 285 = ((A 1 5).count:ℚ)

structure Coordinates50Part13 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord287 : x 287 = ((A 1 5).leading:ℚ)
  coord288 : x 288 = ((A 1 5).middle:ℚ)
  coord291 : x 291 = (0:ℚ)
  coord293 : x 293 = (0:ℚ)
  coord294 : x 294 = (0:ℚ)
  coord297 : x 297 = (0:ℚ)
  coord299 : x 299 = (0:ℚ)
  coord300 : x 300 = (0:ℚ)

structure Coordinates50Part14 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord303 : x 303 = ((A 1 6).count:ℚ)
  coord305 : x 305 = ((A 1 6).leading:ℚ)
  coord306 : x 306 = ((A 1 6).middle:ℚ)
  coord309 : x 309 = (0:ℚ)
  coord311 : x 311 = (0:ℚ)
  coord312 : x 312 = (0:ℚ)
  coord315 : x 315 = (0:ℚ)
  coord317 : x 317 = (0:ℚ)

structure Coordinates50Part15 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord318 : x 318 = (0:ℚ)
  coord349 : x 349 = ((A 2 0).count:ℚ)
  coord351 : x 351 = ((A 2 0).leading:ℚ)
  coord352 : x 352 = ((A 2 0).middle:ℚ)
  coord355 : x 355 = ((A 2 1).count:ℚ)
  coord357 : x 357 = ((A 2 1).leading:ℚ)
  coord358 : x 358 = ((A 2 1).middle:ℚ)
  coord361 : x 361 = (0:ℚ)

structure Coordinates50Part16 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord363 : x 363 = (0:ℚ)
  coord364 : x 364 = (0:ℚ)
  coord367 : x 367 = (0:ℚ)
  coord369 : x 369 = (0:ℚ)
  coord370 : x 370 = (0:ℚ)
  coord373 : x 373 = ((A 2 2).count:ℚ)
  coord375 : x 375 = ((A 2 2).leading:ℚ)
  coord376 : x 376 = ((A 2 2).middle:ℚ)

structure Coordinates50Part17 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord379 : x 379 = (0:ℚ)
  coord381 : x 381 = (0:ℚ)
  coord382 : x 382 = (0:ℚ)
  coord385 : x 385 = (0:ℚ)
  coord387 : x 387 = (0:ℚ)
  coord388 : x 388 = (0:ℚ)
  coord391 : x 391 = ((A 2 3).count:ℚ)
  coord393 : x 393 = ((A 2 3).leading:ℚ)

structure Coordinates50Part18 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord394 : x 394 = ((A 2 3).middle:ℚ)
  coord397 : x 397 = (0:ℚ)
  coord399 : x 399 = (0:ℚ)
  coord400 : x 400 = (0:ℚ)
  coord403 : x 403 = (0:ℚ)
  coord405 : x 405 = (0:ℚ)
  coord406 : x 406 = (0:ℚ)
  coord409 : x 409 = ((A 2 4).count:ℚ)

structure Coordinates50Part19 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord411 : x 411 = ((A 2 4).leading:ℚ)
  coord412 : x 412 = ((A 2 4).middle:ℚ)
  coord415 : x 415 = (0:ℚ)
  coord417 : x 417 = (0:ℚ)
  coord418 : x 418 = (0:ℚ)
  coord421 : x 421 = (0:ℚ)
  coord423 : x 423 = (0:ℚ)
  coord424 : x 424 = (0:ℚ)

structure Coordinates50Part20 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord427 : x 427 = ((A 2 5).count:ℚ)
  coord429 : x 429 = ((A 2 5).leading:ℚ)
  coord430 : x 430 = ((A 2 5).middle:ℚ)
  coord433 : x 433 = (0:ℚ)
  coord435 : x 435 = (0:ℚ)
  coord436 : x 436 = (0:ℚ)
  coord439 : x 439 = (0:ℚ)
  coord441 : x 441 = (0:ℚ)

structure Coordinates50Part21 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord442 : x 442 = (0:ℚ)
  coord445 : x 445 = ((A 2 6).count:ℚ)
  coord447 : x 447 = ((A 2 6).leading:ℚ)
  coord448 : x 448 = ((A 2 6).middle:ℚ)
  coord451 : x 451 = (0:ℚ)
  coord453 : x 453 = (0:ℚ)
  coord454 : x 454 = (0:ℚ)
  coord457 : x 457 = (0:ℚ)

structure Coordinates50Part22 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  coord459 : x 459 = (0:ℚ)
  coord460 : x 460 = (0:ℚ)

structure Coordinates50 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    : Prop where
  part0 : Coordinates50Part0 x E A phi
  part1 : Coordinates50Part1 x E A phi
  part2 : Coordinates50Part2 x E A phi
  part3 : Coordinates50Part3 x E A phi
  part4 : Coordinates50Part4 x E A phi
  part5 : Coordinates50Part5 x E A phi
  part6 : Coordinates50Part6 x E A phi
  part7 : Coordinates50Part7 x E A phi
  part8 : Coordinates50Part8 x E A phi
  part9 : Coordinates50Part9 x E A phi
  part10 : Coordinates50Part10 x E A phi
  part11 : Coordinates50Part11 x E A phi
  part12 : Coordinates50Part12 x E A phi
  part13 : Coordinates50Part13 x E A phi
  part14 : Coordinates50Part14 x E A phi
  part15 : Coordinates50Part15 x E A phi
  part16 : Coordinates50Part16 x E A phi
  part17 : Coordinates50Part17 x E A phi
  part18 : Coordinates50Part18 x E A phi
  part19 : Coordinates50Part19 x E A phi
  part20 : Coordinates50Part20 x E A phi
  part21 : Coordinates50Part21 x E A phi
  part22 : Coordinates50Part22 x E A phi

theorem shapeArithmetic50
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    (h0 : (∑ j,((E j).leading+(E j).middle))+(∑ k,∑ c,((A k c).leading+(A k c).middle-(nodeShift k+1)*(A k c).count))≤2*phi)
    : (((((1 : ℚ) / (2 : ℚ)) * ((E 0).leading:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((E 0).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((E 1).leading:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((E 1).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((E 2).leading:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((E 2).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 0).leading:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * ((A 0 0).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 0).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 1).leading:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * ((A 0 1).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 1).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 2).leading:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * ((A 0 2).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 2).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 3).leading:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * ((A 0 3).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 3).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 4).leading:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * ((A 0 4).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 4).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 5).leading:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * ((A 0 5).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 5).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 6).leading:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * ((A 0 6).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 0 6).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((-1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 0).leading:ℚ)) + ((-1 : ℚ) * ((A 1 0).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 0).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 1).leading:ℚ)) + ((-1 : ℚ) * ((A 1 1).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 1).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 2).leading:ℚ)) + ((-1 : ℚ) * ((A 1 2).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 2).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 3).leading:ℚ)) + ((-1 : ℚ) * ((A 1 3).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 3).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 4).leading:ℚ)) + ((-1 : ℚ) * ((A 1 4).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 4).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 5).leading:ℚ)) + ((-1 : ℚ) * ((A 1 5).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 5).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 6).leading:ℚ)) + ((-1 : ℚ) * ((A 1 6).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 1 6).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 0).leading:ℚ)) + ((-1 : ℚ) * ((A 2 0).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 0).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 1).leading:ℚ)) + ((-1 : ℚ) * ((A 2 1).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 1).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 2).leading:ℚ)) + ((-1 : ℚ) * ((A 2 2).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 2).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 3).leading:ℚ)) + ((-1 : ℚ) * ((A 2 3).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 3).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 4).leading:ℚ)) + ((-1 : ℚ) * ((A 2 4).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 4).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 5).leading:ℚ)) + ((-1 : ℚ) * ((A 2 5).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 5).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 6).leading:ℚ)) + ((-1 : ℚ) * ((A 2 6).count:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((A 2 6).middle:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ)) + ((-1 : ℚ) * (0:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * (0:ℚ))) ≤ (phi:ℚ)) := by
  have q0 := (Int.cast_le (R:=ℚ)).2 h0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  norm_num [nodeShift] at q0
  push_cast at q0
  norm_num
  linarith only [q0]

theorem shape50 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (phi : ℤ)
    (one : x 0=1)
    (coords : Coordinates50 x E A phi)
    (h0 : (∑ j,((E j).leading+(E j).middle))+(∑ k,∑ c,((A k c).leading+(A k c).middle-(nodeShift k+1)*(A k c).count))≤2*phi)
    : j0Physical.Holds x 50 := by
  apply semantic50 x one
  simp only [coords.part0.coord6,coords.part0.coord15,coords.part0.coord16,coords.part0.coord21,coords.part0.coord22,coords.part0.coord27,coords.part0.coord28,coords.part0.coord67,coords.part1.coord69,coords.part1.coord70,coords.part1.coord73,coords.part1.coord75,coords.part1.coord76,coords.part1.coord79,coords.part1.coord81,coords.part1.coord82,coords.part2.coord85,coords.part2.coord87,coords.part2.coord88,coords.part2.coord91,coords.part2.coord93,coords.part2.coord94,coords.part2.coord97,coords.part2.coord99,coords.part3.coord100,coords.part3.coord103,coords.part3.coord105,coords.part3.coord106,coords.part3.coord109,coords.part3.coord111,coords.part3.coord112,coords.part3.coord115,coords.part4.coord117,coords.part4.coord118,coords.part4.coord121,coords.part4.coord123,coords.part4.coord124,coords.part4.coord127,coords.part4.coord129,coords.part4.coord130,coords.part5.coord133,coords.part5.coord135,coords.part5.coord136,coords.part5.coord139,coords.part5.coord141,coords.part5.coord142,coords.part5.coord145,coords.part5.coord147,coords.part6.coord148,coords.part6.coord151,coords.part6.coord153,coords.part6.coord154,coords.part6.coord157,coords.part6.coord159,coords.part6.coord160,coords.part6.coord163,coords.part7.coord165,coords.part7.coord166,coords.part7.coord169,coords.part7.coord171,coords.part7.coord172,coords.part7.coord175,coords.part7.coord177,coords.part7.coord178,coords.part8.coord207,coords.part8.coord209,coords.part8.coord210,coords.part8.coord213,coords.part8.coord215,coords.part8.coord216,coords.part8.coord219,coords.part8.coord221,coords.part9.coord222,coords.part9.coord225,coords.part9.coord227,coords.part9.coord228,coords.part9.coord231,coords.part9.coord233,coords.part9.coord234,coords.part9.coord237,coords.part10.coord239,coords.part10.coord240,coords.part10.coord243,coords.part10.coord245,coords.part10.coord246,coords.part10.coord249,coords.part10.coord251,coords.part10.coord252,coords.part11.coord255,coords.part11.coord257,coords.part11.coord258,coords.part11.coord261,coords.part11.coord263,coords.part11.coord264,coords.part11.coord267,coords.part11.coord269,coords.part12.coord270,coords.part12.coord273,coords.part12.coord275,coords.part12.coord276,coords.part12.coord279,coords.part12.coord281,coords.part12.coord282,coords.part12.coord285,coords.part13.coord287,coords.part13.coord288,coords.part13.coord291,coords.part13.coord293,coords.part13.coord294,coords.part13.coord297,coords.part13.coord299,coords.part13.coord300,coords.part14.coord303,coords.part14.coord305,coords.part14.coord306,coords.part14.coord309,coords.part14.coord311,coords.part14.coord312,coords.part14.coord315,coords.part14.coord317,coords.part15.coord318,coords.part15.coord349,coords.part15.coord351,coords.part15.coord352,coords.part15.coord355,coords.part15.coord357,coords.part15.coord358,coords.part15.coord361,coords.part16.coord363,coords.part16.coord364,coords.part16.coord367,coords.part16.coord369,coords.part16.coord370,coords.part16.coord373,coords.part16.coord375,coords.part16.coord376,coords.part17.coord379,coords.part17.coord381,coords.part17.coord382,coords.part17.coord385,coords.part17.coord387,coords.part17.coord388,coords.part17.coord391,coords.part17.coord393,coords.part18.coord394,coords.part18.coord397,coords.part18.coord399,coords.part18.coord400,coords.part18.coord403,coords.part18.coord405,coords.part18.coord406,coords.part18.coord409,coords.part19.coord411,coords.part19.coord412,coords.part19.coord415,coords.part19.coord417,coords.part19.coord418,coords.part19.coord421,coords.part19.coord423,coords.part19.coord424,coords.part20.coord427,coords.part20.coord429,coords.part20.coord430,coords.part20.coord433,coords.part20.coord435,coords.part20.coord436,coords.part20.coord439,coords.part20.coord441,coords.part21.coord442,coords.part21.coord445,coords.part21.coord447,coords.part21.coord448,coords.part21.coord451,coords.part21.coord453,coords.part21.coord454,coords.part21.coord457,coords.part22.coord459,coords.part22.coord460]
  exact shapeArithmetic50 E A phi h0

theorem packedShape50
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (phi : ℤ)
    (s6 : scalar 6 = (phi:ℚ))
    (h0 : (∑ j,((E j).leading+(E j).middle))+(∑ k,∑ c,((A k c).leading+(A k c).middle-(nodeShift k+1)*(A k c).count))≤2*phi)
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 50 := by
  refine shape50 (packJ0 E A pc nc table scalar) E A phi (packJ0_zero E A pc nc table scalar) ?_ h0
  constructor
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 6 (by decide)).trans s6
    · exact packJ0_exterior E A pc nc table scalar 15 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 16 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 21 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 22 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 27 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 28 (by decide)
    · exact packJ0_node E A pc nc table scalar 67 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 69 (by decide)
    · exact packJ0_node E A pc nc table scalar 70 (by decide)
    · exact packJ0_node E A pc nc table scalar 73 (by decide)
    · exact packJ0_node E A pc nc table scalar 75 (by decide)
    · exact packJ0_node E A pc nc table scalar 76 (by decide)
    · exact packJ0_node E A pc nc table scalar 79 (by decide)
    · exact packJ0_node E A pc nc table scalar 81 (by decide)
    · exact packJ0_node E A pc nc table scalar 82 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 85 (by decide)
    · exact packJ0_node E A pc nc table scalar 87 (by decide)
    · exact packJ0_node E A pc nc table scalar 88 (by decide)
    · exact packJ0_node E A pc nc table scalar 91 (by decide)
    · exact packJ0_node E A pc nc table scalar 93 (by decide)
    · exact packJ0_node E A pc nc table scalar 94 (by decide)
    · exact packJ0_node E A pc nc table scalar 97 (by decide)
    · exact packJ0_node E A pc nc table scalar 99 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 100 (by decide)
    · exact packJ0_node E A pc nc table scalar 103 (by decide)
    · exact packJ0_node E A pc nc table scalar 105 (by decide)
    · exact packJ0_node E A pc nc table scalar 106 (by decide)
    · exact packJ0_node E A pc nc table scalar 109 (by decide)
    · exact packJ0_node E A pc nc table scalar 111 (by decide)
    · exact packJ0_node E A pc nc table scalar 112 (by decide)
    · exact packJ0_node E A pc nc table scalar 115 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 117 (by decide)
    · exact packJ0_node E A pc nc table scalar 118 (by decide)
    · exact packJ0_node E A pc nc table scalar 121 (by decide)
    · exact packJ0_node E A pc nc table scalar 123 (by decide)
    · exact packJ0_node E A pc nc table scalar 124 (by decide)
    · exact packJ0_node E A pc nc table scalar 127 (by decide)
    · exact packJ0_node E A pc nc table scalar 129 (by decide)
    · exact packJ0_node E A pc nc table scalar 130 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 133 (by decide)
    · exact packJ0_node E A pc nc table scalar 135 (by decide)
    · exact packJ0_node E A pc nc table scalar 136 (by decide)
    · exact packJ0_node E A pc nc table scalar 139 (by decide)
    · exact packJ0_node E A pc nc table scalar 141 (by decide)
    · exact packJ0_node E A pc nc table scalar 142 (by decide)
    · exact packJ0_node E A pc nc table scalar 145 (by decide)
    · exact packJ0_node E A pc nc table scalar 147 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 148 (by decide)
    · exact packJ0_node E A pc nc table scalar 151 (by decide)
    · exact packJ0_node E A pc nc table scalar 153 (by decide)
    · exact packJ0_node E A pc nc table scalar 154 (by decide)
    · exact packJ0_node E A pc nc table scalar 157 (by decide)
    · exact packJ0_node E A pc nc table scalar 159 (by decide)
    · exact packJ0_node E A pc nc table scalar 160 (by decide)
    · exact packJ0_node E A pc nc table scalar 163 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 165 (by decide)
    · exact packJ0_node E A pc nc table scalar 166 (by decide)
    · exact packJ0_node E A pc nc table scalar 169 (by decide)
    · exact packJ0_node E A pc nc table scalar 171 (by decide)
    · exact packJ0_node E A pc nc table scalar 172 (by decide)
    · exact packJ0_node E A pc nc table scalar 175 (by decide)
    · exact packJ0_node E A pc nc table scalar 177 (by decide)
    · exact packJ0_node E A pc nc table scalar 178 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 207 (by decide)
    · exact packJ0_node E A pc nc table scalar 209 (by decide)
    · exact packJ0_node E A pc nc table scalar 210 (by decide)
    · exact packJ0_node E A pc nc table scalar 213 (by decide)
    · exact packJ0_node E A pc nc table scalar 215 (by decide)
    · exact packJ0_node E A pc nc table scalar 216 (by decide)
    · exact packJ0_node E A pc nc table scalar 219 (by decide)
    · exact packJ0_node E A pc nc table scalar 221 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 222 (by decide)
    · exact packJ0_node E A pc nc table scalar 225 (by decide)
    · exact packJ0_node E A pc nc table scalar 227 (by decide)
    · exact packJ0_node E A pc nc table scalar 228 (by decide)
    · exact packJ0_node E A pc nc table scalar 231 (by decide)
    · exact packJ0_node E A pc nc table scalar 233 (by decide)
    · exact packJ0_node E A pc nc table scalar 234 (by decide)
    · exact packJ0_node E A pc nc table scalar 237 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 239 (by decide)
    · exact packJ0_node E A pc nc table scalar 240 (by decide)
    · exact packJ0_node E A pc nc table scalar 243 (by decide)
    · exact packJ0_node E A pc nc table scalar 245 (by decide)
    · exact packJ0_node E A pc nc table scalar 246 (by decide)
    · exact packJ0_node E A pc nc table scalar 249 (by decide)
    · exact packJ0_node E A pc nc table scalar 251 (by decide)
    · exact packJ0_node E A pc nc table scalar 252 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 255 (by decide)
    · exact packJ0_node E A pc nc table scalar 257 (by decide)
    · exact packJ0_node E A pc nc table scalar 258 (by decide)
    · exact packJ0_node E A pc nc table scalar 261 (by decide)
    · exact packJ0_node E A pc nc table scalar 263 (by decide)
    · exact packJ0_node E A pc nc table scalar 264 (by decide)
    · exact packJ0_node E A pc nc table scalar 267 (by decide)
    · exact packJ0_node E A pc nc table scalar 269 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 270 (by decide)
    · exact packJ0_node E A pc nc table scalar 273 (by decide)
    · exact packJ0_node E A pc nc table scalar 275 (by decide)
    · exact packJ0_node E A pc nc table scalar 276 (by decide)
    · exact packJ0_node E A pc nc table scalar 279 (by decide)
    · exact packJ0_node E A pc nc table scalar 281 (by decide)
    · exact packJ0_node E A pc nc table scalar 282 (by decide)
    · exact packJ0_node E A pc nc table scalar 285 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 287 (by decide)
    · exact packJ0_node E A pc nc table scalar 288 (by decide)
    · exact packJ0_node E A pc nc table scalar 291 (by decide)
    · exact packJ0_node E A pc nc table scalar 293 (by decide)
    · exact packJ0_node E A pc nc table scalar 294 (by decide)
    · exact packJ0_node E A pc nc table scalar 297 (by decide)
    · exact packJ0_node E A pc nc table scalar 299 (by decide)
    · exact packJ0_node E A pc nc table scalar 300 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 303 (by decide)
    · exact packJ0_node E A pc nc table scalar 305 (by decide)
    · exact packJ0_node E A pc nc table scalar 306 (by decide)
    · exact packJ0_node E A pc nc table scalar 309 (by decide)
    · exact packJ0_node E A pc nc table scalar 311 (by decide)
    · exact packJ0_node E A pc nc table scalar 312 (by decide)
    · exact packJ0_node E A pc nc table scalar 315 (by decide)
    · exact packJ0_node E A pc nc table scalar 317 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 318 (by decide)
    · exact packJ0_node E A pc nc table scalar 349 (by decide)
    · exact packJ0_node E A pc nc table scalar 351 (by decide)
    · exact packJ0_node E A pc nc table scalar 352 (by decide)
    · exact packJ0_node E A pc nc table scalar 355 (by decide)
    · exact packJ0_node E A pc nc table scalar 357 (by decide)
    · exact packJ0_node E A pc nc table scalar 358 (by decide)
    · exact packJ0_node E A pc nc table scalar 361 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 363 (by decide)
    · exact packJ0_node E A pc nc table scalar 364 (by decide)
    · exact packJ0_node E A pc nc table scalar 367 (by decide)
    · exact packJ0_node E A pc nc table scalar 369 (by decide)
    · exact packJ0_node E A pc nc table scalar 370 (by decide)
    · exact packJ0_node E A pc nc table scalar 373 (by decide)
    · exact packJ0_node E A pc nc table scalar 375 (by decide)
    · exact packJ0_node E A pc nc table scalar 376 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 379 (by decide)
    · exact packJ0_node E A pc nc table scalar 381 (by decide)
    · exact packJ0_node E A pc nc table scalar 382 (by decide)
    · exact packJ0_node E A pc nc table scalar 385 (by decide)
    · exact packJ0_node E A pc nc table scalar 387 (by decide)
    · exact packJ0_node E A pc nc table scalar 388 (by decide)
    · exact packJ0_node E A pc nc table scalar 391 (by decide)
    · exact packJ0_node E A pc nc table scalar 393 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 394 (by decide)
    · exact packJ0_node E A pc nc table scalar 397 (by decide)
    · exact packJ0_node E A pc nc table scalar 399 (by decide)
    · exact packJ0_node E A pc nc table scalar 400 (by decide)
    · exact packJ0_node E A pc nc table scalar 403 (by decide)
    · exact packJ0_node E A pc nc table scalar 405 (by decide)
    · exact packJ0_node E A pc nc table scalar 406 (by decide)
    · exact packJ0_node E A pc nc table scalar 409 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 411 (by decide)
    · exact packJ0_node E A pc nc table scalar 412 (by decide)
    · exact packJ0_node E A pc nc table scalar 415 (by decide)
    · exact packJ0_node E A pc nc table scalar 417 (by decide)
    · exact packJ0_node E A pc nc table scalar 418 (by decide)
    · exact packJ0_node E A pc nc table scalar 421 (by decide)
    · exact packJ0_node E A pc nc table scalar 423 (by decide)
    · exact packJ0_node E A pc nc table scalar 424 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 427 (by decide)
    · exact packJ0_node E A pc nc table scalar 429 (by decide)
    · exact packJ0_node E A pc nc table scalar 430 (by decide)
    · exact packJ0_node E A pc nc table scalar 433 (by decide)
    · exact packJ0_node E A pc nc table scalar 435 (by decide)
    · exact packJ0_node E A pc nc table scalar 436 (by decide)
    · exact packJ0_node E A pc nc table scalar 439 (by decide)
    · exact packJ0_node E A pc nc table scalar 441 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 442 (by decide)
    · exact packJ0_node E A pc nc table scalar 445 (by decide)
    · exact packJ0_node E A pc nc table scalar 447 (by decide)
    · exact packJ0_node E A pc nc table scalar 448 (by decide)
    · exact packJ0_node E A pc nc table scalar 451 (by decide)
    · exact packJ0_node E A pc nc table scalar 453 (by decide)
    · exact packJ0_node E A pc nc table scalar 454 (by decide)
    · exact packJ0_node E A pc nc table scalar 457 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 459 (by decide)
    · exact packJ0_node E A pc nc table scalar 460 (by decide)

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow50 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 50 := by
  rw [B.assignment_packed]
  refine packedShape50 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates (betaFirstDegree data)  ?_ (root_phi_sums data B.inputs B.cap B.exterior B.node)
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart5

-- merged module BetaKernelJ0ActualGlobalPart6
section Merged_BetaKernelJ0ActualGlobalPart6
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic51 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 19)) + ((2 : ℚ) * (x 25)) + ((2 : ℚ) * (x 68)) + ((2 : ℚ) * (x 74)) + ((2 : ℚ) * (x 80)) + ((2 : ℚ) * (x 86)) + ((2 : ℚ) * (x 92)) + ((2 : ℚ) * (x 98)) + ((2 : ℚ) * (x 104)) + ((2 : ℚ) * (x 110)) + ((2 : ℚ) * (x 116)) + ((2 : ℚ) * (x 122)) + ((2 : ℚ) * (x 128)) + ((2 : ℚ) * (x 134)) + ((2 : ℚ) * (x 140)) + ((2 : ℚ) * (x 146)) + ((2 : ℚ) * (x 152)) + ((2 : ℚ) * (x 158)) + ((2 : ℚ) * (x 164)) + ((2 : ℚ) * (x 170)) + ((2 : ℚ) * (x 176)) + ((2 : ℚ) * (x 208)) + ((2 : ℚ) * (x 214)) + ((2 : ℚ) * (x 220)) + ((2 : ℚ) * (x 226)) + ((2 : ℚ) * (x 232)) + ((2 : ℚ) * (x 238)) + ((2 : ℚ) * (x 244)) + ((2 : ℚ) * (x 250)) + ((2 : ℚ) * (x 256)) + ((2 : ℚ) * (x 262)) + ((2 : ℚ) * (x 268)) + ((2 : ℚ) * (x 274)) + ((2 : ℚ) * (x 280)) + ((2 : ℚ) * (x 286)) + ((2 : ℚ) * (x 292)) + ((2 : ℚ) * (x 298)) + ((2 : ℚ) * (x 304)) + ((2 : ℚ) * (x 310)) + ((2 : ℚ) * (x 316)) + ((2 : ℚ) * (x 350)) + ((2 : ℚ) * (x 356)) + ((2 : ℚ) * (x 362)) + ((2 : ℚ) * (x 368)) + ((2 : ℚ) * (x 374)) + ((2 : ℚ) * (x 380)) + ((2 : ℚ) * (x 386)) + ((2 : ℚ) * (x 392)) + ((2 : ℚ) * (x 398)) + ((2 : ℚ) * (x 404)) + ((2 : ℚ) * (x 410)) + ((2 : ℚ) * (x 416)) + ((2 : ℚ) * (x 422)) + ((2 : ℚ) * (x 428)) + ((2 : ℚ) * (x 434)) + ((2 : ℚ) * (x 440)) + ((2 : ℚ) * (x 446)) + ((2 : ℚ) * (x 452)) + ((2 : ℚ) * (x 458))) ≤ (((8 : ℚ) * (x 4)) + (((1 : ℚ) / (2 : ℚ)) * (x 5)) + (x 15) + ((2 : ℚ) * (x 18)) + (x 21) + ((2 : ℚ) * (x 24)) + (x 27) + ((2 : ℚ) * (x 30)) + (x 69) + ((2 : ℚ) * (x 72)) + (x 67) + (x 75) + ((2 : ℚ) * (x 78)) + (x 73) + (x 81) + ((2 : ℚ) * (x 84)) + (x 79) + (x 87) + ((2 : ℚ) * (x 90)) + (x 85) + (x 93) + ((2 : ℚ) * (x 96)) + (x 91) + (x 99) + ((2 : ℚ) * (x 102)) + (x 97) + (x 105) + ((2 : ℚ) * (x 108)) + (x 103) + (x 111) + ((2 : ℚ) * (x 114)) + (x 109) + (x 117) + ((2 : ℚ) * (x 120)) + (x 115) + (x 123) + ((2 : ℚ) * (x 126)) + (x 121) + (x 129) + ((2 : ℚ) * (x 132)) + (x 127) + (x 135) + ((2 : ℚ) * (x 138)) + (x 133) + (x 141) + ((2 : ℚ) * (x 144)) + (x 139) + (x 147) + ((2 : ℚ) * (x 150)) + (x 145) + (x 153) + ((2 : ℚ) * (x 156)) + (x 151) + (x 159) + ((2 : ℚ) * (x 162)) + (x 157) + (x 165) + ((2 : ℚ) * (x 168)) + (x 163) + (x 171) + ((2 : ℚ) * (x 174)) + (x 169) + (x 177) + ((2 : ℚ) * (x 180)) + (x 175) + (x 209) + ((2 : ℚ) * (x 212)) + ((2 : ℚ) * (x 207)) + (x 215) + ((2 : ℚ) * (x 218)) + ((2 : ℚ) * (x 213)) + (x 221) + ((2 : ℚ) * (x 224)) + ((2 : ℚ) * (x 219)) + (x 227) + ((2 : ℚ) * (x 230)) + ((2 : ℚ) * (x 225)) + (x 233) + ((2 : ℚ) * (x 236)) + ((2 : ℚ) * (x 231)) + (x 239) + ((2 : ℚ) * (x 242)) + ((2 : ℚ) * (x 237)) + (x 245) + ((2 : ℚ) * (x 248)) + ((2 : ℚ) * (x 243)) + (x 251) + ((2 : ℚ) * (x 254)) + ((2 : ℚ) * (x 249)) + (x 257) + ((2 : ℚ) * (x 260)) + ((2 : ℚ) * (x 255)) + (x 263) + ((2 : ℚ) * (x 266)) + ((2 : ℚ) * (x 261)) + (x 269) + ((2 : ℚ) * (x 272)) + ((2 : ℚ) * (x 267)) + (x 275) + ((2 : ℚ) * (x 278)) + ((2 : ℚ) * (x 273)) + (x 281) + ((2 : ℚ) * (x 284)) + ((2 : ℚ) * (x 279)) + (x 287) + ((2 : ℚ) * (x 290)) + ((2 : ℚ) * (x 285)) + (x 293) + ((2 : ℚ) * (x 296)) + ((2 : ℚ) * (x 291)) + (x 299) + ((2 : ℚ) * (x 302)) + ((2 : ℚ) * (x 297)) + (x 305) + ((2 : ℚ) * (x 308)) + ((2 : ℚ) * (x 303)) + (x 311) + ((2 : ℚ) * (x 314)) + ((2 : ℚ) * (x 309)) + (x 317) + ((2 : ℚ) * (x 320)) + ((2 : ℚ) * (x 315)) + (x 351) + ((2 : ℚ) * (x 354)) + ((3 : ℚ) * (x 349)) + (x 357) + ((2 : ℚ) * (x 360)) + ((3 : ℚ) * (x 355)) + (x 363) + ((2 : ℚ) * (x 366)) + ((3 : ℚ) * (x 361)) + (x 369) + ((2 : ℚ) * (x 372)) + ((3 : ℚ) * (x 367)) + (x 375) + ((2 : ℚ) * (x 378)) + ((3 : ℚ) * (x 373)) + (x 381) + ((2 : ℚ) * (x 384)) + ((3 : ℚ) * (x 379)) + (x 387) + ((2 : ℚ) * (x 390)) + ((3 : ℚ) * (x 385)) + (x 393) + ((2 : ℚ) * (x 396)) + ((3 : ℚ) * (x 391)) + (x 399) + ((2 : ℚ) * (x 402)) + ((3 : ℚ) * (x 397)) + (x 405) + ((2 : ℚ) * (x 408)) + ((3 : ℚ) * (x 403)) + (x 411) + ((2 : ℚ) * (x 414)) + ((3 : ℚ) * (x 409)) + (x 417) + ((2 : ℚ) * (x 420)) + ((3 : ℚ) * (x 415)) + (x 423) + ((2 : ℚ) * (x 426)) + ((3 : ℚ) * (x 421)) + (x 429) + ((2 : ℚ) * (x 432)) + ((3 : ℚ) * (x 427)) + (x 435) + ((2 : ℚ) * (x 438)) + ((3 : ℚ) * (x 433)) + (x 441) + ((2 : ℚ) * (x 444)) + ((3 : ℚ) * (x 439)) + (x 447) + ((2 : ℚ) * (x 450)) + ((3 : ℚ) * (x 445)) + (x 453) + ((2 : ℚ) * (x 456)) + ((3 : ℚ) * (x 451)) + (x 459) + ((2 : ℚ) * (x 462)) + ((3 : ℚ) * (x 457))))) :
    j0Physical.Holds x 51 := by
  change r51.Holds x
  norm_num [r51,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates51Part0 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord4 : x 4 = (eDegree:ℚ)
  coord5 : x 5 = ((sourceDegree:ℚ)-8*eDegree)
  coord13 : x 13 = ((E 0).tau:ℚ)
  coord15 : x 15 = ((E 0).leading:ℚ)
  coord18 : x 18 = ((E 0).ROrder:ℚ)
  coord19 : x 19 = ((E 1).tau:ℚ)
  coord21 : x 21 = ((E 1).leading:ℚ)
  coord24 : x 24 = ((E 1).ROrder:ℚ)

structure Coordinates51Part1 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord25 : x 25 = ((E 2).tau:ℚ)
  coord27 : x 27 = ((E 2).leading:ℚ)
  coord30 : x 30 = ((E 2).ROrder:ℚ)
  coord67 : x 67 = ((A 0 0).count:ℚ)
  coord68 : x 68 = ((A 0 0).tau:ℚ)
  coord69 : x 69 = ((A 0 0).leading:ℚ)
  coord72 : x 72 = ((A 0 0).ROrder:ℚ)
  coord73 : x 73 = ((A 0 1).count:ℚ)

structure Coordinates51Part2 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord74 : x 74 = ((A 0 1).tau:ℚ)
  coord75 : x 75 = ((A 0 1).leading:ℚ)
  coord78 : x 78 = ((A 0 1).ROrder:ℚ)
  coord79 : x 79 = (0:ℚ)
  coord80 : x 80 = (0:ℚ)
  coord81 : x 81 = (0:ℚ)
  coord84 : x 84 = (0:ℚ)
  coord85 : x 85 = (0:ℚ)

structure Coordinates51Part3 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord86 : x 86 = (0:ℚ)
  coord87 : x 87 = (0:ℚ)
  coord90 : x 90 = (0:ℚ)
  coord91 : x 91 = ((A 0 2).count:ℚ)
  coord92 : x 92 = ((A 0 2).tau:ℚ)
  coord93 : x 93 = ((A 0 2).leading:ℚ)
  coord96 : x 96 = ((A 0 2).ROrder:ℚ)
  coord97 : x 97 = (0:ℚ)

structure Coordinates51Part4 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord98 : x 98 = (0:ℚ)
  coord99 : x 99 = (0:ℚ)
  coord102 : x 102 = (0:ℚ)
  coord103 : x 103 = (0:ℚ)
  coord104 : x 104 = (0:ℚ)
  coord105 : x 105 = (0:ℚ)
  coord108 : x 108 = (0:ℚ)
  coord109 : x 109 = ((A 0 3).count:ℚ)

structure Coordinates51Part5 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord110 : x 110 = ((A 0 3).tau:ℚ)
  coord111 : x 111 = ((A 0 3).leading:ℚ)
  coord114 : x 114 = ((A 0 3).ROrder:ℚ)
  coord115 : x 115 = (0:ℚ)
  coord116 : x 116 = (0:ℚ)
  coord117 : x 117 = (0:ℚ)
  coord120 : x 120 = (0:ℚ)
  coord121 : x 121 = (0:ℚ)

structure Coordinates51Part6 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord122 : x 122 = (0:ℚ)
  coord123 : x 123 = (0:ℚ)
  coord126 : x 126 = (0:ℚ)
  coord127 : x 127 = ((A 0 4).count:ℚ)
  coord128 : x 128 = ((A 0 4).tau:ℚ)
  coord129 : x 129 = ((A 0 4).leading:ℚ)
  coord132 : x 132 = ((A 0 4).ROrder:ℚ)
  coord133 : x 133 = (0:ℚ)

structure Coordinates51Part7 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord134 : x 134 = (0:ℚ)
  coord135 : x 135 = (0:ℚ)
  coord138 : x 138 = (0:ℚ)
  coord139 : x 139 = (0:ℚ)
  coord140 : x 140 = (0:ℚ)
  coord141 : x 141 = (0:ℚ)
  coord144 : x 144 = (0:ℚ)
  coord145 : x 145 = ((A 0 5).count:ℚ)

structure Coordinates51Part8 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord146 : x 146 = ((A 0 5).tau:ℚ)
  coord147 : x 147 = ((A 0 5).leading:ℚ)
  coord150 : x 150 = ((A 0 5).ROrder:ℚ)
  coord151 : x 151 = (0:ℚ)
  coord152 : x 152 = (0:ℚ)
  coord153 : x 153 = (0:ℚ)
  coord156 : x 156 = (0:ℚ)
  coord157 : x 157 = (0:ℚ)

structure Coordinates51Part9 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord158 : x 158 = (0:ℚ)
  coord159 : x 159 = (0:ℚ)
  coord162 : x 162 = (0:ℚ)
  coord163 : x 163 = ((A 0 6).count:ℚ)
  coord164 : x 164 = ((A 0 6).tau:ℚ)
  coord165 : x 165 = ((A 0 6).leading:ℚ)
  coord168 : x 168 = ((A 0 6).ROrder:ℚ)
  coord169 : x 169 = (0:ℚ)

structure Coordinates51Part10 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord170 : x 170 = (0:ℚ)
  coord171 : x 171 = (0:ℚ)
  coord174 : x 174 = (0:ℚ)
  coord175 : x 175 = (0:ℚ)
  coord176 : x 176 = (0:ℚ)
  coord177 : x 177 = (0:ℚ)
  coord180 : x 180 = (0:ℚ)
  coord207 : x 207 = ((A 1 0).count:ℚ)

structure Coordinates51Part11 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord208 : x 208 = ((A 1 0).tau:ℚ)
  coord209 : x 209 = ((A 1 0).leading:ℚ)
  coord212 : x 212 = ((A 1 0).ROrder:ℚ)
  coord213 : x 213 = ((A 1 1).count:ℚ)
  coord214 : x 214 = ((A 1 1).tau:ℚ)
  coord215 : x 215 = ((A 1 1).leading:ℚ)
  coord218 : x 218 = ((A 1 1).ROrder:ℚ)
  coord219 : x 219 = (0:ℚ)

structure Coordinates51Part12 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord220 : x 220 = (0:ℚ)
  coord221 : x 221 = (0:ℚ)
  coord224 : x 224 = (0:ℚ)
  coord225 : x 225 = (0:ℚ)
  coord226 : x 226 = (0:ℚ)
  coord227 : x 227 = (0:ℚ)
  coord230 : x 230 = (0:ℚ)
  coord231 : x 231 = ((A 1 2).count:ℚ)

structure Coordinates51Part13 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord232 : x 232 = ((A 1 2).tau:ℚ)
  coord233 : x 233 = ((A 1 2).leading:ℚ)
  coord236 : x 236 = ((A 1 2).ROrder:ℚ)
  coord237 : x 237 = (0:ℚ)
  coord238 : x 238 = (0:ℚ)
  coord239 : x 239 = (0:ℚ)
  coord242 : x 242 = (0:ℚ)
  coord243 : x 243 = (0:ℚ)

structure Coordinates51Part14 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord244 : x 244 = (0:ℚ)
  coord245 : x 245 = (0:ℚ)
  coord248 : x 248 = (0:ℚ)
  coord249 : x 249 = ((A 1 3).count:ℚ)
  coord250 : x 250 = ((A 1 3).tau:ℚ)
  coord251 : x 251 = ((A 1 3).leading:ℚ)
  coord254 : x 254 = ((A 1 3).ROrder:ℚ)
  coord255 : x 255 = (0:ℚ)

structure Coordinates51Part15 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord256 : x 256 = (0:ℚ)
  coord257 : x 257 = (0:ℚ)
  coord260 : x 260 = (0:ℚ)
  coord261 : x 261 = (0:ℚ)
  coord262 : x 262 = (0:ℚ)
  coord263 : x 263 = (0:ℚ)
  coord266 : x 266 = (0:ℚ)
  coord267 : x 267 = ((A 1 4).count:ℚ)

structure Coordinates51Part16 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord268 : x 268 = ((A 1 4).tau:ℚ)
  coord269 : x 269 = ((A 1 4).leading:ℚ)
  coord272 : x 272 = ((A 1 4).ROrder:ℚ)
  coord273 : x 273 = (0:ℚ)
  coord274 : x 274 = (0:ℚ)
  coord275 : x 275 = (0:ℚ)
  coord278 : x 278 = (0:ℚ)
  coord279 : x 279 = (0:ℚ)

structure Coordinates51Part17 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord280 : x 280 = (0:ℚ)
  coord281 : x 281 = (0:ℚ)
  coord284 : x 284 = (0:ℚ)
  coord285 : x 285 = ((A 1 5).count:ℚ)
  coord286 : x 286 = ((A 1 5).tau:ℚ)
  coord287 : x 287 = ((A 1 5).leading:ℚ)
  coord290 : x 290 = ((A 1 5).ROrder:ℚ)
  coord291 : x 291 = (0:ℚ)

structure Coordinates51Part18 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord292 : x 292 = (0:ℚ)
  coord293 : x 293 = (0:ℚ)
  coord296 : x 296 = (0:ℚ)
  coord297 : x 297 = (0:ℚ)
  coord298 : x 298 = (0:ℚ)
  coord299 : x 299 = (0:ℚ)
  coord302 : x 302 = (0:ℚ)
  coord303 : x 303 = ((A 1 6).count:ℚ)

structure Coordinates51Part19 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord304 : x 304 = ((A 1 6).tau:ℚ)
  coord305 : x 305 = ((A 1 6).leading:ℚ)
  coord308 : x 308 = ((A 1 6).ROrder:ℚ)
  coord309 : x 309 = (0:ℚ)
  coord310 : x 310 = (0:ℚ)
  coord311 : x 311 = (0:ℚ)
  coord314 : x 314 = (0:ℚ)
  coord315 : x 315 = (0:ℚ)

structure Coordinates51Part20 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord316 : x 316 = (0:ℚ)
  coord317 : x 317 = (0:ℚ)
  coord320 : x 320 = (0:ℚ)
  coord349 : x 349 = ((A 2 0).count:ℚ)
  coord350 : x 350 = ((A 2 0).tau:ℚ)
  coord351 : x 351 = ((A 2 0).leading:ℚ)
  coord354 : x 354 = ((A 2 0).ROrder:ℚ)
  coord355 : x 355 = ((A 2 1).count:ℚ)

structure Coordinates51Part21 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord356 : x 356 = ((A 2 1).tau:ℚ)
  coord357 : x 357 = ((A 2 1).leading:ℚ)
  coord360 : x 360 = ((A 2 1).ROrder:ℚ)
  coord361 : x 361 = (0:ℚ)
  coord362 : x 362 = (0:ℚ)
  coord363 : x 363 = (0:ℚ)
  coord366 : x 366 = (0:ℚ)
  coord367 : x 367 = (0:ℚ)

structure Coordinates51Part22 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord368 : x 368 = (0:ℚ)
  coord369 : x 369 = (0:ℚ)
  coord372 : x 372 = (0:ℚ)
  coord373 : x 373 = ((A 2 2).count:ℚ)
  coord374 : x 374 = ((A 2 2).tau:ℚ)
  coord375 : x 375 = ((A 2 2).leading:ℚ)
  coord378 : x 378 = ((A 2 2).ROrder:ℚ)
  coord379 : x 379 = (0:ℚ)

structure Coordinates51Part23 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord380 : x 380 = (0:ℚ)
  coord381 : x 381 = (0:ℚ)
  coord384 : x 384 = (0:ℚ)
  coord385 : x 385 = (0:ℚ)
  coord386 : x 386 = (0:ℚ)
  coord387 : x 387 = (0:ℚ)
  coord390 : x 390 = (0:ℚ)
  coord391 : x 391 = ((A 2 3).count:ℚ)

structure Coordinates51Part24 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord392 : x 392 = ((A 2 3).tau:ℚ)
  coord393 : x 393 = ((A 2 3).leading:ℚ)
  coord396 : x 396 = ((A 2 3).ROrder:ℚ)
  coord397 : x 397 = (0:ℚ)
  coord398 : x 398 = (0:ℚ)
  coord399 : x 399 = (0:ℚ)
  coord402 : x 402 = (0:ℚ)
  coord403 : x 403 = (0:ℚ)

structure Coordinates51Part25 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord404 : x 404 = (0:ℚ)
  coord405 : x 405 = (0:ℚ)
  coord408 : x 408 = (0:ℚ)
  coord409 : x 409 = ((A 2 4).count:ℚ)
  coord410 : x 410 = ((A 2 4).tau:ℚ)
  coord411 : x 411 = ((A 2 4).leading:ℚ)
  coord414 : x 414 = ((A 2 4).ROrder:ℚ)
  coord415 : x 415 = (0:ℚ)

structure Coordinates51Part26 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord416 : x 416 = (0:ℚ)
  coord417 : x 417 = (0:ℚ)
  coord420 : x 420 = (0:ℚ)
  coord421 : x 421 = (0:ℚ)
  coord422 : x 422 = (0:ℚ)
  coord423 : x 423 = (0:ℚ)
  coord426 : x 426 = (0:ℚ)
  coord427 : x 427 = ((A 2 5).count:ℚ)

structure Coordinates51Part27 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord428 : x 428 = ((A 2 5).tau:ℚ)
  coord429 : x 429 = ((A 2 5).leading:ℚ)
  coord432 : x 432 = ((A 2 5).ROrder:ℚ)
  coord433 : x 433 = (0:ℚ)
  coord434 : x 434 = (0:ℚ)
  coord435 : x 435 = (0:ℚ)
  coord438 : x 438 = (0:ℚ)
  coord439 : x 439 = (0:ℚ)

structure Coordinates51Part28 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord440 : x 440 = (0:ℚ)
  coord441 : x 441 = (0:ℚ)
  coord444 : x 444 = (0:ℚ)
  coord445 : x 445 = ((A 2 6).count:ℚ)
  coord446 : x 446 = ((A 2 6).tau:ℚ)
  coord447 : x 447 = ((A 2 6).leading:ℚ)
  coord450 : x 450 = ((A 2 6).ROrder:ℚ)
  coord451 : x 451 = (0:ℚ)

structure Coordinates51Part29 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord452 : x 452 = (0:ℚ)
  coord453 : x 453 = (0:ℚ)
  coord456 : x 456 = (0:ℚ)
  coord457 : x 457 = (0:ℚ)
  coord458 : x 458 = (0:ℚ)
  coord459 : x 459 = (0:ℚ)
  coord462 : x 462 = (0:ℚ)

structure Coordinates51 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  part0 : Coordinates51Part0 x E A eDegree sourceDegree dDegree
  part1 : Coordinates51Part1 x E A eDegree sourceDegree dDegree
  part2 : Coordinates51Part2 x E A eDegree sourceDegree dDegree
  part3 : Coordinates51Part3 x E A eDegree sourceDegree dDegree
  part4 : Coordinates51Part4 x E A eDegree sourceDegree dDegree
  part5 : Coordinates51Part5 x E A eDegree sourceDegree dDegree
  part6 : Coordinates51Part6 x E A eDegree sourceDegree dDegree
  part7 : Coordinates51Part7 x E A eDegree sourceDegree dDegree
  part8 : Coordinates51Part8 x E A eDegree sourceDegree dDegree
  part9 : Coordinates51Part9 x E A eDegree sourceDegree dDegree
  part10 : Coordinates51Part10 x E A eDegree sourceDegree dDegree
  part11 : Coordinates51Part11 x E A eDegree sourceDegree dDegree
  part12 : Coordinates51Part12 x E A eDegree sourceDegree dDegree
  part13 : Coordinates51Part13 x E A eDegree sourceDegree dDegree
  part14 : Coordinates51Part14 x E A eDegree sourceDegree dDegree
  part15 : Coordinates51Part15 x E A eDegree sourceDegree dDegree
  part16 : Coordinates51Part16 x E A eDegree sourceDegree dDegree
  part17 : Coordinates51Part17 x E A eDegree sourceDegree dDegree
  part18 : Coordinates51Part18 x E A eDegree sourceDegree dDegree
  part19 : Coordinates51Part19 x E A eDegree sourceDegree dDegree
  part20 : Coordinates51Part20 x E A eDegree sourceDegree dDegree
  part21 : Coordinates51Part21 x E A eDegree sourceDegree dDegree
  part22 : Coordinates51Part22 x E A eDegree sourceDegree dDegree
  part23 : Coordinates51Part23 x E A eDegree sourceDegree dDegree
  part24 : Coordinates51Part24 x E A eDegree sourceDegree dDegree
  part25 : Coordinates51Part25 x E A eDegree sourceDegree dDegree
  part26 : Coordinates51Part26 x E A eDegree sourceDegree dDegree
  part27 : Coordinates51Part27 x E A eDegree sourceDegree dDegree
  part28 : Coordinates51Part28 x E A eDegree sourceDegree dDegree
  part29 : Coordinates51Part29 x E A eDegree sourceDegree dDegree

theorem shapeArithmetic51
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    (h0 : 2*(dDegree:ℚ)≤8*(eDegree:ℚ)+((sourceDegree:ℚ)-8*eDegree)/2+((∑ j,((E j).leading+2*(E j).ROrder)):ℤ)+((∑ k,∑ c,((A k c).leading+2*(A k c).ROrder+((k.val:ℤ)+1)*(A k c).count)):ℤ))
    (h1 : (∑ b,(E b).tau)+(∑ k,∑ c,(A k c).tau)=dDegree)
    : ((((2 : ℚ) * ((E 0).tau:ℚ)) + ((2 : ℚ) * ((E 1).tau:ℚ)) + ((2 : ℚ) * ((E 2).tau:ℚ)) + ((2 : ℚ) * ((A 0 0).tau:ℚ)) + ((2 : ℚ) * ((A 0 1).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 0 2).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 0 3).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 0 4).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 0 5).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 0 6).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 1 0).tau:ℚ)) + ((2 : ℚ) * ((A 1 1).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 1 2).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 1 3).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 1 4).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 1 5).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 1 6).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 2 0).tau:ℚ)) + ((2 : ℚ) * ((A 2 1).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 2 2).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 2 3).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 2 4).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 2 5).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * ((A 2 6).tau:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ))) ≤ (((8 : ℚ) * (eDegree:ℚ)) + (((1 : ℚ) / (2 : ℚ)) * ((sourceDegree:ℚ)-8*eDegree)) + ((E 0).leading:ℚ) + ((2 : ℚ) * ((E 0).ROrder:ℚ)) + ((E 1).leading:ℚ) + ((2 : ℚ) * ((E 1).ROrder:ℚ)) + ((E 2).leading:ℚ) + ((2 : ℚ) * ((E 2).ROrder:ℚ)) + ((A 0 0).leading:ℚ) + ((2 : ℚ) * ((A 0 0).ROrder:ℚ)) + ((A 0 0).count:ℚ) + ((A 0 1).leading:ℚ) + ((2 : ℚ) * ((A 0 1).ROrder:ℚ)) + ((A 0 1).count:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((A 0 2).leading:ℚ) + ((2 : ℚ) * ((A 0 2).ROrder:ℚ)) + ((A 0 2).count:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((A 0 3).leading:ℚ) + ((2 : ℚ) * ((A 0 3).ROrder:ℚ)) + ((A 0 3).count:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((A 0 4).leading:ℚ) + ((2 : ℚ) * ((A 0 4).ROrder:ℚ)) + ((A 0 4).count:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((A 0 5).leading:ℚ) + ((2 : ℚ) * ((A 0 5).ROrder:ℚ)) + ((A 0 5).count:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((A 0 6).leading:ℚ) + ((2 : ℚ) * ((A 0 6).ROrder:ℚ)) + ((A 0 6).count:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((A 1 0).leading:ℚ) + ((2 : ℚ) * ((A 1 0).ROrder:ℚ)) + ((2 : ℚ) * ((A 1 0).count:ℚ)) + ((A 1 1).leading:ℚ) + ((2 : ℚ) * ((A 1 1).ROrder:ℚ)) + ((2 : ℚ) * ((A 1 1).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((A 1 2).leading:ℚ) + ((2 : ℚ) * ((A 1 2).ROrder:ℚ)) + ((2 : ℚ) * ((A 1 2).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((A 1 3).leading:ℚ) + ((2 : ℚ) * ((A 1 3).ROrder:ℚ)) + ((2 : ℚ) * ((A 1 3).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((A 1 4).leading:ℚ) + ((2 : ℚ) * ((A 1 4).ROrder:ℚ)) + ((2 : ℚ) * ((A 1 4).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((A 1 5).leading:ℚ) + ((2 : ℚ) * ((A 1 5).ROrder:ℚ)) + ((2 : ℚ) * ((A 1 5).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((A 1 6).leading:ℚ) + ((2 : ℚ) * ((A 1 6).ROrder:ℚ)) + ((2 : ℚ) * ((A 1 6).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((2 : ℚ) * (0:ℚ)) + ((A 2 0).leading:ℚ) + ((2 : ℚ) * ((A 2 0).ROrder:ℚ)) + ((3 : ℚ) * ((A 2 0).count:ℚ)) + ((A 2 1).leading:ℚ) + ((2 : ℚ) * ((A 2 1).ROrder:ℚ)) + ((3 : ℚ) * ((A 2 1).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + ((A 2 2).leading:ℚ) + ((2 : ℚ) * ((A 2 2).ROrder:ℚ)) + ((3 : ℚ) * ((A 2 2).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + ((A 2 3).leading:ℚ) + ((2 : ℚ) * ((A 2 3).ROrder:ℚ)) + ((3 : ℚ) * ((A 2 3).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + ((A 2 4).leading:ℚ) + ((2 : ℚ) * ((A 2 4).ROrder:ℚ)) + ((3 : ℚ) * ((A 2 4).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + ((A 2 5).leading:ℚ) + ((2 : ℚ) * ((A 2 5).ROrder:ℚ)) + ((3 : ℚ) * ((A 2 5).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + ((A 2 6).leading:ℚ) + ((2 : ℚ) * ((A 2 6).ROrder:ℚ)) + ((3 : ℚ) * ((A 2 6).count:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)) + (0:ℚ) + ((2 : ℚ) * (0:ℚ)) + ((3 : ℚ) * (0:ℚ)))) := by
  have q0 := h0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  norm_num [nodeShift] at q0
  push_cast at q0
  have q1 := congrArg (fun x : ℤ => (x:ℚ)) h1
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q1
  norm_num [nodeShift] at q1
  push_cast at q1
  norm_num
  linarith only [q0,q1]

theorem shape51 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    (one : x 0=1)
    (coords : Coordinates51 x E A eDegree sourceDegree dDegree)
    (h0 : 2*(dDegree:ℚ)≤8*(eDegree:ℚ)+((sourceDegree:ℚ)-8*eDegree)/2+((∑ j,((E j).leading+2*(E j).ROrder)):ℤ)+((∑ k,∑ c,((A k c).leading+2*(A k c).ROrder+((k.val:ℤ)+1)*(A k c).count)):ℤ))
    (h1 : (∑ b,(E b).tau)+(∑ k,∑ c,(A k c).tau)=dDegree)
    : j0Physical.Holds x 51 := by
  apply semantic51 x one
  simp only [coords.part0.coord4,coords.part0.coord5,coords.part0.coord13,coords.part0.coord15,coords.part0.coord18,coords.part0.coord19,coords.part0.coord21,coords.part0.coord24,coords.part1.coord25,coords.part1.coord27,coords.part1.coord30,coords.part1.coord67,coords.part1.coord68,coords.part1.coord69,coords.part1.coord72,coords.part1.coord73,coords.part2.coord74,coords.part2.coord75,coords.part2.coord78,coords.part2.coord79,coords.part2.coord80,coords.part2.coord81,coords.part2.coord84,coords.part2.coord85,coords.part3.coord86,coords.part3.coord87,coords.part3.coord90,coords.part3.coord91,coords.part3.coord92,coords.part3.coord93,coords.part3.coord96,coords.part3.coord97,coords.part4.coord98,coords.part4.coord99,coords.part4.coord102,coords.part4.coord103,coords.part4.coord104,coords.part4.coord105,coords.part4.coord108,coords.part4.coord109,coords.part5.coord110,coords.part5.coord111,coords.part5.coord114,coords.part5.coord115,coords.part5.coord116,coords.part5.coord117,coords.part5.coord120,coords.part5.coord121,coords.part6.coord122,coords.part6.coord123,coords.part6.coord126,coords.part6.coord127,coords.part6.coord128,coords.part6.coord129,coords.part6.coord132,coords.part6.coord133,coords.part7.coord134,coords.part7.coord135,coords.part7.coord138,coords.part7.coord139,coords.part7.coord140,coords.part7.coord141,coords.part7.coord144,coords.part7.coord145,coords.part8.coord146,coords.part8.coord147,coords.part8.coord150,coords.part8.coord151,coords.part8.coord152,coords.part8.coord153,coords.part8.coord156,coords.part8.coord157,coords.part9.coord158,coords.part9.coord159,coords.part9.coord162,coords.part9.coord163,coords.part9.coord164,coords.part9.coord165,coords.part9.coord168,coords.part9.coord169,coords.part10.coord170,coords.part10.coord171,coords.part10.coord174,coords.part10.coord175,coords.part10.coord176,coords.part10.coord177,coords.part10.coord180,coords.part10.coord207,coords.part11.coord208,coords.part11.coord209,coords.part11.coord212,coords.part11.coord213,coords.part11.coord214,coords.part11.coord215,coords.part11.coord218,coords.part11.coord219,coords.part12.coord220,coords.part12.coord221,coords.part12.coord224,coords.part12.coord225,coords.part12.coord226,coords.part12.coord227,coords.part12.coord230,coords.part12.coord231,coords.part13.coord232,coords.part13.coord233,coords.part13.coord236,coords.part13.coord237,coords.part13.coord238,coords.part13.coord239,coords.part13.coord242,coords.part13.coord243,coords.part14.coord244,coords.part14.coord245,coords.part14.coord248,coords.part14.coord249,coords.part14.coord250,coords.part14.coord251,coords.part14.coord254,coords.part14.coord255,coords.part15.coord256,coords.part15.coord257,coords.part15.coord260,coords.part15.coord261,coords.part15.coord262,coords.part15.coord263,coords.part15.coord266,coords.part15.coord267,coords.part16.coord268,coords.part16.coord269,coords.part16.coord272,coords.part16.coord273,coords.part16.coord274,coords.part16.coord275,coords.part16.coord278,coords.part16.coord279,coords.part17.coord280,coords.part17.coord281,coords.part17.coord284,coords.part17.coord285,coords.part17.coord286,coords.part17.coord287,coords.part17.coord290,coords.part17.coord291,coords.part18.coord292,coords.part18.coord293,coords.part18.coord296,coords.part18.coord297,coords.part18.coord298,coords.part18.coord299,coords.part18.coord302,coords.part18.coord303,coords.part19.coord304,coords.part19.coord305,coords.part19.coord308,coords.part19.coord309,coords.part19.coord310,coords.part19.coord311,coords.part19.coord314,coords.part19.coord315,coords.part20.coord316,coords.part20.coord317,coords.part20.coord320,coords.part20.coord349,coords.part20.coord350,coords.part20.coord351,coords.part20.coord354,coords.part20.coord355,coords.part21.coord356,coords.part21.coord357,coords.part21.coord360,coords.part21.coord361,coords.part21.coord362,coords.part21.coord363,coords.part21.coord366,coords.part21.coord367,coords.part22.coord368,coords.part22.coord369,coords.part22.coord372,coords.part22.coord373,coords.part22.coord374,coords.part22.coord375,coords.part22.coord378,coords.part22.coord379,coords.part23.coord380,coords.part23.coord381,coords.part23.coord384,coords.part23.coord385,coords.part23.coord386,coords.part23.coord387,coords.part23.coord390,coords.part23.coord391,coords.part24.coord392,coords.part24.coord393,coords.part24.coord396,coords.part24.coord397,coords.part24.coord398,coords.part24.coord399,coords.part24.coord402,coords.part24.coord403,coords.part25.coord404,coords.part25.coord405,coords.part25.coord408,coords.part25.coord409,coords.part25.coord410,coords.part25.coord411,coords.part25.coord414,coords.part25.coord415,coords.part26.coord416,coords.part26.coord417,coords.part26.coord420,coords.part26.coord421,coords.part26.coord422,coords.part26.coord423,coords.part26.coord426,coords.part26.coord427,coords.part27.coord428,coords.part27.coord429,coords.part27.coord432,coords.part27.coord433,coords.part27.coord434,coords.part27.coord435,coords.part27.coord438,coords.part27.coord439,coords.part28.coord440,coords.part28.coord441,coords.part28.coord444,coords.part28.coord445,coords.part28.coord446,coords.part28.coord447,coords.part28.coord450,coords.part28.coord451,coords.part29.coord452,coords.part29.coord453,coords.part29.coord456,coords.part29.coord457,coords.part29.coord458,coords.part29.coord459,coords.part29.coord462]
  exact shapeArithmetic51 E A eDegree sourceDegree dDegree h0 h1

theorem packedShape51
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (dDegree : ℕ)
    (s4 : scalar 4 = (eDegree:ℚ))
    (s5 : scalar 5 = ((sourceDegree:ℚ)-8*eDegree))
    (h0 : 2*(dDegree:ℚ)≤8*(eDegree:ℚ)+((sourceDegree:ℚ)-8*eDegree)/2+((∑ j,((E j).leading+2*(E j).ROrder)):ℤ)+((∑ k,∑ c,((A k c).leading+2*(A k c).ROrder+((k.val:ℤ)+1)*(A k c).count)):ℤ))
    (h1 : (∑ b,(E b).tau)+(∑ k,∑ c,(A k c).tau)=dDegree)
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 51 := by
  refine shape51 (packJ0 E A pc nc table scalar) E A eDegree sourceDegree dDegree (packJ0_zero E A pc nc table scalar) ?_ h0 h1
  constructor
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 4 (by decide)).trans s4
    · exact (packJ0_scalar E A pc nc table scalar 5 (by decide)).trans s5
    · exact packJ0_exterior E A pc nc table scalar 13 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 15 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 18 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 19 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 21 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 24 (by decide)
  · constructor
    · exact packJ0_exterior E A pc nc table scalar 25 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 27 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 30 (by decide)
    · exact packJ0_node E A pc nc table scalar 67 (by decide)
    · exact packJ0_node E A pc nc table scalar 68 (by decide)
    · exact packJ0_node E A pc nc table scalar 69 (by decide)
    · exact packJ0_node E A pc nc table scalar 72 (by decide)
    · exact packJ0_node E A pc nc table scalar 73 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 74 (by decide)
    · exact packJ0_node E A pc nc table scalar 75 (by decide)
    · exact packJ0_node E A pc nc table scalar 78 (by decide)
    · exact packJ0_node E A pc nc table scalar 79 (by decide)
    · exact packJ0_node E A pc nc table scalar 80 (by decide)
    · exact packJ0_node E A pc nc table scalar 81 (by decide)
    · exact packJ0_node E A pc nc table scalar 84 (by decide)
    · exact packJ0_node E A pc nc table scalar 85 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 86 (by decide)
    · exact packJ0_node E A pc nc table scalar 87 (by decide)
    · exact packJ0_node E A pc nc table scalar 90 (by decide)
    · exact packJ0_node E A pc nc table scalar 91 (by decide)
    · exact packJ0_node E A pc nc table scalar 92 (by decide)
    · exact packJ0_node E A pc nc table scalar 93 (by decide)
    · exact packJ0_node E A pc nc table scalar 96 (by decide)
    · exact packJ0_node E A pc nc table scalar 97 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 98 (by decide)
    · exact packJ0_node E A pc nc table scalar 99 (by decide)
    · exact packJ0_node E A pc nc table scalar 102 (by decide)
    · exact packJ0_node E A pc nc table scalar 103 (by decide)
    · exact packJ0_node E A pc nc table scalar 104 (by decide)
    · exact packJ0_node E A pc nc table scalar 105 (by decide)
    · exact packJ0_node E A pc nc table scalar 108 (by decide)
    · exact packJ0_node E A pc nc table scalar 109 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 110 (by decide)
    · exact packJ0_node E A pc nc table scalar 111 (by decide)
    · exact packJ0_node E A pc nc table scalar 114 (by decide)
    · exact packJ0_node E A pc nc table scalar 115 (by decide)
    · exact packJ0_node E A pc nc table scalar 116 (by decide)
    · exact packJ0_node E A pc nc table scalar 117 (by decide)
    · exact packJ0_node E A pc nc table scalar 120 (by decide)
    · exact packJ0_node E A pc nc table scalar 121 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 122 (by decide)
    · exact packJ0_node E A pc nc table scalar 123 (by decide)
    · exact packJ0_node E A pc nc table scalar 126 (by decide)
    · exact packJ0_node E A pc nc table scalar 127 (by decide)
    · exact packJ0_node E A pc nc table scalar 128 (by decide)
    · exact packJ0_node E A pc nc table scalar 129 (by decide)
    · exact packJ0_node E A pc nc table scalar 132 (by decide)
    · exact packJ0_node E A pc nc table scalar 133 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 134 (by decide)
    · exact packJ0_node E A pc nc table scalar 135 (by decide)
    · exact packJ0_node E A pc nc table scalar 138 (by decide)
    · exact packJ0_node E A pc nc table scalar 139 (by decide)
    · exact packJ0_node E A pc nc table scalar 140 (by decide)
    · exact packJ0_node E A pc nc table scalar 141 (by decide)
    · exact packJ0_node E A pc nc table scalar 144 (by decide)
    · exact packJ0_node E A pc nc table scalar 145 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 146 (by decide)
    · exact packJ0_node E A pc nc table scalar 147 (by decide)
    · exact packJ0_node E A pc nc table scalar 150 (by decide)
    · exact packJ0_node E A pc nc table scalar 151 (by decide)
    · exact packJ0_node E A pc nc table scalar 152 (by decide)
    · exact packJ0_node E A pc nc table scalar 153 (by decide)
    · exact packJ0_node E A pc nc table scalar 156 (by decide)
    · exact packJ0_node E A pc nc table scalar 157 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 158 (by decide)
    · exact packJ0_node E A pc nc table scalar 159 (by decide)
    · exact packJ0_node E A pc nc table scalar 162 (by decide)
    · exact packJ0_node E A pc nc table scalar 163 (by decide)
    · exact packJ0_node E A pc nc table scalar 164 (by decide)
    · exact packJ0_node E A pc nc table scalar 165 (by decide)
    · exact packJ0_node E A pc nc table scalar 168 (by decide)
    · exact packJ0_node E A pc nc table scalar 169 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 170 (by decide)
    · exact packJ0_node E A pc nc table scalar 171 (by decide)
    · exact packJ0_node E A pc nc table scalar 174 (by decide)
    · exact packJ0_node E A pc nc table scalar 175 (by decide)
    · exact packJ0_node E A pc nc table scalar 176 (by decide)
    · exact packJ0_node E A pc nc table scalar 177 (by decide)
    · exact packJ0_node E A pc nc table scalar 180 (by decide)
    · exact packJ0_node E A pc nc table scalar 207 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 208 (by decide)
    · exact packJ0_node E A pc nc table scalar 209 (by decide)
    · exact packJ0_node E A pc nc table scalar 212 (by decide)
    · exact packJ0_node E A pc nc table scalar 213 (by decide)
    · exact packJ0_node E A pc nc table scalar 214 (by decide)
    · exact packJ0_node E A pc nc table scalar 215 (by decide)
    · exact packJ0_node E A pc nc table scalar 218 (by decide)
    · exact packJ0_node E A pc nc table scalar 219 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 220 (by decide)
    · exact packJ0_node E A pc nc table scalar 221 (by decide)
    · exact packJ0_node E A pc nc table scalar 224 (by decide)
    · exact packJ0_node E A pc nc table scalar 225 (by decide)
    · exact packJ0_node E A pc nc table scalar 226 (by decide)
    · exact packJ0_node E A pc nc table scalar 227 (by decide)
    · exact packJ0_node E A pc nc table scalar 230 (by decide)
    · exact packJ0_node E A pc nc table scalar 231 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 232 (by decide)
    · exact packJ0_node E A pc nc table scalar 233 (by decide)
    · exact packJ0_node E A pc nc table scalar 236 (by decide)
    · exact packJ0_node E A pc nc table scalar 237 (by decide)
    · exact packJ0_node E A pc nc table scalar 238 (by decide)
    · exact packJ0_node E A pc nc table scalar 239 (by decide)
    · exact packJ0_node E A pc nc table scalar 242 (by decide)
    · exact packJ0_node E A pc nc table scalar 243 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 244 (by decide)
    · exact packJ0_node E A pc nc table scalar 245 (by decide)
    · exact packJ0_node E A pc nc table scalar 248 (by decide)
    · exact packJ0_node E A pc nc table scalar 249 (by decide)
    · exact packJ0_node E A pc nc table scalar 250 (by decide)
    · exact packJ0_node E A pc nc table scalar 251 (by decide)
    · exact packJ0_node E A pc nc table scalar 254 (by decide)
    · exact packJ0_node E A pc nc table scalar 255 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 256 (by decide)
    · exact packJ0_node E A pc nc table scalar 257 (by decide)
    · exact packJ0_node E A pc nc table scalar 260 (by decide)
    · exact packJ0_node E A pc nc table scalar 261 (by decide)
    · exact packJ0_node E A pc nc table scalar 262 (by decide)
    · exact packJ0_node E A pc nc table scalar 263 (by decide)
    · exact packJ0_node E A pc nc table scalar 266 (by decide)
    · exact packJ0_node E A pc nc table scalar 267 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 268 (by decide)
    · exact packJ0_node E A pc nc table scalar 269 (by decide)
    · exact packJ0_node E A pc nc table scalar 272 (by decide)
    · exact packJ0_node E A pc nc table scalar 273 (by decide)
    · exact packJ0_node E A pc nc table scalar 274 (by decide)
    · exact packJ0_node E A pc nc table scalar 275 (by decide)
    · exact packJ0_node E A pc nc table scalar 278 (by decide)
    · exact packJ0_node E A pc nc table scalar 279 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 280 (by decide)
    · exact packJ0_node E A pc nc table scalar 281 (by decide)
    · exact packJ0_node E A pc nc table scalar 284 (by decide)
    · exact packJ0_node E A pc nc table scalar 285 (by decide)
    · exact packJ0_node E A pc nc table scalar 286 (by decide)
    · exact packJ0_node E A pc nc table scalar 287 (by decide)
    · exact packJ0_node E A pc nc table scalar 290 (by decide)
    · exact packJ0_node E A pc nc table scalar 291 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 292 (by decide)
    · exact packJ0_node E A pc nc table scalar 293 (by decide)
    · exact packJ0_node E A pc nc table scalar 296 (by decide)
    · exact packJ0_node E A pc nc table scalar 297 (by decide)
    · exact packJ0_node E A pc nc table scalar 298 (by decide)
    · exact packJ0_node E A pc nc table scalar 299 (by decide)
    · exact packJ0_node E A pc nc table scalar 302 (by decide)
    · exact packJ0_node E A pc nc table scalar 303 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 304 (by decide)
    · exact packJ0_node E A pc nc table scalar 305 (by decide)
    · exact packJ0_node E A pc nc table scalar 308 (by decide)
    · exact packJ0_node E A pc nc table scalar 309 (by decide)
    · exact packJ0_node E A pc nc table scalar 310 (by decide)
    · exact packJ0_node E A pc nc table scalar 311 (by decide)
    · exact packJ0_node E A pc nc table scalar 314 (by decide)
    · exact packJ0_node E A pc nc table scalar 315 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 316 (by decide)
    · exact packJ0_node E A pc nc table scalar 317 (by decide)
    · exact packJ0_node E A pc nc table scalar 320 (by decide)
    · exact packJ0_node E A pc nc table scalar 349 (by decide)
    · exact packJ0_node E A pc nc table scalar 350 (by decide)
    · exact packJ0_node E A pc nc table scalar 351 (by decide)
    · exact packJ0_node E A pc nc table scalar 354 (by decide)
    · exact packJ0_node E A pc nc table scalar 355 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 356 (by decide)
    · exact packJ0_node E A pc nc table scalar 357 (by decide)
    · exact packJ0_node E A pc nc table scalar 360 (by decide)
    · exact packJ0_node E A pc nc table scalar 361 (by decide)
    · exact packJ0_node E A pc nc table scalar 362 (by decide)
    · exact packJ0_node E A pc nc table scalar 363 (by decide)
    · exact packJ0_node E A pc nc table scalar 366 (by decide)
    · exact packJ0_node E A pc nc table scalar 367 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 368 (by decide)
    · exact packJ0_node E A pc nc table scalar 369 (by decide)
    · exact packJ0_node E A pc nc table scalar 372 (by decide)
    · exact packJ0_node E A pc nc table scalar 373 (by decide)
    · exact packJ0_node E A pc nc table scalar 374 (by decide)
    · exact packJ0_node E A pc nc table scalar 375 (by decide)
    · exact packJ0_node E A pc nc table scalar 378 (by decide)
    · exact packJ0_node E A pc nc table scalar 379 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 380 (by decide)
    · exact packJ0_node E A pc nc table scalar 381 (by decide)
    · exact packJ0_node E A pc nc table scalar 384 (by decide)
    · exact packJ0_node E A pc nc table scalar 385 (by decide)
    · exact packJ0_node E A pc nc table scalar 386 (by decide)
    · exact packJ0_node E A pc nc table scalar 387 (by decide)
    · exact packJ0_node E A pc nc table scalar 390 (by decide)
    · exact packJ0_node E A pc nc table scalar 391 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 392 (by decide)
    · exact packJ0_node E A pc nc table scalar 393 (by decide)
    · exact packJ0_node E A pc nc table scalar 396 (by decide)
    · exact packJ0_node E A pc nc table scalar 397 (by decide)
    · exact packJ0_node E A pc nc table scalar 398 (by decide)
    · exact packJ0_node E A pc nc table scalar 399 (by decide)
    · exact packJ0_node E A pc nc table scalar 402 (by decide)
    · exact packJ0_node E A pc nc table scalar 403 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 404 (by decide)
    · exact packJ0_node E A pc nc table scalar 405 (by decide)
    · exact packJ0_node E A pc nc table scalar 408 (by decide)
    · exact packJ0_node E A pc nc table scalar 409 (by decide)
    · exact packJ0_node E A pc nc table scalar 410 (by decide)
    · exact packJ0_node E A pc nc table scalar 411 (by decide)
    · exact packJ0_node E A pc nc table scalar 414 (by decide)
    · exact packJ0_node E A pc nc table scalar 415 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 416 (by decide)
    · exact packJ0_node E A pc nc table scalar 417 (by decide)
    · exact packJ0_node E A pc nc table scalar 420 (by decide)
    · exact packJ0_node E A pc nc table scalar 421 (by decide)
    · exact packJ0_node E A pc nc table scalar 422 (by decide)
    · exact packJ0_node E A pc nc table scalar 423 (by decide)
    · exact packJ0_node E A pc nc table scalar 426 (by decide)
    · exact packJ0_node E A pc nc table scalar 427 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 428 (by decide)
    · exact packJ0_node E A pc nc table scalar 429 (by decide)
    · exact packJ0_node E A pc nc table scalar 432 (by decide)
    · exact packJ0_node E A pc nc table scalar 433 (by decide)
    · exact packJ0_node E A pc nc table scalar 434 (by decide)
    · exact packJ0_node E A pc nc table scalar 435 (by decide)
    · exact packJ0_node E A pc nc table scalar 438 (by decide)
    · exact packJ0_node E A pc nc table scalar 439 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 440 (by decide)
    · exact packJ0_node E A pc nc table scalar 441 (by decide)
    · exact packJ0_node E A pc nc table scalar 444 (by decide)
    · exact packJ0_node E A pc nc table scalar 445 (by decide)
    · exact packJ0_node E A pc nc table scalar 446 (by decide)
    · exact packJ0_node E A pc nc table scalar 447 (by decide)
    · exact packJ0_node E A pc nc table scalar 450 (by decide)
    · exact packJ0_node E A pc nc table scalar 451 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 452 (by decide)
    · exact packJ0_node E A pc nc table scalar 453 (by decide)
    · exact packJ0_node E A pc nc table scalar 456 (by decide)
    · exact packJ0_node E A pc nc table scalar 457 (by decide)
    · exact packJ0_node E A pc nc table scalar 458 (by decide)
    · exact packJ0_node E A pc nc table scalar 459 (by decide)
    · exact packJ0_node E A pc nc table scalar 462 (by decide)

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow51 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 51 := by
  rw [B.assignment_packed]
  refine packedShape51 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates data.e.natDegree data.source.natDegree data.d.natDegree  ?_  ?_ (root_theta_sums data B.inputs B.cap diff B.exterior B.node) (root_totals_exact data B.exterior B.node).1
  · rfl
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart6

-- merged module BetaKernelJ0ActualGlobalPart7
section Merged_BetaKernelJ0ActualGlobalPart7
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic88 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 349) + (x 355) + (x 361) + (x 367) + (x 373) + (x 379) + (x 385) + (x 391) + (x 397) + (x 403) + (x 409) + (x 415) + (x 421) + (x 427) + (x 433) + (x 439) + (x 445) + (x 451) + (x 457) + (x 463) + (x 464) + (x 465) + (x 466) + (x 467) + (x 468) + (x 469) + (x 470) + (x 471) + (x 472) + (x 473) + (x 474) + (x 475) + (x 476) + (x 477) + (x 478) + (x 479) + (x 480) + (x 481) + (x 482) + (x 483) + (x 484) + (x 488)) ≤ (x 489))) :
    j0Physical.Holds x 88 := by
  change r88.Holds x
  norm_num [r88,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates88Part0 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    : Prop where
  coord349 : x 349 = ((A 2 0).count:ℚ)
  coord355 : x 355 = ((A 2 1).count:ℚ)
  coord361 : x 361 = (0:ℚ)
  coord367 : x 367 = (0:ℚ)
  coord373 : x 373 = ((A 2 2).count:ℚ)
  coord379 : x 379 = (0:ℚ)
  coord385 : x 385 = (0:ℚ)
  coord391 : x 391 = ((A 2 3).count:ℚ)

structure Coordinates88Part1 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    : Prop where
  coord397 : x 397 = (0:ℚ)
  coord403 : x 403 = (0:ℚ)
  coord409 : x 409 = ((A 2 4).count:ℚ)
  coord415 : x 415 = (0:ℚ)
  coord421 : x 421 = (0:ℚ)
  coord427 : x 427 = ((A 2 5).count:ℚ)
  coord433 : x 433 = (0:ℚ)
  coord439 : x 439 = (0:ℚ)

structure Coordinates88Part2 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    : Prop where
  coord445 : x 445 = ((A 2 6).count:ℚ)
  coord451 : x 451 = (0:ℚ)
  coord457 : x 457 = (0:ℚ)
  coord463 : x 463 = (nc (nodePaletteIndex 45):ℚ)
  coord464 : x 464 = (nc (nodePaletteIndex 46):ℚ)
  coord465 : x 465 = (nc (nodePaletteIndex 47):ℚ)
  coord466 : x 466 = (nc (nodePaletteIndex 48):ℚ)
  coord467 : x 467 = (nc (nodePaletteIndex 49):ℚ)

structure Coordinates88Part3 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    : Prop where
  coord468 : x 468 = (nc (nodePaletteIndex 50):ℚ)
  coord469 : x 469 = (nc (nodePaletteIndex 51):ℚ)
  coord470 : x 470 = (nc (nodePaletteIndex 52):ℚ)
  coord471 : x 471 = (nc (nodePaletteIndex 53):ℚ)
  coord472 : x 472 = (nc (nodePaletteIndex 54):ℚ)
  coord473 : x 473 = (nc (nodePaletteIndex 55):ℚ)
  coord474 : x 474 = (nc (nodePaletteIndex 56):ℚ)
  coord475 : x 475 = (nc (nodePaletteIndex 57):ℚ)

structure Coordinates88Part4 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    : Prop where
  coord476 : x 476 = (nc (nodePaletteIndex 58):ℚ)
  coord477 : x 477 = (nc (nodePaletteIndex 59):ℚ)
  coord478 : x 478 = (nc (nodePaletteIndex 60):ℚ)
  coord479 : x 479 = (nc (nodePaletteIndex 61):ℚ)
  coord480 : x 480 = (nc (nodePaletteIndex 62):ℚ)
  coord481 : x 481 = (nc (nodePaletteIndex 63):ℚ)
  coord482 : x 482 = (nc (nodePaletteIndex 64):ℚ)
  coord483 : x 483 = (nc (nodePaletteIndex 65):ℚ)

structure Coordinates88Part5 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    : Prop where
  coord484 : x 484 = ((nodeBig 2).count:ℚ)
  coord488 : x 488 = (0:ℚ)
  coord489 : x 489 = (n0:ℚ)

structure Coordinates88 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    : Prop where
  part0 : Coordinates88Part0 x A nc nodeBig n0
  part1 : Coordinates88Part1 x A nc nodeBig n0
  part2 : Coordinates88Part2 x A nc nodeBig n0
  part3 : Coordinates88Part3 x A nc nodeBig n0
  part4 : Coordinates88Part4 x A nc nodeBig n0
  part5 : Coordinates88Part5 x A nc nodeBig n0

theorem shapeArithmetic88
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (h0 : (∑ c,(A 2 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 2 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 2).count≤n0)
    : ((((A 2 0).count:ℚ) + ((A 2 1).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 2).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 3).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 4).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 5).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 6).count:ℚ) + (0:ℚ) + (0:ℚ) + (nc (nodePaletteIndex 45):ℚ) + (nc (nodePaletteIndex 46):ℚ) + (nc (nodePaletteIndex 47):ℚ) + (nc (nodePaletteIndex 48):ℚ) + (nc (nodePaletteIndex 49):ℚ) + (nc (nodePaletteIndex 50):ℚ) + (nc (nodePaletteIndex 51):ℚ) + (nc (nodePaletteIndex 52):ℚ) + (nc (nodePaletteIndex 53):ℚ) + (nc (nodePaletteIndex 54):ℚ) + (nc (nodePaletteIndex 55):ℚ) + (nc (nodePaletteIndex 56):ℚ) + (nc (nodePaletteIndex 57):ℚ) + (nc (nodePaletteIndex 58):ℚ) + (nc (nodePaletteIndex 59):ℚ) + (nc (nodePaletteIndex 60):ℚ) + (nc (nodePaletteIndex 61):ℚ) + (nc (nodePaletteIndex 62):ℚ) + (nc (nodePaletteIndex 63):ℚ) + (nc (nodePaletteIndex 64):ℚ) + (nc (nodePaletteIndex 65):ℚ) + ((nodeBig 2).count:ℚ) + (0:ℚ)) ≤ (n0:ℚ)) := by
  have q0 := (Int.cast_le (R:=ℚ)).2 h0
  try rw [sum_nodePalette] at q0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  simp only [j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at q0
  norm_num [nodeShift,nodeKindOfIndex] at q0
  push_cast at q0
  norm_num
  linarith only [q0]

theorem shape88 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (one : x 0=1)
    (coords : Coordinates88 x A nc nodeBig n0)
    (h0 : (∑ c,(A 2 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 2 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 2).count≤n0)
    : j0Physical.Holds x 88 := by
  apply semantic88 x one
  simp only [coords.part0.coord349,coords.part0.coord355,coords.part0.coord361,coords.part0.coord367,coords.part0.coord373,coords.part0.coord379,coords.part0.coord385,coords.part0.coord391,coords.part1.coord397,coords.part1.coord403,coords.part1.coord409,coords.part1.coord415,coords.part1.coord421,coords.part1.coord427,coords.part1.coord433,coords.part1.coord439,coords.part2.coord445,coords.part2.coord451,coords.part2.coord457,coords.part2.coord463,coords.part2.coord464,coords.part2.coord465,coords.part2.coord466,coords.part2.coord467,coords.part3.coord468,coords.part3.coord469,coords.part3.coord470,coords.part3.coord471,coords.part3.coord472,coords.part3.coord473,coords.part3.coord474,coords.part3.coord475,coords.part4.coord476,coords.part4.coord477,coords.part4.coord478,coords.part4.coord479,coords.part4.coord480,coords.part4.coord481,coords.part4.coord482,coords.part4.coord483,coords.part5.coord484,coords.part5.coord488,coords.part5.coord489]
  exact shapeArithmetic88 A nc nodeBig n0 h0

theorem packedShape88
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (s484 : scalar 484 = ((nodeBig 2).count:ℚ))
    (s488 : scalar 488 = (0:ℚ))
    (s489 : scalar 489 = (n0:ℚ))
    (h0 : (∑ c,(A 2 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 2 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 2).count≤n0)
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 88 := by
  refine shape88 (packJ0 E A pc nc table scalar) A nc nodeBig n0 (packJ0_zero E A pc nc table scalar) ?_ h0
  constructor
  · constructor
    · exact packJ0_node E A pc nc table scalar 349 (by decide)
    · exact packJ0_node E A pc nc table scalar 355 (by decide)
    · exact packJ0_node E A pc nc table scalar 361 (by decide)
    · exact packJ0_node E A pc nc table scalar 367 (by decide)
    · exact packJ0_node E A pc nc table scalar 373 (by decide)
    · exact packJ0_node E A pc nc table scalar 379 (by decide)
    · exact packJ0_node E A pc nc table scalar 385 (by decide)
    · exact packJ0_node E A pc nc table scalar 391 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 397 (by decide)
    · exact packJ0_node E A pc nc table scalar 403 (by decide)
    · exact packJ0_node E A pc nc table scalar 409 (by decide)
    · exact packJ0_node E A pc nc table scalar 415 (by decide)
    · exact packJ0_node E A pc nc table scalar 421 (by decide)
    · exact packJ0_node E A pc nc table scalar 427 (by decide)
    · exact packJ0_node E A pc nc table scalar 433 (by decide)
    · exact packJ0_node E A pc nc table scalar 439 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 445 (by decide)
    · exact packJ0_node E A pc nc table scalar 451 (by decide)
    · exact packJ0_node E A pc nc table scalar 457 (by decide)
    · exact packJ0_pole E A pc nc table scalar 77
    · exact packJ0_pole E A pc nc table scalar 78
    · exact packJ0_pole E A pc nc table scalar 79
    · exact packJ0_pole E A pc nc table scalar 80
    · exact packJ0_pole E A pc nc table scalar 81
  · constructor
    · exact packJ0_pole E A pc nc table scalar 82
    · exact packJ0_pole E A pc nc table scalar 83
    · exact packJ0_pole E A pc nc table scalar 84
    · exact packJ0_pole E A pc nc table scalar 85
    · exact packJ0_pole E A pc nc table scalar 86
    · exact packJ0_pole E A pc nc table scalar 87
    · exact packJ0_pole E A pc nc table scalar 88
    · exact packJ0_pole E A pc nc table scalar 89
  · constructor
    · exact packJ0_pole E A pc nc table scalar 90
    · exact packJ0_pole E A pc nc table scalar 91
    · exact packJ0_pole E A pc nc table scalar 92
    · exact packJ0_pole E A pc nc table scalar 93
    · exact packJ0_pole E A pc nc table scalar 94
    · exact packJ0_pole E A pc nc table scalar 95
    · exact packJ0_pole E A pc nc table scalar 96
    · exact packJ0_pole E A pc nc table scalar 97
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 484 (by decide)).trans s484
    · exact (packJ0_scalar E A pc nc table scalar 488 (by decide)).trans s488
    · exact (packJ0_scalar E A pc nc table scalar 489 (by decide)).trans s489

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow88 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 88 := by
  have bound2 : ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=2).card=D.n0 := by
    unfold KerD45Data.n0
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold nodeKindIndex; split_ifs <;> first | decide | omega
  have count2 := original_count_total data B.node B.nodeSmall 2
  rw [bound2] at count2
  rw [B.assignment_packed]
  refine packedShape88 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates (nodeBigTotals data) D.n0  ?_  ?_  ?_ count2
  · rfl
  · rfl
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart7

-- merged module BetaKernelJ0ActualGlobalPart8
section Merged_BetaKernelJ0ActualGlobalPart8
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic89 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 207) + (x 213) + (x 219) + (x 225) + (x 231) + (x 237) + (x 243) + (x 249) + (x 255) + (x 261) + (x 267) + (x 273) + (x 279) + (x 285) + (x 291) + (x 297) + (x 303) + (x 309) + (x 315) + (x 321) + (x 322) + (x 323) + (x 324) + (x 325) + (x 326) + (x 327) + (x 328) + (x 329) + (x 330) + (x 331) + (x 332) + (x 333) + (x 334) + (x 335) + (x 336) + (x 337) + (x 338) + (x 339) + (x 340) + (x 341) + (x 342) + (x 343) + (x 344) + (x 348) + (x 349) + (x 355) + (x 361) + (x 367) + (x 373) + (x 379) + (x 385) + (x 391) + (x 397) + (x 403) + (x 409) + (x 415) + (x 421) + (x 427) + (x 433) + (x 439) + (x 445) + (x 451) + (x 457) + (x 463) + (x 464) + (x 465) + (x 466) + (x 467) + (x 468) + (x 469) + (x 470) + (x 471) + (x 472) + (x 473) + (x 474) + (x 475) + (x 476) + (x 477) + (x 478) + (x 479) + (x 480) + (x 481) + (x 482) + (x 483) + (x 484) + (x 488)) ≤ (x 10))) :
    j0Physical.Holds x 89 := by
  change r89.Holds x
  norm_num [r89,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates89Part0 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord10 : x 10 = ((n0:ℚ)+n1)
  coord207 : x 207 = ((A 1 0).count:ℚ)
  coord213 : x 213 = ((A 1 1).count:ℚ)
  coord219 : x 219 = (0:ℚ)
  coord225 : x 225 = (0:ℚ)
  coord231 : x 231 = ((A 1 2).count:ℚ)
  coord237 : x 237 = (0:ℚ)
  coord243 : x 243 = (0:ℚ)

structure Coordinates89Part1 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord249 : x 249 = ((A 1 3).count:ℚ)
  coord255 : x 255 = (0:ℚ)
  coord261 : x 261 = (0:ℚ)
  coord267 : x 267 = ((A 1 4).count:ℚ)
  coord273 : x 273 = (0:ℚ)
  coord279 : x 279 = (0:ℚ)
  coord285 : x 285 = ((A 1 5).count:ℚ)
  coord291 : x 291 = (0:ℚ)

structure Coordinates89Part2 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord297 : x 297 = (0:ℚ)
  coord303 : x 303 = ((A 1 6).count:ℚ)
  coord309 : x 309 = (0:ℚ)
  coord315 : x 315 = (0:ℚ)
  coord321 : x 321 = (nc (nodePaletteIndex 22):ℚ)
  coord322 : x 322 = (nc (nodePaletteIndex 23):ℚ)
  coord323 : x 323 = (nc (nodePaletteIndex 24):ℚ)
  coord324 : x 324 = (nc (nodePaletteIndex 25):ℚ)

structure Coordinates89Part3 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord325 : x 325 = (nc (nodePaletteIndex 26):ℚ)
  coord326 : x 326 = (nc (nodePaletteIndex 27):ℚ)
  coord327 : x 327 = (nc (nodePaletteIndex 28):ℚ)
  coord328 : x 328 = (nc (nodePaletteIndex 29):ℚ)
  coord329 : x 329 = (nc (nodePaletteIndex 30):ℚ)
  coord330 : x 330 = (nc (nodePaletteIndex 31):ℚ)
  coord331 : x 331 = (nc (nodePaletteIndex 32):ℚ)
  coord332 : x 332 = (nc (nodePaletteIndex 33):ℚ)

structure Coordinates89Part4 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord333 : x 333 = (nc (nodePaletteIndex 34):ℚ)
  coord334 : x 334 = (nc (nodePaletteIndex 35):ℚ)
  coord335 : x 335 = (nc (nodePaletteIndex 36):ℚ)
  coord336 : x 336 = (nc (nodePaletteIndex 37):ℚ)
  coord337 : x 337 = (nc (nodePaletteIndex 38):ℚ)
  coord338 : x 338 = (nc (nodePaletteIndex 39):ℚ)
  coord339 : x 339 = (nc (nodePaletteIndex 40):ℚ)
  coord340 : x 340 = (nc (nodePaletteIndex 41):ℚ)

structure Coordinates89Part5 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord341 : x 341 = (nc (nodePaletteIndex 42):ℚ)
  coord342 : x 342 = (nc (nodePaletteIndex 43):ℚ)
  coord343 : x 343 = (nc (nodePaletteIndex 44):ℚ)
  coord344 : x 344 = ((nodeBig 1).count:ℚ)
  coord348 : x 348 = (0:ℚ)
  coord349 : x 349 = ((A 2 0).count:ℚ)
  coord355 : x 355 = ((A 2 1).count:ℚ)
  coord361 : x 361 = (0:ℚ)

structure Coordinates89Part6 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord367 : x 367 = (0:ℚ)
  coord373 : x 373 = ((A 2 2).count:ℚ)
  coord379 : x 379 = (0:ℚ)
  coord385 : x 385 = (0:ℚ)
  coord391 : x 391 = ((A 2 3).count:ℚ)
  coord397 : x 397 = (0:ℚ)
  coord403 : x 403 = (0:ℚ)
  coord409 : x 409 = ((A 2 4).count:ℚ)

structure Coordinates89Part7 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord415 : x 415 = (0:ℚ)
  coord421 : x 421 = (0:ℚ)
  coord427 : x 427 = ((A 2 5).count:ℚ)
  coord433 : x 433 = (0:ℚ)
  coord439 : x 439 = (0:ℚ)
  coord445 : x 445 = ((A 2 6).count:ℚ)
  coord451 : x 451 = (0:ℚ)
  coord457 : x 457 = (0:ℚ)

structure Coordinates89Part8 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord463 : x 463 = (nc (nodePaletteIndex 45):ℚ)
  coord464 : x 464 = (nc (nodePaletteIndex 46):ℚ)
  coord465 : x 465 = (nc (nodePaletteIndex 47):ℚ)
  coord466 : x 466 = (nc (nodePaletteIndex 48):ℚ)
  coord467 : x 467 = (nc (nodePaletteIndex 49):ℚ)
  coord468 : x 468 = (nc (nodePaletteIndex 50):ℚ)
  coord469 : x 469 = (nc (nodePaletteIndex 51):ℚ)
  coord470 : x 470 = (nc (nodePaletteIndex 52):ℚ)

structure Coordinates89Part9 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord471 : x 471 = (nc (nodePaletteIndex 53):ℚ)
  coord472 : x 472 = (nc (nodePaletteIndex 54):ℚ)
  coord473 : x 473 = (nc (nodePaletteIndex 55):ℚ)
  coord474 : x 474 = (nc (nodePaletteIndex 56):ℚ)
  coord475 : x 475 = (nc (nodePaletteIndex 57):ℚ)
  coord476 : x 476 = (nc (nodePaletteIndex 58):ℚ)
  coord477 : x 477 = (nc (nodePaletteIndex 59):ℚ)
  coord478 : x 478 = (nc (nodePaletteIndex 60):ℚ)

structure Coordinates89Part10 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  coord479 : x 479 = (nc (nodePaletteIndex 61):ℚ)
  coord480 : x 480 = (nc (nodePaletteIndex 62):ℚ)
  coord481 : x 481 = (nc (nodePaletteIndex 63):ℚ)
  coord482 : x 482 = (nc (nodePaletteIndex 64):ℚ)
  coord483 : x 483 = (nc (nodePaletteIndex 65):ℚ)
  coord484 : x 484 = ((nodeBig 2).count:ℚ)
  coord488 : x 488 = (0:ℚ)

structure Coordinates89 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    : Prop where
  part0 : Coordinates89Part0 x A nc nodeBig n0 n1
  part1 : Coordinates89Part1 x A nc nodeBig n0 n1
  part2 : Coordinates89Part2 x A nc nodeBig n0 n1
  part3 : Coordinates89Part3 x A nc nodeBig n0 n1
  part4 : Coordinates89Part4 x A nc nodeBig n0 n1
  part5 : Coordinates89Part5 x A nc nodeBig n0 n1
  part6 : Coordinates89Part6 x A nc nodeBig n0 n1
  part7 : Coordinates89Part7 x A nc nodeBig n0 n1
  part8 : Coordinates89Part8 x A nc nodeBig n0 n1
  part9 : Coordinates89Part9 x A nc nodeBig n0 n1
  part10 : Coordinates89Part10 x A nc nodeBig n0 n1

theorem shapeArithmetic89
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    (h0 : (∑ c,(A 1 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 1 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 1).count≤n1)
    (h1 : (∑ c,(A 2 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 2 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 2).count≤n0)
    : ((((A 1 0).count:ℚ) + ((A 1 1).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 2).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 3).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 4).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 5).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 6).count:ℚ) + (0:ℚ) + (0:ℚ) + (nc (nodePaletteIndex 22):ℚ) + (nc (nodePaletteIndex 23):ℚ) + (nc (nodePaletteIndex 24):ℚ) + (nc (nodePaletteIndex 25):ℚ) + (nc (nodePaletteIndex 26):ℚ) + (nc (nodePaletteIndex 27):ℚ) + (nc (nodePaletteIndex 28):ℚ) + (nc (nodePaletteIndex 29):ℚ) + (nc (nodePaletteIndex 30):ℚ) + (nc (nodePaletteIndex 31):ℚ) + (nc (nodePaletteIndex 32):ℚ) + (nc (nodePaletteIndex 33):ℚ) + (nc (nodePaletteIndex 34):ℚ) + (nc (nodePaletteIndex 35):ℚ) + (nc (nodePaletteIndex 36):ℚ) + (nc (nodePaletteIndex 37):ℚ) + (nc (nodePaletteIndex 38):ℚ) + (nc (nodePaletteIndex 39):ℚ) + (nc (nodePaletteIndex 40):ℚ) + (nc (nodePaletteIndex 41):ℚ) + (nc (nodePaletteIndex 42):ℚ) + (nc (nodePaletteIndex 43):ℚ) + (nc (nodePaletteIndex 44):ℚ) + ((nodeBig 1).count:ℚ) + (0:ℚ) + ((A 2 0).count:ℚ) + ((A 2 1).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 2).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 3).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 4).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 5).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 6).count:ℚ) + (0:ℚ) + (0:ℚ) + (nc (nodePaletteIndex 45):ℚ) + (nc (nodePaletteIndex 46):ℚ) + (nc (nodePaletteIndex 47):ℚ) + (nc (nodePaletteIndex 48):ℚ) + (nc (nodePaletteIndex 49):ℚ) + (nc (nodePaletteIndex 50):ℚ) + (nc (nodePaletteIndex 51):ℚ) + (nc (nodePaletteIndex 52):ℚ) + (nc (nodePaletteIndex 53):ℚ) + (nc (nodePaletteIndex 54):ℚ) + (nc (nodePaletteIndex 55):ℚ) + (nc (nodePaletteIndex 56):ℚ) + (nc (nodePaletteIndex 57):ℚ) + (nc (nodePaletteIndex 58):ℚ) + (nc (nodePaletteIndex 59):ℚ) + (nc (nodePaletteIndex 60):ℚ) + (nc (nodePaletteIndex 61):ℚ) + (nc (nodePaletteIndex 62):ℚ) + (nc (nodePaletteIndex 63):ℚ) + (nc (nodePaletteIndex 64):ℚ) + (nc (nodePaletteIndex 65):ℚ) + ((nodeBig 2).count:ℚ) + (0:ℚ)) ≤ ((n0:ℚ)+n1)) := by
  have q0 := (Int.cast_le (R:=ℚ)).2 h0
  try rw [sum_nodePalette] at q0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  simp only [j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at q0
  norm_num [nodeShift,nodeKindOfIndex] at q0
  push_cast at q0
  have q1 := (Int.cast_le (R:=ℚ)).2 h1
  try rw [sum_nodePalette] at q1
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q1
  simp only [j0PaletteKind32,j0PaletteKind33,j0PaletteKind34,j0PaletteKind35,j0PaletteKind36,j0PaletteKind37,j0PaletteKind38,j0PaletteKind39,j0PaletteKind40,j0PaletteKind41,j0PaletteKind42,j0PaletteKind43,j0PaletteKind44,j0PaletteKind45,j0PaletteKind46,j0PaletteKind47,j0PaletteKind48,j0PaletteKind49,j0PaletteKind50,j0PaletteKind51,j0PaletteKind52,j0PaletteKind53,j0PaletteKind54,j0PaletteKind55,j0PaletteKind56,j0PaletteKind57,j0PaletteKind58,j0PaletteKind59,j0PaletteKind60,j0PaletteKind61,j0PaletteKind62,j0PaletteKind63,j0PaletteKind64,j0PaletteKind65,j0PaletteKind66,j0PaletteKind67,j0PaletteKind68,j0PaletteKind69,j0PaletteKind70,j0PaletteKind71,j0PaletteKind72,j0PaletteKind73,j0PaletteKind74,j0PaletteKind75,j0PaletteKind76,j0PaletteKind77,j0PaletteKind78,j0PaletteKind79,j0PaletteKind80,j0PaletteKind81,j0PaletteKind82,j0PaletteKind83,j0PaletteKind84,j0PaletteKind85,j0PaletteKind86,j0PaletteKind87,j0PaletteKind88,j0PaletteKind89,j0PaletteKind90,j0PaletteKind91,j0PaletteKind92,j0PaletteKind93,j0PaletteKind94,j0PaletteKind95,j0PaletteKind96,j0PaletteKind97] at q1
  norm_num [nodeShift,nodeKindOfIndex] at q1
  push_cast at q1
  norm_num
  linarith only [q0,q1]

theorem shape89 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (nc : Fin nodePalette.length → ℕ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    (one : x 0=1)
    (coords : Coordinates89 x A nc nodeBig n0 n1)
    (h0 : (∑ c,(A 1 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 1 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 1).count≤n1)
    (h1 : (∑ c,(A 2 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 2 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 2).count≤n0)
    : j0Physical.Holds x 89 := by
  apply semantic89 x one
  simp only [coords.part0.coord10,coords.part0.coord207,coords.part0.coord213,coords.part0.coord219,coords.part0.coord225,coords.part0.coord231,coords.part0.coord237,coords.part0.coord243,coords.part1.coord249,coords.part1.coord255,coords.part1.coord261,coords.part1.coord267,coords.part1.coord273,coords.part1.coord279,coords.part1.coord285,coords.part1.coord291,coords.part2.coord297,coords.part2.coord303,coords.part2.coord309,coords.part2.coord315,coords.part2.coord321,coords.part2.coord322,coords.part2.coord323,coords.part2.coord324,coords.part3.coord325,coords.part3.coord326,coords.part3.coord327,coords.part3.coord328,coords.part3.coord329,coords.part3.coord330,coords.part3.coord331,coords.part3.coord332,coords.part4.coord333,coords.part4.coord334,coords.part4.coord335,coords.part4.coord336,coords.part4.coord337,coords.part4.coord338,coords.part4.coord339,coords.part4.coord340,coords.part5.coord341,coords.part5.coord342,coords.part5.coord343,coords.part5.coord344,coords.part5.coord348,coords.part5.coord349,coords.part5.coord355,coords.part5.coord361,coords.part6.coord367,coords.part6.coord373,coords.part6.coord379,coords.part6.coord385,coords.part6.coord391,coords.part6.coord397,coords.part6.coord403,coords.part6.coord409,coords.part7.coord415,coords.part7.coord421,coords.part7.coord427,coords.part7.coord433,coords.part7.coord439,coords.part7.coord445,coords.part7.coord451,coords.part7.coord457,coords.part8.coord463,coords.part8.coord464,coords.part8.coord465,coords.part8.coord466,coords.part8.coord467,coords.part8.coord468,coords.part8.coord469,coords.part8.coord470,coords.part9.coord471,coords.part9.coord472,coords.part9.coord473,coords.part9.coord474,coords.part9.coord475,coords.part9.coord476,coords.part9.coord477,coords.part9.coord478,coords.part10.coord479,coords.part10.coord480,coords.part10.coord481,coords.part10.coord482,coords.part10.coord483,coords.part10.coord484,coords.part10.coord488]
  exact shapeArithmetic89 A nc nodeBig n0 n1 h0 h1

theorem packedShape89
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (nodeBig : Fin 3 → BigPoleTotals)
    (n0 : ℕ)
    (n1 : ℕ)
    (s10 : scalar 10 = ((n0:ℚ)+n1))
    (s344 : scalar 344 = ((nodeBig 1).count:ℚ))
    (s348 : scalar 348 = (0:ℚ))
    (s484 : scalar 484 = ((nodeBig 2).count:ℚ))
    (s488 : scalar 488 = (0:ℚ))
    (h0 : (∑ c,(A 1 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 1 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 1).count≤n1)
    (h1 : (∑ c,(A 2 c).count)+(∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex 2 then (1:ℤ) else 0)*(nc i:ℤ))+(nodeBig 2).count≤n0)
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 89 := by
  refine shape89 (packJ0 E A pc nc table scalar) A nc nodeBig n0 n1 (packJ0_zero E A pc nc table scalar) ?_ h0 h1
  constructor
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 10 (by decide)).trans s10
    · exact packJ0_node E A pc nc table scalar 207 (by decide)
    · exact packJ0_node E A pc nc table scalar 213 (by decide)
    · exact packJ0_node E A pc nc table scalar 219 (by decide)
    · exact packJ0_node E A pc nc table scalar 225 (by decide)
    · exact packJ0_node E A pc nc table scalar 231 (by decide)
    · exact packJ0_node E A pc nc table scalar 237 (by decide)
    · exact packJ0_node E A pc nc table scalar 243 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 249 (by decide)
    · exact packJ0_node E A pc nc table scalar 255 (by decide)
    · exact packJ0_node E A pc nc table scalar 261 (by decide)
    · exact packJ0_node E A pc nc table scalar 267 (by decide)
    · exact packJ0_node E A pc nc table scalar 273 (by decide)
    · exact packJ0_node E A pc nc table scalar 279 (by decide)
    · exact packJ0_node E A pc nc table scalar 285 (by decide)
    · exact packJ0_node E A pc nc table scalar 291 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 297 (by decide)
    · exact packJ0_node E A pc nc table scalar 303 (by decide)
    · exact packJ0_node E A pc nc table scalar 309 (by decide)
    · exact packJ0_node E A pc nc table scalar 315 (by decide)
    · exact packJ0_pole E A pc nc table scalar 54
    · exact packJ0_pole E A pc nc table scalar 55
    · exact packJ0_pole E A pc nc table scalar 56
    · exact packJ0_pole E A pc nc table scalar 57
  · constructor
    · exact packJ0_pole E A pc nc table scalar 58
    · exact packJ0_pole E A pc nc table scalar 59
    · exact packJ0_pole E A pc nc table scalar 60
    · exact packJ0_pole E A pc nc table scalar 61
    · exact packJ0_pole E A pc nc table scalar 62
    · exact packJ0_pole E A pc nc table scalar 63
    · exact packJ0_pole E A pc nc table scalar 64
    · exact packJ0_pole E A pc nc table scalar 65
  · constructor
    · exact packJ0_pole E A pc nc table scalar 66
    · exact packJ0_pole E A pc nc table scalar 67
    · exact packJ0_pole E A pc nc table scalar 68
    · exact packJ0_pole E A pc nc table scalar 69
    · exact packJ0_pole E A pc nc table scalar 70
    · exact packJ0_pole E A pc nc table scalar 71
    · exact packJ0_pole E A pc nc table scalar 72
    · exact packJ0_pole E A pc nc table scalar 73
  · constructor
    · exact packJ0_pole E A pc nc table scalar 74
    · exact packJ0_pole E A pc nc table scalar 75
    · exact packJ0_pole E A pc nc table scalar 76
    · exact (packJ0_scalar E A pc nc table scalar 344 (by decide)).trans s344
    · exact (packJ0_scalar E A pc nc table scalar 348 (by decide)).trans s348
    · exact packJ0_node E A pc nc table scalar 349 (by decide)
    · exact packJ0_node E A pc nc table scalar 355 (by decide)
    · exact packJ0_node E A pc nc table scalar 361 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 367 (by decide)
    · exact packJ0_node E A pc nc table scalar 373 (by decide)
    · exact packJ0_node E A pc nc table scalar 379 (by decide)
    · exact packJ0_node E A pc nc table scalar 385 (by decide)
    · exact packJ0_node E A pc nc table scalar 391 (by decide)
    · exact packJ0_node E A pc nc table scalar 397 (by decide)
    · exact packJ0_node E A pc nc table scalar 403 (by decide)
    · exact packJ0_node E A pc nc table scalar 409 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 415 (by decide)
    · exact packJ0_node E A pc nc table scalar 421 (by decide)
    · exact packJ0_node E A pc nc table scalar 427 (by decide)
    · exact packJ0_node E A pc nc table scalar 433 (by decide)
    · exact packJ0_node E A pc nc table scalar 439 (by decide)
    · exact packJ0_node E A pc nc table scalar 445 (by decide)
    · exact packJ0_node E A pc nc table scalar 451 (by decide)
    · exact packJ0_node E A pc nc table scalar 457 (by decide)
  · constructor
    · exact packJ0_pole E A pc nc table scalar 77
    · exact packJ0_pole E A pc nc table scalar 78
    · exact packJ0_pole E A pc nc table scalar 79
    · exact packJ0_pole E A pc nc table scalar 80
    · exact packJ0_pole E A pc nc table scalar 81
    · exact packJ0_pole E A pc nc table scalar 82
    · exact packJ0_pole E A pc nc table scalar 83
    · exact packJ0_pole E A pc nc table scalar 84
  · constructor
    · exact packJ0_pole E A pc nc table scalar 85
    · exact packJ0_pole E A pc nc table scalar 86
    · exact packJ0_pole E A pc nc table scalar 87
    · exact packJ0_pole E A pc nc table scalar 88
    · exact packJ0_pole E A pc nc table scalar 89
    · exact packJ0_pole E A pc nc table scalar 90
    · exact packJ0_pole E A pc nc table scalar 91
    · exact packJ0_pole E A pc nc table scalar 92
  · constructor
    · exact packJ0_pole E A pc nc table scalar 93
    · exact packJ0_pole E A pc nc table scalar 94
    · exact packJ0_pole E A pc nc table scalar 95
    · exact packJ0_pole E A pc nc table scalar 96
    · exact packJ0_pole E A pc nc table scalar 97
    · exact (packJ0_scalar E A pc nc table scalar 484 (by decide)).trans s484
    · exact (packJ0_scalar E A pc nc table scalar 488 (by decide)).trans s488

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow89 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 89 := by
  have bound1 : ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=1).card=D.n1 := by
    unfold KerD45Data.n1
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold nodeKindIndex; split_ifs <;> first | decide | omega
  have count1 := original_count_total data B.node B.nodeSmall 1
  rw [bound1] at count1
  have bound2 : ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=2).card=D.n0 := by
    unfold KerD45Data.n0
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold nodeKindIndex; split_ifs <;> first | decide | omega
  have count2 := original_count_total data B.node B.nodeSmall 2
  rw [bound2] at count2
  rw [B.assignment_packed]
  refine packedShape89 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates (nodeBigTotals data) D.n0 D.n1  ?_  ?_  ?_  ?_  ?_ count1 count2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart8

-- merged module BetaKernelJ0ActualGlobalPart9
section Merged_BetaKernelJ0ActualGlobalPart9
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic90 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 33) + (x 35) + (x 36) + (x 39) + (x 41) + (x 44) + (x 46) + (x 48) + (x 49) + (x 51) + (x 53) + (x 54) + (x 57) + (x 59) + (x 62) + (x 67) + (x 73) + (x 79) + (x 85) + (x 91) + (x 97) + (x 103) + (x 109) + (x 115) + (x 121) + (x 127) + (x 133) + (x 139) + (x 145) + (x 151) + (x 157) + (x 163) + (x 169) + (x 175) + (x 207) + (x 213) + (x 219) + (x 225) + (x 231) + (x 237) + (x 243) + (x 249) + (x 255) + (x 261) + (x 267) + (x 273) + (x 279) + (x 285) + (x 291) + (x 297) + (x 303) + (x 309) + (x 315) + (x 349) + (x 355) + (x 361) + (x 367) + (x 373) + (x 379) + (x 385) + (x 391) + (x 397) + (x 403) + (x 409) + (x 415) + (x 421) + (x 427) + (x 433) + (x 439) + (x 445) + (x 451) + (x 457)) ≤ (((8 : ℚ) * (x 4)) + (x 5)))) :
    j0Physical.Holds x 90 := by
  change r90.Holds x
  norm_num [r90,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates90Part0 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord4 : x 4 = (eDegree:ℚ)
  coord5 : x 5 = ((sourceDegree:ℚ)-8*eDegree)
  coord33 : x 33 = (pc 2:ℚ)
  coord35 : x 35 = (pc 4:ℚ)
  coord36 : x 36 = (pc 5:ℚ)
  coord39 : x 39 = (pc 8:ℚ)
  coord41 : x 41 = (pc 10:ℚ)
  coord44 : x 44 = (pc 13:ℚ)

structure Coordinates90Part1 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord46 : x 46 = (pc 15:ℚ)
  coord48 : x 48 = (pc 17:ℚ)
  coord49 : x 49 = (pc 18:ℚ)
  coord51 : x 51 = (pc 20:ℚ)
  coord53 : x 53 = (pc 22:ℚ)
  coord54 : x 54 = (pc 23:ℚ)
  coord57 : x 57 = (pc 26:ℚ)
  coord59 : x 59 = (pc 28:ℚ)

structure Coordinates90Part2 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord62 : x 62 = (pc 31:ℚ)
  coord67 : x 67 = ((A 0 0).count:ℚ)
  coord73 : x 73 = ((A 0 1).count:ℚ)
  coord79 : x 79 = (0:ℚ)
  coord85 : x 85 = (0:ℚ)
  coord91 : x 91 = ((A 0 2).count:ℚ)
  coord97 : x 97 = (0:ℚ)
  coord103 : x 103 = (0:ℚ)

structure Coordinates90Part3 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord109 : x 109 = ((A 0 3).count:ℚ)
  coord115 : x 115 = (0:ℚ)
  coord121 : x 121 = (0:ℚ)
  coord127 : x 127 = ((A 0 4).count:ℚ)
  coord133 : x 133 = (0:ℚ)
  coord139 : x 139 = (0:ℚ)
  coord145 : x 145 = ((A 0 5).count:ℚ)
  coord151 : x 151 = (0:ℚ)

structure Coordinates90Part4 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord157 : x 157 = (0:ℚ)
  coord163 : x 163 = ((A 0 6).count:ℚ)
  coord169 : x 169 = (0:ℚ)
  coord175 : x 175 = (0:ℚ)
  coord207 : x 207 = ((A 1 0).count:ℚ)
  coord213 : x 213 = ((A 1 1).count:ℚ)
  coord219 : x 219 = (0:ℚ)
  coord225 : x 225 = (0:ℚ)

structure Coordinates90Part5 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord231 : x 231 = ((A 1 2).count:ℚ)
  coord237 : x 237 = (0:ℚ)
  coord243 : x 243 = (0:ℚ)
  coord249 : x 249 = ((A 1 3).count:ℚ)
  coord255 : x 255 = (0:ℚ)
  coord261 : x 261 = (0:ℚ)
  coord267 : x 267 = ((A 1 4).count:ℚ)
  coord273 : x 273 = (0:ℚ)

structure Coordinates90Part6 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord279 : x 279 = (0:ℚ)
  coord285 : x 285 = ((A 1 5).count:ℚ)
  coord291 : x 291 = (0:ℚ)
  coord297 : x 297 = (0:ℚ)
  coord303 : x 303 = ((A 1 6).count:ℚ)
  coord309 : x 309 = (0:ℚ)
  coord315 : x 315 = (0:ℚ)
  coord349 : x 349 = ((A 2 0).count:ℚ)

structure Coordinates90Part7 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord355 : x 355 = ((A 2 1).count:ℚ)
  coord361 : x 361 = (0:ℚ)
  coord367 : x 367 = (0:ℚ)
  coord373 : x 373 = ((A 2 2).count:ℚ)
  coord379 : x 379 = (0:ℚ)
  coord385 : x 385 = (0:ℚ)
  coord391 : x 391 = ((A 2 3).count:ℚ)
  coord397 : x 397 = (0:ℚ)

structure Coordinates90Part8 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord403 : x 403 = (0:ℚ)
  coord409 : x 409 = ((A 2 4).count:ℚ)
  coord415 : x 415 = (0:ℚ)
  coord421 : x 421 = (0:ℚ)
  coord427 : x 427 = ((A 2 5).count:ℚ)
  coord433 : x 433 = (0:ℚ)
  coord439 : x 439 = (0:ℚ)
  coord445 : x 445 = ((A 2 6).count:ℚ)

structure Coordinates90Part9 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  coord451 : x 451 = (0:ℚ)
  coord457 : x 457 = (0:ℚ)

structure Coordinates90 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    : Prop where
  part0 : Coordinates90Part0 x A pc eDegree sourceDegree
  part1 : Coordinates90Part1 x A pc eDegree sourceDegree
  part2 : Coordinates90Part2 x A pc eDegree sourceDegree
  part3 : Coordinates90Part3 x A pc eDegree sourceDegree
  part4 : Coordinates90Part4 x A pc eDegree sourceDegree
  part5 : Coordinates90Part5 x A pc eDegree sourceDegree
  part6 : Coordinates90Part6 x A pc eDegree sourceDegree
  part7 : Coordinates90Part7 x A pc eDegree sourceDegree
  part8 : Coordinates90Part8 x A pc eDegree sourceDegree
  part9 : Coordinates90Part9 x A pc eDegree sourceDegree

theorem shapeArithmetic90
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (h0 : (∑ i,(exteriorPalette i).sourceOrder*(pc i:ℤ))+(∑ k,∑ c,(A k c).count)≤sourceDegree)
    : (((pc 2:ℚ) + (pc 4:ℚ) + (pc 5:ℚ) + (pc 8:ℚ) + (pc 10:ℚ) + (pc 13:ℚ) + (pc 15:ℚ) + (pc 17:ℚ) + (pc 18:ℚ) + (pc 20:ℚ) + (pc 22:ℚ) + (pc 23:ℚ) + (pc 26:ℚ) + (pc 28:ℚ) + (pc 31:ℚ) + ((A 0 0).count:ℚ) + ((A 0 1).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 2).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 3).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 4).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 5).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 6).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 0).count:ℚ) + ((A 1 1).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 2).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 3).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 4).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 5).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 6).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 0).count:ℚ) + ((A 2 1).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 2).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 3).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 4).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 5).count:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 6).count:ℚ) + (0:ℚ) + (0:ℚ)) ≤ (((8 : ℚ) * (eDegree:ℚ)) + ((sourceDegree:ℚ)-8*eDegree))) := by
  have q0 := (Int.cast_le (R:=ℚ)).2 h0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  simp only [j0PaletteSourceorder0,j0PaletteSourceorder1,j0PaletteSourceorder2,j0PaletteSourceorder3,j0PaletteSourceorder4,j0PaletteSourceorder5,j0PaletteSourceorder6,j0PaletteSourceorder7,j0PaletteSourceorder8,j0PaletteSourceorder9,j0PaletteSourceorder10,j0PaletteSourceorder11,j0PaletteSourceorder12,j0PaletteSourceorder13,j0PaletteSourceorder14,j0PaletteSourceorder15,j0PaletteSourceorder16,j0PaletteSourceorder17,j0PaletteSourceorder18,j0PaletteSourceorder19,j0PaletteSourceorder20,j0PaletteSourceorder21,j0PaletteSourceorder22,j0PaletteSourceorder23,j0PaletteSourceorder24,j0PaletteSourceorder25,j0PaletteSourceorder26,j0PaletteSourceorder27,j0PaletteSourceorder28,j0PaletteSourceorder29,j0PaletteSourceorder30,j0PaletteSourceorder31] at q0
  norm_num [nodeShift] at q0
  push_cast at q0
  norm_num
  linarith only [q0]

theorem shape90 (x : ℕ → ℚ)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (one : x 0=1)
    (coords : Coordinates90 x A pc eDegree sourceDegree)
    (h0 : (∑ i,(exteriorPalette i).sourceOrder*(pc i:ℤ))+(∑ k,∑ c,(A k c).count)≤sourceDegree)
    : j0Physical.Holds x 90 := by
  apply semantic90 x one
  simp only [coords.part0.coord4,coords.part0.coord5,coords.part0.coord33,coords.part0.coord35,coords.part0.coord36,coords.part0.coord39,coords.part0.coord41,coords.part0.coord44,coords.part1.coord46,coords.part1.coord48,coords.part1.coord49,coords.part1.coord51,coords.part1.coord53,coords.part1.coord54,coords.part1.coord57,coords.part1.coord59,coords.part2.coord62,coords.part2.coord67,coords.part2.coord73,coords.part2.coord79,coords.part2.coord85,coords.part2.coord91,coords.part2.coord97,coords.part2.coord103,coords.part3.coord109,coords.part3.coord115,coords.part3.coord121,coords.part3.coord127,coords.part3.coord133,coords.part3.coord139,coords.part3.coord145,coords.part3.coord151,coords.part4.coord157,coords.part4.coord163,coords.part4.coord169,coords.part4.coord175,coords.part4.coord207,coords.part4.coord213,coords.part4.coord219,coords.part4.coord225,coords.part5.coord231,coords.part5.coord237,coords.part5.coord243,coords.part5.coord249,coords.part5.coord255,coords.part5.coord261,coords.part5.coord267,coords.part5.coord273,coords.part6.coord279,coords.part6.coord285,coords.part6.coord291,coords.part6.coord297,coords.part6.coord303,coords.part6.coord309,coords.part6.coord315,coords.part6.coord349,coords.part7.coord355,coords.part7.coord361,coords.part7.coord367,coords.part7.coord373,coords.part7.coord379,coords.part7.coord385,coords.part7.coord391,coords.part7.coord397,coords.part8.coord403,coords.part8.coord409,coords.part8.coord415,coords.part8.coord421,coords.part8.coord427,coords.part8.coord433,coords.part8.coord439,coords.part8.coord445,coords.part9.coord451,coords.part9.coord457]
  exact shapeArithmetic90 A pc eDegree sourceDegree h0

theorem packedShape90
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (eDegree : ℕ)
    (sourceDegree : ℕ)
    (s4 : scalar 4 = (eDegree:ℚ))
    (s5 : scalar 5 = ((sourceDegree:ℚ)-8*eDegree))
    (h0 : (∑ i,(exteriorPalette i).sourceOrder*(pc i:ℤ))+(∑ k,∑ c,(A k c).count)≤sourceDegree)
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 90 := by
  refine shape90 (packJ0 E A pc nc table scalar) A pc eDegree sourceDegree (packJ0_zero E A pc nc table scalar) ?_ h0
  constructor
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 4 (by decide)).trans s4
    · exact (packJ0_scalar E A pc nc table scalar 5 (by decide)).trans s5
    · exact packJ0_pole E A pc nc table scalar 2
    · exact packJ0_pole E A pc nc table scalar 4
    · exact packJ0_pole E A pc nc table scalar 5
    · exact packJ0_pole E A pc nc table scalar 8
    · exact packJ0_pole E A pc nc table scalar 10
    · exact packJ0_pole E A pc nc table scalar 13
  · constructor
    · exact packJ0_pole E A pc nc table scalar 15
    · exact packJ0_pole E A pc nc table scalar 17
    · exact packJ0_pole E A pc nc table scalar 18
    · exact packJ0_pole E A pc nc table scalar 20
    · exact packJ0_pole E A pc nc table scalar 22
    · exact packJ0_pole E A pc nc table scalar 23
    · exact packJ0_pole E A pc nc table scalar 26
    · exact packJ0_pole E A pc nc table scalar 28
  · constructor
    · exact packJ0_pole E A pc nc table scalar 31
    · exact packJ0_node E A pc nc table scalar 67 (by decide)
    · exact packJ0_node E A pc nc table scalar 73 (by decide)
    · exact packJ0_node E A pc nc table scalar 79 (by decide)
    · exact packJ0_node E A pc nc table scalar 85 (by decide)
    · exact packJ0_node E A pc nc table scalar 91 (by decide)
    · exact packJ0_node E A pc nc table scalar 97 (by decide)
    · exact packJ0_node E A pc nc table scalar 103 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 109 (by decide)
    · exact packJ0_node E A pc nc table scalar 115 (by decide)
    · exact packJ0_node E A pc nc table scalar 121 (by decide)
    · exact packJ0_node E A pc nc table scalar 127 (by decide)
    · exact packJ0_node E A pc nc table scalar 133 (by decide)
    · exact packJ0_node E A pc nc table scalar 139 (by decide)
    · exact packJ0_node E A pc nc table scalar 145 (by decide)
    · exact packJ0_node E A pc nc table scalar 151 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 157 (by decide)
    · exact packJ0_node E A pc nc table scalar 163 (by decide)
    · exact packJ0_node E A pc nc table scalar 169 (by decide)
    · exact packJ0_node E A pc nc table scalar 175 (by decide)
    · exact packJ0_node E A pc nc table scalar 207 (by decide)
    · exact packJ0_node E A pc nc table scalar 213 (by decide)
    · exact packJ0_node E A pc nc table scalar 219 (by decide)
    · exact packJ0_node E A pc nc table scalar 225 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 231 (by decide)
    · exact packJ0_node E A pc nc table scalar 237 (by decide)
    · exact packJ0_node E A pc nc table scalar 243 (by decide)
    · exact packJ0_node E A pc nc table scalar 249 (by decide)
    · exact packJ0_node E A pc nc table scalar 255 (by decide)
    · exact packJ0_node E A pc nc table scalar 261 (by decide)
    · exact packJ0_node E A pc nc table scalar 267 (by decide)
    · exact packJ0_node E A pc nc table scalar 273 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 279 (by decide)
    · exact packJ0_node E A pc nc table scalar 285 (by decide)
    · exact packJ0_node E A pc nc table scalar 291 (by decide)
    · exact packJ0_node E A pc nc table scalar 297 (by decide)
    · exact packJ0_node E A pc nc table scalar 303 (by decide)
    · exact packJ0_node E A pc nc table scalar 309 (by decide)
    · exact packJ0_node E A pc nc table scalar 315 (by decide)
    · exact packJ0_node E A pc nc table scalar 349 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 355 (by decide)
    · exact packJ0_node E A pc nc table scalar 361 (by decide)
    · exact packJ0_node E A pc nc table scalar 367 (by decide)
    · exact packJ0_node E A pc nc table scalar 373 (by decide)
    · exact packJ0_node E A pc nc table scalar 379 (by decide)
    · exact packJ0_node E A pc nc table scalar 385 (by decide)
    · exact packJ0_node E A pc nc table scalar 391 (by decide)
    · exact packJ0_node E A pc nc table scalar 397 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 403 (by decide)
    · exact packJ0_node E A pc nc table scalar 409 (by decide)
    · exact packJ0_node E A pc nc table scalar 415 (by decide)
    · exact packJ0_node E A pc nc table scalar 421 (by decide)
    · exact packJ0_node E A pc nc table scalar 427 (by decide)
    · exact packJ0_node E A pc nc table scalar 433 (by decide)
    · exact packJ0_node E A pc nc table scalar 439 (by decide)
    · exact packJ0_node E A pc nc table scalar 445 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 451 (by decide)
    · exact packJ0_node E A pc nc table scalar 457 (by decide)

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow90 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 90 := by
  rw [B.assignment_packed]
  refine packedShape90 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates data.e.natDegree data.source.natDegree  ?_  ?_ (source_count_totals_le data B.inputs B.cap B.exteriorSmall B.node)
  · rfl
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart9

-- merged module BetaKernelJ0ActualGlobalPart10
section Merged_BetaKernelJ0ActualGlobalPart10
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic230 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 13) + (x 19) + (x 25) + (x 68) + (x 74) + (x 80) + (x 86) + (x 92) + (x 98) + (x 104) + (x 110) + (x 116) + (x 122) + (x 128) + (x 134) + (x 140) + (x 146) + (x 152) + (x 158) + (x 164) + (x 170) + (x 176) + (x 208) + (x 214) + (x 220) + (x 226) + (x 232) + (x 238) + (x 244) + (x 250) + (x 256) + (x 262) + (x 268) + (x 274) + (x 280) + (x 286) + (x 292) + (x 298) + (x 304) + (x 310) + (x 316) + (x 350) + (x 356) + (x 362) + (x 368) + (x 374) + (x 380) + (x 386) + (x 392) + (x 398) + (x 404) + (x 410) + (x 416) + (x 422) + (x 428) + (x 434) + (x 440) + (x 446) + (x 452) + (x 458)) = ((262144 : ℚ) + (x 4)))) :
    j0Physical.Holds x 230 := by
  change r230.Holds x
  norm_num [r230,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates230Part0 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord4 : x 4 = (eDegree:ℚ)
  coord13 : x 13 = ((E 0).tau:ℚ)
  coord19 : x 19 = ((E 1).tau:ℚ)
  coord25 : x 25 = ((E 2).tau:ℚ)
  coord68 : x 68 = ((A 0 0).tau:ℚ)
  coord74 : x 74 = ((A 0 1).tau:ℚ)
  coord80 : x 80 = (0:ℚ)
  coord86 : x 86 = (0:ℚ)

structure Coordinates230Part1 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord92 : x 92 = ((A 0 2).tau:ℚ)
  coord98 : x 98 = (0:ℚ)
  coord104 : x 104 = (0:ℚ)
  coord110 : x 110 = ((A 0 3).tau:ℚ)
  coord116 : x 116 = (0:ℚ)
  coord122 : x 122 = (0:ℚ)
  coord128 : x 128 = ((A 0 4).tau:ℚ)
  coord134 : x 134 = (0:ℚ)

structure Coordinates230Part2 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord140 : x 140 = (0:ℚ)
  coord146 : x 146 = ((A 0 5).tau:ℚ)
  coord152 : x 152 = (0:ℚ)
  coord158 : x 158 = (0:ℚ)
  coord164 : x 164 = ((A 0 6).tau:ℚ)
  coord170 : x 170 = (0:ℚ)
  coord176 : x 176 = (0:ℚ)
  coord208 : x 208 = ((A 1 0).tau:ℚ)

structure Coordinates230Part3 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord214 : x 214 = ((A 1 1).tau:ℚ)
  coord220 : x 220 = (0:ℚ)
  coord226 : x 226 = (0:ℚ)
  coord232 : x 232 = ((A 1 2).tau:ℚ)
  coord238 : x 238 = (0:ℚ)
  coord244 : x 244 = (0:ℚ)
  coord250 : x 250 = ((A 1 3).tau:ℚ)
  coord256 : x 256 = (0:ℚ)

structure Coordinates230Part4 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord262 : x 262 = (0:ℚ)
  coord268 : x 268 = ((A 1 4).tau:ℚ)
  coord274 : x 274 = (0:ℚ)
  coord280 : x 280 = (0:ℚ)
  coord286 : x 286 = ((A 1 5).tau:ℚ)
  coord292 : x 292 = (0:ℚ)
  coord298 : x 298 = (0:ℚ)
  coord304 : x 304 = ((A 1 6).tau:ℚ)

structure Coordinates230Part5 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord310 : x 310 = (0:ℚ)
  coord316 : x 316 = (0:ℚ)
  coord350 : x 350 = ((A 2 0).tau:ℚ)
  coord356 : x 356 = ((A 2 1).tau:ℚ)
  coord362 : x 362 = (0:ℚ)
  coord368 : x 368 = (0:ℚ)
  coord374 : x 374 = ((A 2 2).tau:ℚ)
  coord380 : x 380 = (0:ℚ)

structure Coordinates230Part6 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord386 : x 386 = (0:ℚ)
  coord392 : x 392 = ((A 2 3).tau:ℚ)
  coord398 : x 398 = (0:ℚ)
  coord404 : x 404 = (0:ℚ)
  coord410 : x 410 = ((A 2 4).tau:ℚ)
  coord416 : x 416 = (0:ℚ)
  coord422 : x 422 = (0:ℚ)
  coord428 : x 428 = ((A 2 5).tau:ℚ)

structure Coordinates230Part7 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  coord434 : x 434 = (0:ℚ)
  coord440 : x 440 = (0:ℚ)
  coord446 : x 446 = ((A 2 6).tau:ℚ)
  coord452 : x 452 = (0:ℚ)
  coord458 : x 458 = (0:ℚ)

structure Coordinates230 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    : Prop where
  part0 : Coordinates230Part0 x E A eDegree dDegree
  part1 : Coordinates230Part1 x E A eDegree dDegree
  part2 : Coordinates230Part2 x E A eDegree dDegree
  part3 : Coordinates230Part3 x E A eDegree dDegree
  part4 : Coordinates230Part4 x E A eDegree dDegree
  part5 : Coordinates230Part5 x E A eDegree dDegree
  part6 : Coordinates230Part6 x E A eDegree dDegree
  part7 : Coordinates230Part7 x E A eDegree dDegree

theorem shapeArithmetic230
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    (h0 : (∑ b,(E b).tau)+(∑ k,∑ c,(A k c).tau)=dDegree)
    (h1 : (dDegree:ℤ)=262144+eDegree)
    : ((((E 0).tau:ℚ) + ((E 1).tau:ℚ) + ((E 2).tau:ℚ) + ((A 0 0).tau:ℚ) + ((A 0 1).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 2).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 3).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 4).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 5).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 6).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 0).tau:ℚ) + ((A 1 1).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 2).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 3).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 4).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 5).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 6).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 0).tau:ℚ) + ((A 2 1).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 2).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 3).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 4).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 5).tau:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 6).tau:ℚ) + (0:ℚ) + (0:ℚ)) = ((262144 : ℚ) + (eDegree:ℚ))) := by
  have q0 := congrArg (fun x : ℤ => (x:ℚ)) h0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  norm_num [nodeShift] at q0
  push_cast at q0
  have q1 := congrArg (fun x : ℤ => (x:ℚ)) h1
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q1
  norm_num [nodeShift] at q1
  push_cast at q1
  norm_num
  linarith only [q0,q1]

theorem shape230 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (eDegree : ℕ)
    (dDegree : ℕ)
    (one : x 0=1)
    (coords : Coordinates230 x E A eDegree dDegree)
    (h0 : (∑ b,(E b).tau)+(∑ k,∑ c,(A k c).tau)=dDegree)
    (h1 : (dDegree:ℤ)=262144+eDegree)
    : j0Physical.Holds x 230 := by
  apply semantic230 x one
  simp only [coords.part0.coord4,coords.part0.coord13,coords.part0.coord19,coords.part0.coord25,coords.part0.coord68,coords.part0.coord74,coords.part0.coord80,coords.part0.coord86,coords.part1.coord92,coords.part1.coord98,coords.part1.coord104,coords.part1.coord110,coords.part1.coord116,coords.part1.coord122,coords.part1.coord128,coords.part1.coord134,coords.part2.coord140,coords.part2.coord146,coords.part2.coord152,coords.part2.coord158,coords.part2.coord164,coords.part2.coord170,coords.part2.coord176,coords.part2.coord208,coords.part3.coord214,coords.part3.coord220,coords.part3.coord226,coords.part3.coord232,coords.part3.coord238,coords.part3.coord244,coords.part3.coord250,coords.part3.coord256,coords.part4.coord262,coords.part4.coord268,coords.part4.coord274,coords.part4.coord280,coords.part4.coord286,coords.part4.coord292,coords.part4.coord298,coords.part4.coord304,coords.part5.coord310,coords.part5.coord316,coords.part5.coord350,coords.part5.coord356,coords.part5.coord362,coords.part5.coord368,coords.part5.coord374,coords.part5.coord380,coords.part6.coord386,coords.part6.coord392,coords.part6.coord398,coords.part6.coord404,coords.part6.coord410,coords.part6.coord416,coords.part6.coord422,coords.part6.coord428,coords.part7.coord434,coords.part7.coord440,coords.part7.coord446,coords.part7.coord452,coords.part7.coord458]
  exact shapeArithmetic230 E A eDegree dDegree h0 h1

theorem packedShape230
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (eDegree : ℕ)
    (dDegree : ℕ)
    (s4 : scalar 4 = (eDegree:ℚ))
    (h0 : (∑ b,(E b).tau)+(∑ k,∑ c,(A k c).tau)=dDegree)
    (h1 : (dDegree:ℤ)=262144+eDegree)
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 230 := by
  refine shape230 (packJ0 E A pc nc table scalar) E A eDegree dDegree (packJ0_zero E A pc nc table scalar) ?_ h0 h1
  constructor
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 4 (by decide)).trans s4
    · exact packJ0_exterior E A pc nc table scalar 13 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 19 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 25 (by decide)
    · exact packJ0_node E A pc nc table scalar 68 (by decide)
    · exact packJ0_node E A pc nc table scalar 74 (by decide)
    · exact packJ0_node E A pc nc table scalar 80 (by decide)
    · exact packJ0_node E A pc nc table scalar 86 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 92 (by decide)
    · exact packJ0_node E A pc nc table scalar 98 (by decide)
    · exact packJ0_node E A pc nc table scalar 104 (by decide)
    · exact packJ0_node E A pc nc table scalar 110 (by decide)
    · exact packJ0_node E A pc nc table scalar 116 (by decide)
    · exact packJ0_node E A pc nc table scalar 122 (by decide)
    · exact packJ0_node E A pc nc table scalar 128 (by decide)
    · exact packJ0_node E A pc nc table scalar 134 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 140 (by decide)
    · exact packJ0_node E A pc nc table scalar 146 (by decide)
    · exact packJ0_node E A pc nc table scalar 152 (by decide)
    · exact packJ0_node E A pc nc table scalar 158 (by decide)
    · exact packJ0_node E A pc nc table scalar 164 (by decide)
    · exact packJ0_node E A pc nc table scalar 170 (by decide)
    · exact packJ0_node E A pc nc table scalar 176 (by decide)
    · exact packJ0_node E A pc nc table scalar 208 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 214 (by decide)
    · exact packJ0_node E A pc nc table scalar 220 (by decide)
    · exact packJ0_node E A pc nc table scalar 226 (by decide)
    · exact packJ0_node E A pc nc table scalar 232 (by decide)
    · exact packJ0_node E A pc nc table scalar 238 (by decide)
    · exact packJ0_node E A pc nc table scalar 244 (by decide)
    · exact packJ0_node E A pc nc table scalar 250 (by decide)
    · exact packJ0_node E A pc nc table scalar 256 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 262 (by decide)
    · exact packJ0_node E A pc nc table scalar 268 (by decide)
    · exact packJ0_node E A pc nc table scalar 274 (by decide)
    · exact packJ0_node E A pc nc table scalar 280 (by decide)
    · exact packJ0_node E A pc nc table scalar 286 (by decide)
    · exact packJ0_node E A pc nc table scalar 292 (by decide)
    · exact packJ0_node E A pc nc table scalar 298 (by decide)
    · exact packJ0_node E A pc nc table scalar 304 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 310 (by decide)
    · exact packJ0_node E A pc nc table scalar 316 (by decide)
    · exact packJ0_node E A pc nc table scalar 350 (by decide)
    · exact packJ0_node E A pc nc table scalar 356 (by decide)
    · exact packJ0_node E A pc nc table scalar 362 (by decide)
    · exact packJ0_node E A pc nc table scalar 368 (by decide)
    · exact packJ0_node E A pc nc table scalar 374 (by decide)
    · exact packJ0_node E A pc nc table scalar 380 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 386 (by decide)
    · exact packJ0_node E A pc nc table scalar 392 (by decide)
    · exact packJ0_node E A pc nc table scalar 398 (by decide)
    · exact packJ0_node E A pc nc table scalar 404 (by decide)
    · exact packJ0_node E A pc nc table scalar 410 (by decide)
    · exact packJ0_node E A pc nc table scalar 416 (by decide)
    · exact packJ0_node E A pc nc table scalar 422 (by decide)
    · exact packJ0_node E A pc nc table scalar 428 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 434 (by decide)
    · exact packJ0_node E A pc nc table scalar 440 (by decide)
    · exact packJ0_node E A pc nc table scalar 446 (by decide)
    · exact packJ0_node E A pc nc table scalar 452 (by decide)
    · exact packJ0_node E A pc nc table scalar 458 (by decide)

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow230 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 230 := by
  rw [B.assignment_packed]
  refine packedShape230 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates data.e.natDegree data.d.natDegree  ?_ (root_totals_exact data B.exterior B.node).1 (by exact_mod_cast data.degree_d)
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart10

-- merged module BetaKernelJ0ActualGlobalPart11
section Merged_BetaKernelJ0ActualGlobalPart11
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic232 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) = ((x 15) + (x 21) + (x 27) + (x 69) + (x 75) + (x 81) + (x 87) + (x 93) + (x 99) + (x 105) + (x 111) + (x 117) + (x 123) + (x 129) + (x 135) + (x 141) + (x 147) + (x 153) + (x 159) + (x 165) + (x 171) + (x 177) + (x 209) + (x 215) + (x 221) + (x 227) + (x 233) + (x 239) + (x 245) + (x 251) + (x 257) + (x 263) + (x 269) + (x 275) + (x 281) + (x 287) + (x 293) + (x 299) + (x 305) + (x 311) + (x 317) + (x 351) + (x 357) + (x 363) + (x 369) + (x 375) + (x 381) + (x 387) + (x 393) + (x 399) + (x 405) + (x 411) + (x 417) + (x 423) + (x 429) + (x 435) + (x 441) + (x 447) + (x 453) + (x 459) + ((3 : ℚ) * (x 31)) + ((4 : ℚ) * (x 32)) + ((3 : ℚ) * (x 33)) + ((6 : ℚ) * (x 34)) + ((6 : ℚ) * (x 35)) + ((7 : ℚ) * (x 36)) + ((9 : ℚ) * (x 37)) + ((10 : ℚ) * (x 38)) + ((9 : ℚ) * (x 39)) + ((12 : ℚ) * (x 40)) + ((11 : ℚ) * (x 41)) + ((15 : ℚ) * (x 42)) + ((16 : ℚ) * (x 43)) + ((15 : ℚ) * (x 44)) + ((18 : ℚ) * (x 45)) + ((17 : ℚ) * (x 46)) + ((20 : ℚ) * (x 47)) + ((20 : ℚ) * (x 48)) + ((21 : ℚ) * (x 49)) + ((24 : ℚ) * (x 50)) + ((23 : ℚ) * (x 51)) + ((26 : ℚ) * (x 52)) + ((26 : ℚ) * (x 53)) + ((27 : ℚ) * (x 54)) + ((29 : ℚ) * (x 55)) + ((30 : ℚ) * (x 56)) + ((29 : ℚ) * (x 57)) + ((32 : ℚ) * (x 58)) + ((31 : ℚ) * (x 59)) + ((35 : ℚ) * (x 60)) + ((36 : ℚ) * (x 61)) + ((35 : ℚ) * (x 62)) + (x 63) + ((4 : ℚ) * (x 181)) + ((7 : ℚ) * (x 182)) + ((8 : ℚ) * (x 183)) + ((10 : ℚ) * (x 184)) + ((11 : ℚ) * (x 185)) + ((12 : ℚ) * (x 186)) + ((12 : ℚ) * (x 187)) + ((15 : ℚ) * (x 188)) + ((16 : ℚ) * (x 189)) + ((18 : ℚ) * (x 190)) + ((19 : ℚ) * (x 191)) + ((20 : ℚ) * (x 192)) + ((20 : ℚ) * (x 193)) + ((24 : ℚ) * (x 194)) + ((27 : ℚ) * (x 195)) + ((28 : ℚ) * (x 196)) + ((30 : ℚ) * (x 197)) + ((31 : ℚ) * (x 198)) + ((32 : ℚ) * (x 199)) + ((32 : ℚ) * (x 200)) + ((35 : ℚ) * (x 201)) + ((36 : ℚ) * (x 202)) + (x 204) + ((2 : ℚ) * (x 321)) + ((3 : ℚ) * (x 322)) + ((5 : ℚ) * (x 323)) + ((8 : ℚ) * (x 324)) + ((9 : ℚ) * (x 325)) + ((11 : ℚ) * (x 326)) + ((12 : ℚ) * (x 327)) + ((13 : ℚ) * (x 328)) + ((13 : ℚ) * (x 329)) + ((16 : ℚ) * (x 330)) + ((17 : ℚ) * (x 331)) + ((20 : ℚ) * (x 332)) + ((21 : ℚ) * (x 333)) + ((23 : ℚ) * (x 334)) + ((24 : ℚ) * (x 335)) + ((25 : ℚ) * (x 336)) + ((25 : ℚ) * (x 337)) + ((28 : ℚ) * (x 338)) + ((29 : ℚ) * (x 339)) + ((31 : ℚ) * (x 340)) + ((32 : ℚ) * (x 341)) + ((33 : ℚ) * (x 342)) + ((33 : ℚ) * (x 343)) + (x 345) + (x 348) + (x 463) + ((5 : ℚ) * (x 464)) + ((8 : ℚ) * (x 465)) + ((9 : ℚ) * (x 466)) + ((11 : ℚ) * (x 467)) + ((12 : ℚ) * (x 468)) + ((13 : ℚ) * (x 469)) + ((13 : ℚ) * (x 470)) + ((16 : ℚ) * (x 471)) + ((17 : ℚ) * (x 472)) + ((19 : ℚ) * (x 473)) + ((20 : ℚ) * (x 474)) + ((21 : ℚ) * (x 475)) + ((21 : ℚ) * (x 476)) + ((25 : ℚ) * (x 477)) + ((28 : ℚ) * (x 478)) + ((29 : ℚ) * (x 479)) + ((31 : ℚ) * (x 480)) + ((32 : ℚ) * (x 481)) + ((33 : ℚ) * (x 482)) + ((33 : ℚ) * (x 483)) + (x 485) + (x 488) + (x 9)))) :
    j0Physical.Holds x 232 := by
  change r232.Holds x
  norm_num [r232,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates232Part0 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord2 : x 2 = (alpha:ℚ)
  coord9 : x 9 = (arest:ℚ)
  coord15 : x 15 = ((E 0).leading:ℚ)
  coord21 : x 21 = ((E 1).leading:ℚ)
  coord27 : x 27 = ((E 2).leading:ℚ)
  coord31 : x 31 = (pc 0:ℚ)
  coord32 : x 32 = (pc 1:ℚ)
  coord33 : x 33 = (pc 2:ℚ)

structure Coordinates232Part1 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord34 : x 34 = (pc 3:ℚ)
  coord35 : x 35 = (pc 4:ℚ)
  coord36 : x 36 = (pc 5:ℚ)
  coord37 : x 37 = (pc 6:ℚ)
  coord38 : x 38 = (pc 7:ℚ)
  coord39 : x 39 = (pc 8:ℚ)
  coord40 : x 40 = (pc 9:ℚ)
  coord41 : x 41 = (pc 10:ℚ)

structure Coordinates232Part2 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord42 : x 42 = (pc 11:ℚ)
  coord43 : x 43 = (pc 12:ℚ)
  coord44 : x 44 = (pc 13:ℚ)
  coord45 : x 45 = (pc 14:ℚ)
  coord46 : x 46 = (pc 15:ℚ)
  coord47 : x 47 = (pc 16:ℚ)
  coord48 : x 48 = (pc 17:ℚ)
  coord49 : x 49 = (pc 18:ℚ)

structure Coordinates232Part3 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord50 : x 50 = (pc 19:ℚ)
  coord51 : x 51 = (pc 20:ℚ)
  coord52 : x 52 = (pc 21:ℚ)
  coord53 : x 53 = (pc 22:ℚ)
  coord54 : x 54 = (pc 23:ℚ)
  coord55 : x 55 = (pc 24:ℚ)
  coord56 : x 56 = (pc 25:ℚ)
  coord57 : x 57 = (pc 26:ℚ)

structure Coordinates232Part4 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord58 : x 58 = (pc 27:ℚ)
  coord59 : x 59 = (pc 28:ℚ)
  coord60 : x 60 = (pc 29:ℚ)
  coord61 : x 61 = (pc 30:ℚ)
  coord62 : x 62 = (pc 31:ℚ)
  coord63 : x 63 = (big.leading:ℚ)
  coord69 : x 69 = ((A 0 0).leading:ℚ)
  coord75 : x 75 = ((A 0 1).leading:ℚ)

structure Coordinates232Part5 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord81 : x 81 = (0:ℚ)
  coord87 : x 87 = (0:ℚ)
  coord93 : x 93 = ((A 0 2).leading:ℚ)
  coord99 : x 99 = (0:ℚ)
  coord105 : x 105 = (0:ℚ)
  coord111 : x 111 = ((A 0 3).leading:ℚ)
  coord117 : x 117 = (0:ℚ)
  coord123 : x 123 = (0:ℚ)

structure Coordinates232Part6 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord129 : x 129 = ((A 0 4).leading:ℚ)
  coord135 : x 135 = (0:ℚ)
  coord141 : x 141 = (0:ℚ)
  coord147 : x 147 = ((A 0 5).leading:ℚ)
  coord153 : x 153 = (0:ℚ)
  coord159 : x 159 = (0:ℚ)
  coord165 : x 165 = ((A 0 6).leading:ℚ)
  coord171 : x 171 = (0:ℚ)

structure Coordinates232Part7 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord177 : x 177 = (0:ℚ)
  coord181 : x 181 = (nc (nodePaletteIndex 0):ℚ)
  coord182 : x 182 = (nc (nodePaletteIndex 1):ℚ)
  coord183 : x 183 = (nc (nodePaletteIndex 2):ℚ)
  coord184 : x 184 = (nc (nodePaletteIndex 3):ℚ)
  coord185 : x 185 = (nc (nodePaletteIndex 4):ℚ)
  coord186 : x 186 = (nc (nodePaletteIndex 5):ℚ)
  coord187 : x 187 = (nc (nodePaletteIndex 6):ℚ)

structure Coordinates232Part8 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord188 : x 188 = (nc (nodePaletteIndex 7):ℚ)
  coord189 : x 189 = (nc (nodePaletteIndex 8):ℚ)
  coord190 : x 190 = (nc (nodePaletteIndex 9):ℚ)
  coord191 : x 191 = (nc (nodePaletteIndex 10):ℚ)
  coord192 : x 192 = (nc (nodePaletteIndex 11):ℚ)
  coord193 : x 193 = (nc (nodePaletteIndex 12):ℚ)
  coord194 : x 194 = (nc (nodePaletteIndex 13):ℚ)
  coord195 : x 195 = (nc (nodePaletteIndex 14):ℚ)

structure Coordinates232Part9 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord196 : x 196 = (nc (nodePaletteIndex 15):ℚ)
  coord197 : x 197 = (nc (nodePaletteIndex 16):ℚ)
  coord198 : x 198 = (nc (nodePaletteIndex 17):ℚ)
  coord199 : x 199 = (nc (nodePaletteIndex 18):ℚ)
  coord200 : x 200 = (nc (nodePaletteIndex 19):ℚ)
  coord201 : x 201 = (nc (nodePaletteIndex 20):ℚ)
  coord202 : x 202 = (nc (nodePaletteIndex 21):ℚ)
  coord204 : x 204 = ((nodeBig 0).leading:ℚ)

structure Coordinates232Part10 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord209 : x 209 = ((A 1 0).leading:ℚ)
  coord215 : x 215 = ((A 1 1).leading:ℚ)
  coord221 : x 221 = (0:ℚ)
  coord227 : x 227 = (0:ℚ)
  coord233 : x 233 = ((A 1 2).leading:ℚ)
  coord239 : x 239 = (0:ℚ)
  coord245 : x 245 = (0:ℚ)
  coord251 : x 251 = ((A 1 3).leading:ℚ)

structure Coordinates232Part11 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord257 : x 257 = (0:ℚ)
  coord263 : x 263 = (0:ℚ)
  coord269 : x 269 = ((A 1 4).leading:ℚ)
  coord275 : x 275 = (0:ℚ)
  coord281 : x 281 = (0:ℚ)
  coord287 : x 287 = ((A 1 5).leading:ℚ)
  coord293 : x 293 = (0:ℚ)
  coord299 : x 299 = (0:ℚ)

structure Coordinates232Part12 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord305 : x 305 = ((A 1 6).leading:ℚ)
  coord311 : x 311 = (0:ℚ)
  coord317 : x 317 = (0:ℚ)
  coord321 : x 321 = (nc (nodePaletteIndex 22):ℚ)
  coord322 : x 322 = (nc (nodePaletteIndex 23):ℚ)
  coord323 : x 323 = (nc (nodePaletteIndex 24):ℚ)
  coord324 : x 324 = (nc (nodePaletteIndex 25):ℚ)
  coord325 : x 325 = (nc (nodePaletteIndex 26):ℚ)

structure Coordinates232Part13 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord326 : x 326 = (nc (nodePaletteIndex 27):ℚ)
  coord327 : x 327 = (nc (nodePaletteIndex 28):ℚ)
  coord328 : x 328 = (nc (nodePaletteIndex 29):ℚ)
  coord329 : x 329 = (nc (nodePaletteIndex 30):ℚ)
  coord330 : x 330 = (nc (nodePaletteIndex 31):ℚ)
  coord331 : x 331 = (nc (nodePaletteIndex 32):ℚ)
  coord332 : x 332 = (nc (nodePaletteIndex 33):ℚ)
  coord333 : x 333 = (nc (nodePaletteIndex 34):ℚ)

structure Coordinates232Part14 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord334 : x 334 = (nc (nodePaletteIndex 35):ℚ)
  coord335 : x 335 = (nc (nodePaletteIndex 36):ℚ)
  coord336 : x 336 = (nc (nodePaletteIndex 37):ℚ)
  coord337 : x 337 = (nc (nodePaletteIndex 38):ℚ)
  coord338 : x 338 = (nc (nodePaletteIndex 39):ℚ)
  coord339 : x 339 = (nc (nodePaletteIndex 40):ℚ)
  coord340 : x 340 = (nc (nodePaletteIndex 41):ℚ)
  coord341 : x 341 = (nc (nodePaletteIndex 42):ℚ)

structure Coordinates232Part15 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord342 : x 342 = (nc (nodePaletteIndex 43):ℚ)
  coord343 : x 343 = (nc (nodePaletteIndex 44):ℚ)
  coord345 : x 345 = ((nodeBig 1).leading:ℚ)
  coord348 : x 348 = (0:ℚ)
  coord351 : x 351 = ((A 2 0).leading:ℚ)
  coord357 : x 357 = ((A 2 1).leading:ℚ)
  coord363 : x 363 = (0:ℚ)
  coord369 : x 369 = (0:ℚ)

structure Coordinates232Part16 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord375 : x 375 = ((A 2 2).leading:ℚ)
  coord381 : x 381 = (0:ℚ)
  coord387 : x 387 = (0:ℚ)
  coord393 : x 393 = ((A 2 3).leading:ℚ)
  coord399 : x 399 = (0:ℚ)
  coord405 : x 405 = (0:ℚ)
  coord411 : x 411 = ((A 2 4).leading:ℚ)
  coord417 : x 417 = (0:ℚ)

structure Coordinates232Part17 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord423 : x 423 = (0:ℚ)
  coord429 : x 429 = ((A 2 5).leading:ℚ)
  coord435 : x 435 = (0:ℚ)
  coord441 : x 441 = (0:ℚ)
  coord447 : x 447 = ((A 2 6).leading:ℚ)
  coord453 : x 453 = (0:ℚ)
  coord459 : x 459 = (0:ℚ)
  coord463 : x 463 = (nc (nodePaletteIndex 45):ℚ)

structure Coordinates232Part18 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord464 : x 464 = (nc (nodePaletteIndex 46):ℚ)
  coord465 : x 465 = (nc (nodePaletteIndex 47):ℚ)
  coord466 : x 466 = (nc (nodePaletteIndex 48):ℚ)
  coord467 : x 467 = (nc (nodePaletteIndex 49):ℚ)
  coord468 : x 468 = (nc (nodePaletteIndex 50):ℚ)
  coord469 : x 469 = (nc (nodePaletteIndex 51):ℚ)
  coord470 : x 470 = (nc (nodePaletteIndex 52):ℚ)
  coord471 : x 471 = (nc (nodePaletteIndex 53):ℚ)

structure Coordinates232Part19 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord472 : x 472 = (nc (nodePaletteIndex 54):ℚ)
  coord473 : x 473 = (nc (nodePaletteIndex 55):ℚ)
  coord474 : x 474 = (nc (nodePaletteIndex 56):ℚ)
  coord475 : x 475 = (nc (nodePaletteIndex 57):ℚ)
  coord476 : x 476 = (nc (nodePaletteIndex 58):ℚ)
  coord477 : x 477 = (nc (nodePaletteIndex 59):ℚ)
  coord478 : x 478 = (nc (nodePaletteIndex 60):ℚ)
  coord479 : x 479 = (nc (nodePaletteIndex 61):ℚ)

structure Coordinates232Part20 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  coord480 : x 480 = (nc (nodePaletteIndex 62):ℚ)
  coord481 : x 481 = (nc (nodePaletteIndex 63):ℚ)
  coord482 : x 482 = (nc (nodePaletteIndex 64):ℚ)
  coord483 : x 483 = (nc (nodePaletteIndex 65):ℚ)
  coord485 : x 485 = ((nodeBig 2).leading:ℚ)
  coord488 : x 488 = (0:ℚ)

structure Coordinates232 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    : Prop where
  part0 : Coordinates232Part0 x E A pc nc big nodeBig alpha arest
  part1 : Coordinates232Part1 x E A pc nc big nodeBig alpha arest
  part2 : Coordinates232Part2 x E A pc nc big nodeBig alpha arest
  part3 : Coordinates232Part3 x E A pc nc big nodeBig alpha arest
  part4 : Coordinates232Part4 x E A pc nc big nodeBig alpha arest
  part5 : Coordinates232Part5 x E A pc nc big nodeBig alpha arest
  part6 : Coordinates232Part6 x E A pc nc big nodeBig alpha arest
  part7 : Coordinates232Part7 x E A pc nc big nodeBig alpha arest
  part8 : Coordinates232Part8 x E A pc nc big nodeBig alpha arest
  part9 : Coordinates232Part9 x E A pc nc big nodeBig alpha arest
  part10 : Coordinates232Part10 x E A pc nc big nodeBig alpha arest
  part11 : Coordinates232Part11 x E A pc nc big nodeBig alpha arest
  part12 : Coordinates232Part12 x E A pc nc big nodeBig alpha arest
  part13 : Coordinates232Part13 x E A pc nc big nodeBig alpha arest
  part14 : Coordinates232Part14 x E A pc nc big nodeBig alpha arest
  part15 : Coordinates232Part15 x E A pc nc big nodeBig alpha arest
  part16 : Coordinates232Part16 x E A pc nc big nodeBig alpha arest
  part17 : Coordinates232Part17 x E A pc nc big nodeBig alpha arest
  part18 : Coordinates232Part18 x E A pc nc big nodeBig alpha arest
  part19 : Coordinates232Part19 x E A pc nc big nodeBig alpha arest
  part20 : Coordinates232Part20 x E A pc nc big nodeBig alpha arest

theorem shapeArithmetic232
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    (h0 : (alpha:ℤ)=(∑ j,(E j).leading)+(∑ k,∑ c,(A k c).leading)+(∑ i,(exteriorPalette i).leading*(pc i:ℤ))+big.leading+(∑ i,(nodePalette.get i).leading*(nc i:ℤ))+(∑ k,(nodeBig k).leading)+arest)
    : ((alpha:ℚ) = (((E 0).leading:ℚ) + ((E 1).leading:ℚ) + ((E 2).leading:ℚ) + ((A 0 0).leading:ℚ) + ((A 0 1).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 2).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 3).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 4).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 5).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 6).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 0).leading:ℚ) + ((A 1 1).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 2).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 3).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 4).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 5).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 6).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 0).leading:ℚ) + ((A 2 1).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 2).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 3).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 4).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 5).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 6).leading:ℚ) + (0:ℚ) + (0:ℚ) + ((3 : ℚ) * (pc 0:ℚ)) + ((4 : ℚ) * (pc 1:ℚ)) + ((3 : ℚ) * (pc 2:ℚ)) + ((6 : ℚ) * (pc 3:ℚ)) + ((6 : ℚ) * (pc 4:ℚ)) + ((7 : ℚ) * (pc 5:ℚ)) + ((9 : ℚ) * (pc 6:ℚ)) + ((10 : ℚ) * (pc 7:ℚ)) + ((9 : ℚ) * (pc 8:ℚ)) + ((12 : ℚ) * (pc 9:ℚ)) + ((11 : ℚ) * (pc 10:ℚ)) + ((15 : ℚ) * (pc 11:ℚ)) + ((16 : ℚ) * (pc 12:ℚ)) + ((15 : ℚ) * (pc 13:ℚ)) + ((18 : ℚ) * (pc 14:ℚ)) + ((17 : ℚ) * (pc 15:ℚ)) + ((20 : ℚ) * (pc 16:ℚ)) + ((20 : ℚ) * (pc 17:ℚ)) + ((21 : ℚ) * (pc 18:ℚ)) + ((24 : ℚ) * (pc 19:ℚ)) + ((23 : ℚ) * (pc 20:ℚ)) + ((26 : ℚ) * (pc 21:ℚ)) + ((26 : ℚ) * (pc 22:ℚ)) + ((27 : ℚ) * (pc 23:ℚ)) + ((29 : ℚ) * (pc 24:ℚ)) + ((30 : ℚ) * (pc 25:ℚ)) + ((29 : ℚ) * (pc 26:ℚ)) + ((32 : ℚ) * (pc 27:ℚ)) + ((31 : ℚ) * (pc 28:ℚ)) + ((35 : ℚ) * (pc 29:ℚ)) + ((36 : ℚ) * (pc 30:ℚ)) + ((35 : ℚ) * (pc 31:ℚ)) + (big.leading:ℚ) + ((4 : ℚ) * (nc (nodePaletteIndex 0):ℚ)) + ((7 : ℚ) * (nc (nodePaletteIndex 1):ℚ)) + ((8 : ℚ) * (nc (nodePaletteIndex 2):ℚ)) + ((10 : ℚ) * (nc (nodePaletteIndex 3):ℚ)) + ((11 : ℚ) * (nc (nodePaletteIndex 4):ℚ)) + ((12 : ℚ) * (nc (nodePaletteIndex 5):ℚ)) + ((12 : ℚ) * (nc (nodePaletteIndex 6):ℚ)) + ((15 : ℚ) * (nc (nodePaletteIndex 7):ℚ)) + ((16 : ℚ) * (nc (nodePaletteIndex 8):ℚ)) + ((18 : ℚ) * (nc (nodePaletteIndex 9):ℚ)) + ((19 : ℚ) * (nc (nodePaletteIndex 10):ℚ)) + ((20 : ℚ) * (nc (nodePaletteIndex 11):ℚ)) + ((20 : ℚ) * (nc (nodePaletteIndex 12):ℚ)) + ((24 : ℚ) * (nc (nodePaletteIndex 13):ℚ)) + ((27 : ℚ) * (nc (nodePaletteIndex 14):ℚ)) + ((28 : ℚ) * (nc (nodePaletteIndex 15):ℚ)) + ((30 : ℚ) * (nc (nodePaletteIndex 16):ℚ)) + ((31 : ℚ) * (nc (nodePaletteIndex 17):ℚ)) + ((32 : ℚ) * (nc (nodePaletteIndex 18):ℚ)) + ((32 : ℚ) * (nc (nodePaletteIndex 19):ℚ)) + ((35 : ℚ) * (nc (nodePaletteIndex 20):ℚ)) + ((36 : ℚ) * (nc (nodePaletteIndex 21):ℚ)) + ((nodeBig 0).leading:ℚ) + ((2 : ℚ) * (nc (nodePaletteIndex 22):ℚ)) + ((3 : ℚ) * (nc (nodePaletteIndex 23):ℚ)) + ((5 : ℚ) * (nc (nodePaletteIndex 24):ℚ)) + ((8 : ℚ) * (nc (nodePaletteIndex 25):ℚ)) + ((9 : ℚ) * (nc (nodePaletteIndex 26):ℚ)) + ((11 : ℚ) * (nc (nodePaletteIndex 27):ℚ)) + ((12 : ℚ) * (nc (nodePaletteIndex 28):ℚ)) + ((13 : ℚ) * (nc (nodePaletteIndex 29):ℚ)) + ((13 : ℚ) * (nc (nodePaletteIndex 30):ℚ)) + ((16 : ℚ) * (nc (nodePaletteIndex 31):ℚ)) + ((17 : ℚ) * (nc (nodePaletteIndex 32):ℚ)) + ((20 : ℚ) * (nc (nodePaletteIndex 33):ℚ)) + ((21 : ℚ) * (nc (nodePaletteIndex 34):ℚ)) + ((23 : ℚ) * (nc (nodePaletteIndex 35):ℚ)) + ((24 : ℚ) * (nc (nodePaletteIndex 36):ℚ)) + ((25 : ℚ) * (nc (nodePaletteIndex 37):ℚ)) + ((25 : ℚ) * (nc (nodePaletteIndex 38):ℚ)) + ((28 : ℚ) * (nc (nodePaletteIndex 39):ℚ)) + ((29 : ℚ) * (nc (nodePaletteIndex 40):ℚ)) + ((31 : ℚ) * (nc (nodePaletteIndex 41):ℚ)) + ((32 : ℚ) * (nc (nodePaletteIndex 42):ℚ)) + ((33 : ℚ) * (nc (nodePaletteIndex 43):ℚ)) + ((33 : ℚ) * (nc (nodePaletteIndex 44):ℚ)) + ((nodeBig 1).leading:ℚ) + (0:ℚ) + (nc (nodePaletteIndex 45):ℚ) + ((5 : ℚ) * (nc (nodePaletteIndex 46):ℚ)) + ((8 : ℚ) * (nc (nodePaletteIndex 47):ℚ)) + ((9 : ℚ) * (nc (nodePaletteIndex 48):ℚ)) + ((11 : ℚ) * (nc (nodePaletteIndex 49):ℚ)) + ((12 : ℚ) * (nc (nodePaletteIndex 50):ℚ)) + ((13 : ℚ) * (nc (nodePaletteIndex 51):ℚ)) + ((13 : ℚ) * (nc (nodePaletteIndex 52):ℚ)) + ((16 : ℚ) * (nc (nodePaletteIndex 53):ℚ)) + ((17 : ℚ) * (nc (nodePaletteIndex 54):ℚ)) + ((19 : ℚ) * (nc (nodePaletteIndex 55):ℚ)) + ((20 : ℚ) * (nc (nodePaletteIndex 56):ℚ)) + ((21 : ℚ) * (nc (nodePaletteIndex 57):ℚ)) + ((21 : ℚ) * (nc (nodePaletteIndex 58):ℚ)) + ((25 : ℚ) * (nc (nodePaletteIndex 59):ℚ)) + ((28 : ℚ) * (nc (nodePaletteIndex 60):ℚ)) + ((29 : ℚ) * (nc (nodePaletteIndex 61):ℚ)) + ((31 : ℚ) * (nc (nodePaletteIndex 62):ℚ)) + ((32 : ℚ) * (nc (nodePaletteIndex 63):ℚ)) + ((33 : ℚ) * (nc (nodePaletteIndex 64):ℚ)) + ((33 : ℚ) * (nc (nodePaletteIndex 65):ℚ)) + ((nodeBig 2).leading:ℚ) + (0:ℚ) + (arest:ℚ))) := by
  have q0 := congrArg (fun x : ℤ => (x:ℚ)) h0
  try rw [sum_nodePalette] at q0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  simp only [j0PaletteLeading0,j0PaletteLeading1,j0PaletteLeading2,j0PaletteLeading3,j0PaletteLeading4,j0PaletteLeading5,j0PaletteLeading6,j0PaletteLeading7,j0PaletteLeading8,j0PaletteLeading9,j0PaletteLeading10,j0PaletteLeading11,j0PaletteLeading12,j0PaletteLeading13,j0PaletteLeading14,j0PaletteLeading15,j0PaletteLeading16,j0PaletteLeading17,j0PaletteLeading18,j0PaletteLeading19,j0PaletteLeading20,j0PaletteLeading21,j0PaletteLeading22,j0PaletteLeading23,j0PaletteLeading24,j0PaletteLeading25,j0PaletteLeading26,j0PaletteLeading27,j0PaletteLeading28,j0PaletteLeading29,j0PaletteLeading30,j0PaletteLeading31,j0PaletteLeading32,j0PaletteLeading33,j0PaletteLeading34,j0PaletteLeading35,j0PaletteLeading36,j0PaletteLeading37,j0PaletteLeading38,j0PaletteLeading39,j0PaletteLeading40,j0PaletteLeading41,j0PaletteLeading42,j0PaletteLeading43,j0PaletteLeading44,j0PaletteLeading45,j0PaletteLeading46,j0PaletteLeading47,j0PaletteLeading48,j0PaletteLeading49,j0PaletteLeading50,j0PaletteLeading51,j0PaletteLeading52,j0PaletteLeading53,j0PaletteLeading54,j0PaletteLeading55,j0PaletteLeading56,j0PaletteLeading57,j0PaletteLeading58,j0PaletteLeading59,j0PaletteLeading60,j0PaletteLeading61,j0PaletteLeading62,j0PaletteLeading63,j0PaletteLeading64,j0PaletteLeading65,j0PaletteLeading66,j0PaletteLeading67,j0PaletteLeading68,j0PaletteLeading69,j0PaletteLeading70,j0PaletteLeading71,j0PaletteLeading72,j0PaletteLeading73,j0PaletteLeading74,j0PaletteLeading75,j0PaletteLeading76,j0PaletteLeading77,j0PaletteLeading78,j0PaletteLeading79,j0PaletteLeading80,j0PaletteLeading81,j0PaletteLeading82,j0PaletteLeading83,j0PaletteLeading84,j0PaletteLeading85,j0PaletteLeading86,j0PaletteLeading87,j0PaletteLeading88,j0PaletteLeading89,j0PaletteLeading90,j0PaletteLeading91,j0PaletteLeading92,j0PaletteLeading93,j0PaletteLeading94,j0PaletteLeading95,j0PaletteLeading96,j0PaletteLeading97] at q0
  norm_num [nodeShift,nodeKindOfIndex] at q0
  push_cast at q0
  norm_num
  linarith only [q0]

theorem shape232 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    (one : x 0=1)
    (coords : Coordinates232 x E A pc nc big nodeBig alpha arest)
    (h0 : (alpha:ℤ)=(∑ j,(E j).leading)+(∑ k,∑ c,(A k c).leading)+(∑ i,(exteriorPalette i).leading*(pc i:ℤ))+big.leading+(∑ i,(nodePalette.get i).leading*(nc i:ℤ))+(∑ k,(nodeBig k).leading)+arest)
    : j0Physical.Holds x 232 := by
  apply semantic232 x one
  simp only [coords.part0.coord2,coords.part0.coord9,coords.part0.coord15,coords.part0.coord21,coords.part0.coord27,coords.part0.coord31,coords.part0.coord32,coords.part0.coord33,coords.part1.coord34,coords.part1.coord35,coords.part1.coord36,coords.part1.coord37,coords.part1.coord38,coords.part1.coord39,coords.part1.coord40,coords.part1.coord41,coords.part2.coord42,coords.part2.coord43,coords.part2.coord44,coords.part2.coord45,coords.part2.coord46,coords.part2.coord47,coords.part2.coord48,coords.part2.coord49,coords.part3.coord50,coords.part3.coord51,coords.part3.coord52,coords.part3.coord53,coords.part3.coord54,coords.part3.coord55,coords.part3.coord56,coords.part3.coord57,coords.part4.coord58,coords.part4.coord59,coords.part4.coord60,coords.part4.coord61,coords.part4.coord62,coords.part4.coord63,coords.part4.coord69,coords.part4.coord75,coords.part5.coord81,coords.part5.coord87,coords.part5.coord93,coords.part5.coord99,coords.part5.coord105,coords.part5.coord111,coords.part5.coord117,coords.part5.coord123,coords.part6.coord129,coords.part6.coord135,coords.part6.coord141,coords.part6.coord147,coords.part6.coord153,coords.part6.coord159,coords.part6.coord165,coords.part6.coord171,coords.part7.coord177,coords.part7.coord181,coords.part7.coord182,coords.part7.coord183,coords.part7.coord184,coords.part7.coord185,coords.part7.coord186,coords.part7.coord187,coords.part8.coord188,coords.part8.coord189,coords.part8.coord190,coords.part8.coord191,coords.part8.coord192,coords.part8.coord193,coords.part8.coord194,coords.part8.coord195,coords.part9.coord196,coords.part9.coord197,coords.part9.coord198,coords.part9.coord199,coords.part9.coord200,coords.part9.coord201,coords.part9.coord202,coords.part9.coord204,coords.part10.coord209,coords.part10.coord215,coords.part10.coord221,coords.part10.coord227,coords.part10.coord233,coords.part10.coord239,coords.part10.coord245,coords.part10.coord251,coords.part11.coord257,coords.part11.coord263,coords.part11.coord269,coords.part11.coord275,coords.part11.coord281,coords.part11.coord287,coords.part11.coord293,coords.part11.coord299,coords.part12.coord305,coords.part12.coord311,coords.part12.coord317,coords.part12.coord321,coords.part12.coord322,coords.part12.coord323,coords.part12.coord324,coords.part12.coord325,coords.part13.coord326,coords.part13.coord327,coords.part13.coord328,coords.part13.coord329,coords.part13.coord330,coords.part13.coord331,coords.part13.coord332,coords.part13.coord333,coords.part14.coord334,coords.part14.coord335,coords.part14.coord336,coords.part14.coord337,coords.part14.coord338,coords.part14.coord339,coords.part14.coord340,coords.part14.coord341,coords.part15.coord342,coords.part15.coord343,coords.part15.coord345,coords.part15.coord348,coords.part15.coord351,coords.part15.coord357,coords.part15.coord363,coords.part15.coord369,coords.part16.coord375,coords.part16.coord381,coords.part16.coord387,coords.part16.coord393,coords.part16.coord399,coords.part16.coord405,coords.part16.coord411,coords.part16.coord417,coords.part17.coord423,coords.part17.coord429,coords.part17.coord435,coords.part17.coord441,coords.part17.coord447,coords.part17.coord453,coords.part17.coord459,coords.part17.coord463,coords.part18.coord464,coords.part18.coord465,coords.part18.coord466,coords.part18.coord467,coords.part18.coord468,coords.part18.coord469,coords.part18.coord470,coords.part18.coord471,coords.part19.coord472,coords.part19.coord473,coords.part19.coord474,coords.part19.coord475,coords.part19.coord476,coords.part19.coord477,coords.part19.coord478,coords.part19.coord479,coords.part20.coord480,coords.part20.coord481,coords.part20.coord482,coords.part20.coord483,coords.part20.coord485,coords.part20.coord488]
  exact shapeArithmetic232 E A pc nc big nodeBig alpha arest h0

theorem packedShape232
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (alpha : ℕ)
    (arest : ℤ)
    (s2 : scalar 2 = (alpha:ℚ))
    (s9 : scalar 9 = (arest:ℚ))
    (s63 : scalar 63 = (big.leading:ℚ))
    (s204 : scalar 204 = ((nodeBig 0).leading:ℚ))
    (s345 : scalar 345 = ((nodeBig 1).leading:ℚ))
    (s348 : scalar 348 = (0:ℚ))
    (s485 : scalar 485 = ((nodeBig 2).leading:ℚ))
    (s488 : scalar 488 = (0:ℚ))
    (h0 : (alpha:ℤ)=(∑ j,(E j).leading)+(∑ k,∑ c,(A k c).leading)+(∑ i,(exteriorPalette i).leading*(pc i:ℤ))+big.leading+(∑ i,(nodePalette.get i).leading*(nc i:ℤ))+(∑ k,(nodeBig k).leading)+arest)
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 232 := by
  refine shape232 (packJ0 E A pc nc table scalar) E A pc nc big nodeBig alpha arest (packJ0_zero E A pc nc table scalar) ?_ h0
  constructor
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 2 (by decide)).trans s2
    · exact (packJ0_scalar E A pc nc table scalar 9 (by decide)).trans s9
    · exact packJ0_exterior E A pc nc table scalar 15 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 21 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 27 (by decide)
    · exact packJ0_pole E A pc nc table scalar 0
    · exact packJ0_pole E A pc nc table scalar 1
    · exact packJ0_pole E A pc nc table scalar 2
  · constructor
    · exact packJ0_pole E A pc nc table scalar 3
    · exact packJ0_pole E A pc nc table scalar 4
    · exact packJ0_pole E A pc nc table scalar 5
    · exact packJ0_pole E A pc nc table scalar 6
    · exact packJ0_pole E A pc nc table scalar 7
    · exact packJ0_pole E A pc nc table scalar 8
    · exact packJ0_pole E A pc nc table scalar 9
    · exact packJ0_pole E A pc nc table scalar 10
  · constructor
    · exact packJ0_pole E A pc nc table scalar 11
    · exact packJ0_pole E A pc nc table scalar 12
    · exact packJ0_pole E A pc nc table scalar 13
    · exact packJ0_pole E A pc nc table scalar 14
    · exact packJ0_pole E A pc nc table scalar 15
    · exact packJ0_pole E A pc nc table scalar 16
    · exact packJ0_pole E A pc nc table scalar 17
    · exact packJ0_pole E A pc nc table scalar 18
  · constructor
    · exact packJ0_pole E A pc nc table scalar 19
    · exact packJ0_pole E A pc nc table scalar 20
    · exact packJ0_pole E A pc nc table scalar 21
    · exact packJ0_pole E A pc nc table scalar 22
    · exact packJ0_pole E A pc nc table scalar 23
    · exact packJ0_pole E A pc nc table scalar 24
    · exact packJ0_pole E A pc nc table scalar 25
    · exact packJ0_pole E A pc nc table scalar 26
  · constructor
    · exact packJ0_pole E A pc nc table scalar 27
    · exact packJ0_pole E A pc nc table scalar 28
    · exact packJ0_pole E A pc nc table scalar 29
    · exact packJ0_pole E A pc nc table scalar 30
    · exact packJ0_pole E A pc nc table scalar 31
    · exact (packJ0_scalar E A pc nc table scalar 63 (by decide)).trans s63
    · exact packJ0_node E A pc nc table scalar 69 (by decide)
    · exact packJ0_node E A pc nc table scalar 75 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 81 (by decide)
    · exact packJ0_node E A pc nc table scalar 87 (by decide)
    · exact packJ0_node E A pc nc table scalar 93 (by decide)
    · exact packJ0_node E A pc nc table scalar 99 (by decide)
    · exact packJ0_node E A pc nc table scalar 105 (by decide)
    · exact packJ0_node E A pc nc table scalar 111 (by decide)
    · exact packJ0_node E A pc nc table scalar 117 (by decide)
    · exact packJ0_node E A pc nc table scalar 123 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 129 (by decide)
    · exact packJ0_node E A pc nc table scalar 135 (by decide)
    · exact packJ0_node E A pc nc table scalar 141 (by decide)
    · exact packJ0_node E A pc nc table scalar 147 (by decide)
    · exact packJ0_node E A pc nc table scalar 153 (by decide)
    · exact packJ0_node E A pc nc table scalar 159 (by decide)
    · exact packJ0_node E A pc nc table scalar 165 (by decide)
    · exact packJ0_node E A pc nc table scalar 171 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 177 (by decide)
    · exact packJ0_pole E A pc nc table scalar 32
    · exact packJ0_pole E A pc nc table scalar 33
    · exact packJ0_pole E A pc nc table scalar 34
    · exact packJ0_pole E A pc nc table scalar 35
    · exact packJ0_pole E A pc nc table scalar 36
    · exact packJ0_pole E A pc nc table scalar 37
    · exact packJ0_pole E A pc nc table scalar 38
  · constructor
    · exact packJ0_pole E A pc nc table scalar 39
    · exact packJ0_pole E A pc nc table scalar 40
    · exact packJ0_pole E A pc nc table scalar 41
    · exact packJ0_pole E A pc nc table scalar 42
    · exact packJ0_pole E A pc nc table scalar 43
    · exact packJ0_pole E A pc nc table scalar 44
    · exact packJ0_pole E A pc nc table scalar 45
    · exact packJ0_pole E A pc nc table scalar 46
  · constructor
    · exact packJ0_pole E A pc nc table scalar 47
    · exact packJ0_pole E A pc nc table scalar 48
    · exact packJ0_pole E A pc nc table scalar 49
    · exact packJ0_pole E A pc nc table scalar 50
    · exact packJ0_pole E A pc nc table scalar 51
    · exact packJ0_pole E A pc nc table scalar 52
    · exact packJ0_pole E A pc nc table scalar 53
    · exact (packJ0_scalar E A pc nc table scalar 204 (by decide)).trans s204
  · constructor
    · exact packJ0_node E A pc nc table scalar 209 (by decide)
    · exact packJ0_node E A pc nc table scalar 215 (by decide)
    · exact packJ0_node E A pc nc table scalar 221 (by decide)
    · exact packJ0_node E A pc nc table scalar 227 (by decide)
    · exact packJ0_node E A pc nc table scalar 233 (by decide)
    · exact packJ0_node E A pc nc table scalar 239 (by decide)
    · exact packJ0_node E A pc nc table scalar 245 (by decide)
    · exact packJ0_node E A pc nc table scalar 251 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 257 (by decide)
    · exact packJ0_node E A pc nc table scalar 263 (by decide)
    · exact packJ0_node E A pc nc table scalar 269 (by decide)
    · exact packJ0_node E A pc nc table scalar 275 (by decide)
    · exact packJ0_node E A pc nc table scalar 281 (by decide)
    · exact packJ0_node E A pc nc table scalar 287 (by decide)
    · exact packJ0_node E A pc nc table scalar 293 (by decide)
    · exact packJ0_node E A pc nc table scalar 299 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 305 (by decide)
    · exact packJ0_node E A pc nc table scalar 311 (by decide)
    · exact packJ0_node E A pc nc table scalar 317 (by decide)
    · exact packJ0_pole E A pc nc table scalar 54
    · exact packJ0_pole E A pc nc table scalar 55
    · exact packJ0_pole E A pc nc table scalar 56
    · exact packJ0_pole E A pc nc table scalar 57
    · exact packJ0_pole E A pc nc table scalar 58
  · constructor
    · exact packJ0_pole E A pc nc table scalar 59
    · exact packJ0_pole E A pc nc table scalar 60
    · exact packJ0_pole E A pc nc table scalar 61
    · exact packJ0_pole E A pc nc table scalar 62
    · exact packJ0_pole E A pc nc table scalar 63
    · exact packJ0_pole E A pc nc table scalar 64
    · exact packJ0_pole E A pc nc table scalar 65
    · exact packJ0_pole E A pc nc table scalar 66
  · constructor
    · exact packJ0_pole E A pc nc table scalar 67
    · exact packJ0_pole E A pc nc table scalar 68
    · exact packJ0_pole E A pc nc table scalar 69
    · exact packJ0_pole E A pc nc table scalar 70
    · exact packJ0_pole E A pc nc table scalar 71
    · exact packJ0_pole E A pc nc table scalar 72
    · exact packJ0_pole E A pc nc table scalar 73
    · exact packJ0_pole E A pc nc table scalar 74
  · constructor
    · exact packJ0_pole E A pc nc table scalar 75
    · exact packJ0_pole E A pc nc table scalar 76
    · exact (packJ0_scalar E A pc nc table scalar 345 (by decide)).trans s345
    · exact (packJ0_scalar E A pc nc table scalar 348 (by decide)).trans s348
    · exact packJ0_node E A pc nc table scalar 351 (by decide)
    · exact packJ0_node E A pc nc table scalar 357 (by decide)
    · exact packJ0_node E A pc nc table scalar 363 (by decide)
    · exact packJ0_node E A pc nc table scalar 369 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 375 (by decide)
    · exact packJ0_node E A pc nc table scalar 381 (by decide)
    · exact packJ0_node E A pc nc table scalar 387 (by decide)
    · exact packJ0_node E A pc nc table scalar 393 (by decide)
    · exact packJ0_node E A pc nc table scalar 399 (by decide)
    · exact packJ0_node E A pc nc table scalar 405 (by decide)
    · exact packJ0_node E A pc nc table scalar 411 (by decide)
    · exact packJ0_node E A pc nc table scalar 417 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 423 (by decide)
    · exact packJ0_node E A pc nc table scalar 429 (by decide)
    · exact packJ0_node E A pc nc table scalar 435 (by decide)
    · exact packJ0_node E A pc nc table scalar 441 (by decide)
    · exact packJ0_node E A pc nc table scalar 447 (by decide)
    · exact packJ0_node E A pc nc table scalar 453 (by decide)
    · exact packJ0_node E A pc nc table scalar 459 (by decide)
    · exact packJ0_pole E A pc nc table scalar 77
  · constructor
    · exact packJ0_pole E A pc nc table scalar 78
    · exact packJ0_pole E A pc nc table scalar 79
    · exact packJ0_pole E A pc nc table scalar 80
    · exact packJ0_pole E A pc nc table scalar 81
    · exact packJ0_pole E A pc nc table scalar 82
    · exact packJ0_pole E A pc nc table scalar 83
    · exact packJ0_pole E A pc nc table scalar 84
    · exact packJ0_pole E A pc nc table scalar 85
  · constructor
    · exact packJ0_pole E A pc nc table scalar 86
    · exact packJ0_pole E A pc nc table scalar 87
    · exact packJ0_pole E A pc nc table scalar 88
    · exact packJ0_pole E A pc nc table scalar 89
    · exact packJ0_pole E A pc nc table scalar 90
    · exact packJ0_pole E A pc nc table scalar 91
    · exact packJ0_pole E A pc nc table scalar 92
    · exact packJ0_pole E A pc nc table scalar 93
  · constructor
    · exact packJ0_pole E A pc nc table scalar 94
    · exact packJ0_pole E A pc nc table scalar 95
    · exact packJ0_pole E A pc nc table scalar 96
    · exact packJ0_pole E A pc nc table scalar 97
    · exact (packJ0_scalar E A pc nc table scalar 485 (by decide)).trans s485
    · exact (packJ0_scalar E A pc nc table scalar 488 (by decide)).trans s488

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow232 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 232 := by
  rw [B.assignment_packed]
  refine packedShape232 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates (exteriorBigTotals data) (nodeBigTotals data) (D.gj 2).natDegree B.leftoverLeading  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ (by simpa only [J0Ledger.representedLeading] using B.leading_balance)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart11

-- merged module BetaKernelJ0ActualGlobalPart12
section Merged_BetaKernelJ0ActualGlobalPart12
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly B6407BetaMarked BetaKernel.Table
open BetaKernelJ0PhysicalRows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 9500
set_option maxHeartbeats 5200000
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] NodeRootAssignment.totals ExteriorRootAssignment.totals J0Ledger.assignment
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem semantic235 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 11) = ((x 18) + (x 24) + (x 30) + (x 72) + (x 78) + (x 84) + (x 90) + (x 96) + (x 102) + (x 108) + (x 114) + (x 120) + (x 126) + (x 132) + (x 138) + (x 144) + (x 150) + (x 156) + (x 162) + (x 168) + (x 174) + (x 180) + (x 212) + (x 218) + (x 224) + (x 230) + (x 236) + (x 242) + (x 248) + (x 254) + (x 260) + (x 266) + (x 272) + (x 278) + (x 284) + (x 290) + (x 296) + (x 302) + (x 308) + (x 314) + (x 320) + (x 354) + (x 360) + (x 366) + (x 372) + (x 378) + (x 384) + (x 390) + (x 396) + (x 402) + (x 408) + (x 414) + (x 420) + (x 426) + (x 432) + (x 438) + (x 444) + (x 450) + (x 456) + (x 462) + (x 8) + ((-1 : ℚ) * (x 31)) + ((-1 : ℚ) * (x 32)) + ((-1 : ℚ) * (x 33)) + ((-2 : ℚ) * (x 34)) + ((-2 : ℚ) * (x 35)) + ((-2 : ℚ) * (x 36)) + ((-3 : ℚ) * (x 37)) + ((-3 : ℚ) * (x 38)) + ((-3 : ℚ) * (x 39)) + ((-4 : ℚ) * (x 40)) + ((-4 : ℚ) * (x 41)) + ((-5 : ℚ) * (x 42)) + ((-5 : ℚ) * (x 43)) + ((-5 : ℚ) * (x 44)) + ((-6 : ℚ) * (x 45)) + ((-6 : ℚ) * (x 46)) + ((-7 : ℚ) * (x 47)) + ((-7 : ℚ) * (x 48)) + ((-7 : ℚ) * (x 49)) + ((-8 : ℚ) * (x 50)) + ((-8 : ℚ) * (x 51)) + ((-9 : ℚ) * (x 52)) + ((-9 : ℚ) * (x 53)) + ((-9 : ℚ) * (x 54)) + ((-10 : ℚ) * (x 55)) + ((-10 : ℚ) * (x 56)) + ((-10 : ℚ) * (x 57)) + ((-11 : ℚ) * (x 58)) + ((-11 : ℚ) * (x 59)) + ((-12 : ℚ) * (x 60)) + ((-12 : ℚ) * (x 61)) + ((-12 : ℚ) * (x 62)) + ((-1 : ℚ) * (x 65)) + ((-1 : ℚ) * (x 181)) + ((-2 : ℚ) * (x 182)) + ((-2 : ℚ) * (x 183)) + ((-3 : ℚ) * (x 184)) + ((-3 : ℚ) * (x 185)) + ((-3 : ℚ) * (x 186)) + ((-4 : ℚ) * (x 187)) + ((-5 : ℚ) * (x 188)) + ((-5 : ℚ) * (x 189)) + ((-6 : ℚ) * (x 190)) + ((-6 : ℚ) * (x 191)) + ((-6 : ℚ) * (x 192)) + ((-7 : ℚ) * (x 193)) + ((-8 : ℚ) * (x 194)) + ((-9 : ℚ) * (x 195)) + ((-9 : ℚ) * (x 196)) + ((-10 : ℚ) * (x 197)) + ((-10 : ℚ) * (x 198)) + ((-10 : ℚ) * (x 199)) + ((-11 : ℚ) * (x 200)) + ((-12 : ℚ) * (x 201)) + ((-12 : ℚ) * (x 202)) + ((-1 : ℚ) * (x 206)) + ((-1 : ℚ) * (x 321)) + ((-1 : ℚ) * (x 322)) + ((-2 : ℚ) * (x 323)) + ((-3 : ℚ) * (x 324)) + ((-3 : ℚ) * (x 325)) + ((-4 : ℚ) * (x 326)) + ((-4 : ℚ) * (x 327)) + ((-4 : ℚ) * (x 328)) + ((-5 : ℚ) * (x 329)) + ((-6 : ℚ) * (x 330)) + ((-6 : ℚ) * (x 331)) + ((-7 : ℚ) * (x 332)) + ((-7 : ℚ) * (x 333)) + ((-8 : ℚ) * (x 334)) + ((-8 : ℚ) * (x 335)) + ((-8 : ℚ) * (x 336)) + ((-9 : ℚ) * (x 337)) + ((-10 : ℚ) * (x 338)) + ((-10 : ℚ) * (x 339)) + ((-11 : ℚ) * (x 340)) + ((-11 : ℚ) * (x 341)) + ((-11 : ℚ) * (x 342)) + ((-12 : ℚ) * (x 343)) + ((-1 : ℚ) * (x 347)) + ((-1 : ℚ) * (x 463)) + ((-2 : ℚ) * (x 464)) + ((-3 : ℚ) * (x 465)) + ((-3 : ℚ) * (x 466)) + ((-4 : ℚ) * (x 467)) + ((-4 : ℚ) * (x 468)) + ((-4 : ℚ) * (x 469)) + ((-5 : ℚ) * (x 470)) + ((-6 : ℚ) * (x 471)) + ((-6 : ℚ) * (x 472)) + ((-7 : ℚ) * (x 473)) + ((-7 : ℚ) * (x 474)) + ((-7 : ℚ) * (x 475)) + ((-8 : ℚ) * (x 476)) + ((-9 : ℚ) * (x 477)) + ((-10 : ℚ) * (x 478)) + ((-10 : ℚ) * (x 479)) + ((-11 : ℚ) * (x 480)) + ((-11 : ℚ) * (x 481)) + ((-11 : ℚ) * (x 482)) + ((-12 : ℚ) * (x 483)) + ((-1 : ℚ) * (x 487))))) :
    j0Physical.Holds x 235 := by
  change r235.Holds x
  norm_num [r235,Row.Holds,Form.eval,one]
  linarith only [h]

structure Coordinates235Part0 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord8 : x 8 = (zeros:ℚ)
  coord11 : x 11 = (rho:ℚ)
  coord18 : x 18 = ((E 0).ROrder:ℚ)
  coord24 : x 24 = ((E 1).ROrder:ℚ)
  coord30 : x 30 = ((E 2).ROrder:ℚ)
  coord31 : x 31 = (pc 0:ℚ)
  coord32 : x 32 = (pc 1:ℚ)
  coord33 : x 33 = (pc 2:ℚ)

structure Coordinates235Part1 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord34 : x 34 = (pc 3:ℚ)
  coord35 : x 35 = (pc 4:ℚ)
  coord36 : x 36 = (pc 5:ℚ)
  coord37 : x 37 = (pc 6:ℚ)
  coord38 : x 38 = (pc 7:ℚ)
  coord39 : x 39 = (pc 8:ℚ)
  coord40 : x 40 = (pc 9:ℚ)
  coord41 : x 41 = (pc 10:ℚ)

structure Coordinates235Part2 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord42 : x 42 = (pc 11:ℚ)
  coord43 : x 43 = (pc 12:ℚ)
  coord44 : x 44 = (pc 13:ℚ)
  coord45 : x 45 = (pc 14:ℚ)
  coord46 : x 46 = (pc 15:ℚ)
  coord47 : x 47 = (pc 16:ℚ)
  coord48 : x 48 = (pc 17:ℚ)
  coord49 : x 49 = (pc 18:ℚ)

structure Coordinates235Part3 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord50 : x 50 = (pc 19:ℚ)
  coord51 : x 51 = (pc 20:ℚ)
  coord52 : x 52 = (pc 21:ℚ)
  coord53 : x 53 = (pc 22:ℚ)
  coord54 : x 54 = (pc 23:ℚ)
  coord55 : x 55 = (pc 24:ℚ)
  coord56 : x 56 = (pc 25:ℚ)
  coord57 : x 57 = (pc 26:ℚ)

structure Coordinates235Part4 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord58 : x 58 = (pc 27:ℚ)
  coord59 : x 59 = (pc 28:ℚ)
  coord60 : x 60 = (pc 29:ℚ)
  coord61 : x 61 = (pc 30:ℚ)
  coord62 : x 62 = (pc 31:ℚ)
  coord65 : x 65 = (big.pole:ℚ)
  coord72 : x 72 = ((A 0 0).ROrder:ℚ)
  coord78 : x 78 = ((A 0 1).ROrder:ℚ)

structure Coordinates235Part5 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord84 : x 84 = (0:ℚ)
  coord90 : x 90 = (0:ℚ)
  coord96 : x 96 = ((A 0 2).ROrder:ℚ)
  coord102 : x 102 = (0:ℚ)
  coord108 : x 108 = (0:ℚ)
  coord114 : x 114 = ((A 0 3).ROrder:ℚ)
  coord120 : x 120 = (0:ℚ)
  coord126 : x 126 = (0:ℚ)

structure Coordinates235Part6 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord132 : x 132 = ((A 0 4).ROrder:ℚ)
  coord138 : x 138 = (0:ℚ)
  coord144 : x 144 = (0:ℚ)
  coord150 : x 150 = ((A 0 5).ROrder:ℚ)
  coord156 : x 156 = (0:ℚ)
  coord162 : x 162 = (0:ℚ)
  coord168 : x 168 = ((A 0 6).ROrder:ℚ)
  coord174 : x 174 = (0:ℚ)

structure Coordinates235Part7 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord180 : x 180 = (0:ℚ)
  coord181 : x 181 = (nc (nodePaletteIndex 0):ℚ)
  coord182 : x 182 = (nc (nodePaletteIndex 1):ℚ)
  coord183 : x 183 = (nc (nodePaletteIndex 2):ℚ)
  coord184 : x 184 = (nc (nodePaletteIndex 3):ℚ)
  coord185 : x 185 = (nc (nodePaletteIndex 4):ℚ)
  coord186 : x 186 = (nc (nodePaletteIndex 5):ℚ)
  coord187 : x 187 = (nc (nodePaletteIndex 6):ℚ)

structure Coordinates235Part8 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord188 : x 188 = (nc (nodePaletteIndex 7):ℚ)
  coord189 : x 189 = (nc (nodePaletteIndex 8):ℚ)
  coord190 : x 190 = (nc (nodePaletteIndex 9):ℚ)
  coord191 : x 191 = (nc (nodePaletteIndex 10):ℚ)
  coord192 : x 192 = (nc (nodePaletteIndex 11):ℚ)
  coord193 : x 193 = (nc (nodePaletteIndex 12):ℚ)
  coord194 : x 194 = (nc (nodePaletteIndex 13):ℚ)
  coord195 : x 195 = (nc (nodePaletteIndex 14):ℚ)

structure Coordinates235Part9 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord196 : x 196 = (nc (nodePaletteIndex 15):ℚ)
  coord197 : x 197 = (nc (nodePaletteIndex 16):ℚ)
  coord198 : x 198 = (nc (nodePaletteIndex 17):ℚ)
  coord199 : x 199 = (nc (nodePaletteIndex 18):ℚ)
  coord200 : x 200 = (nc (nodePaletteIndex 19):ℚ)
  coord201 : x 201 = (nc (nodePaletteIndex 20):ℚ)
  coord202 : x 202 = (nc (nodePaletteIndex 21):ℚ)
  coord206 : x 206 = ((nodeBig 0).pole:ℚ)

structure Coordinates235Part10 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord212 : x 212 = ((A 1 0).ROrder:ℚ)
  coord218 : x 218 = ((A 1 1).ROrder:ℚ)
  coord224 : x 224 = (0:ℚ)
  coord230 : x 230 = (0:ℚ)
  coord236 : x 236 = ((A 1 2).ROrder:ℚ)
  coord242 : x 242 = (0:ℚ)
  coord248 : x 248 = (0:ℚ)
  coord254 : x 254 = ((A 1 3).ROrder:ℚ)

structure Coordinates235Part11 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord260 : x 260 = (0:ℚ)
  coord266 : x 266 = (0:ℚ)
  coord272 : x 272 = ((A 1 4).ROrder:ℚ)
  coord278 : x 278 = (0:ℚ)
  coord284 : x 284 = (0:ℚ)
  coord290 : x 290 = ((A 1 5).ROrder:ℚ)
  coord296 : x 296 = (0:ℚ)
  coord302 : x 302 = (0:ℚ)

structure Coordinates235Part12 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord308 : x 308 = ((A 1 6).ROrder:ℚ)
  coord314 : x 314 = (0:ℚ)
  coord320 : x 320 = (0:ℚ)
  coord321 : x 321 = (nc (nodePaletteIndex 22):ℚ)
  coord322 : x 322 = (nc (nodePaletteIndex 23):ℚ)
  coord323 : x 323 = (nc (nodePaletteIndex 24):ℚ)
  coord324 : x 324 = (nc (nodePaletteIndex 25):ℚ)
  coord325 : x 325 = (nc (nodePaletteIndex 26):ℚ)

structure Coordinates235Part13 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord326 : x 326 = (nc (nodePaletteIndex 27):ℚ)
  coord327 : x 327 = (nc (nodePaletteIndex 28):ℚ)
  coord328 : x 328 = (nc (nodePaletteIndex 29):ℚ)
  coord329 : x 329 = (nc (nodePaletteIndex 30):ℚ)
  coord330 : x 330 = (nc (nodePaletteIndex 31):ℚ)
  coord331 : x 331 = (nc (nodePaletteIndex 32):ℚ)
  coord332 : x 332 = (nc (nodePaletteIndex 33):ℚ)
  coord333 : x 333 = (nc (nodePaletteIndex 34):ℚ)

structure Coordinates235Part14 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord334 : x 334 = (nc (nodePaletteIndex 35):ℚ)
  coord335 : x 335 = (nc (nodePaletteIndex 36):ℚ)
  coord336 : x 336 = (nc (nodePaletteIndex 37):ℚ)
  coord337 : x 337 = (nc (nodePaletteIndex 38):ℚ)
  coord338 : x 338 = (nc (nodePaletteIndex 39):ℚ)
  coord339 : x 339 = (nc (nodePaletteIndex 40):ℚ)
  coord340 : x 340 = (nc (nodePaletteIndex 41):ℚ)
  coord341 : x 341 = (nc (nodePaletteIndex 42):ℚ)

structure Coordinates235Part15 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord342 : x 342 = (nc (nodePaletteIndex 43):ℚ)
  coord343 : x 343 = (nc (nodePaletteIndex 44):ℚ)
  coord347 : x 347 = ((nodeBig 1).pole:ℚ)
  coord354 : x 354 = ((A 2 0).ROrder:ℚ)
  coord360 : x 360 = ((A 2 1).ROrder:ℚ)
  coord366 : x 366 = (0:ℚ)
  coord372 : x 372 = (0:ℚ)
  coord378 : x 378 = ((A 2 2).ROrder:ℚ)

structure Coordinates235Part16 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord384 : x 384 = (0:ℚ)
  coord390 : x 390 = (0:ℚ)
  coord396 : x 396 = ((A 2 3).ROrder:ℚ)
  coord402 : x 402 = (0:ℚ)
  coord408 : x 408 = (0:ℚ)
  coord414 : x 414 = ((A 2 4).ROrder:ℚ)
  coord420 : x 420 = (0:ℚ)
  coord426 : x 426 = (0:ℚ)

structure Coordinates235Part17 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord432 : x 432 = ((A 2 5).ROrder:ℚ)
  coord438 : x 438 = (0:ℚ)
  coord444 : x 444 = (0:ℚ)
  coord450 : x 450 = ((A 2 6).ROrder:ℚ)
  coord456 : x 456 = (0:ℚ)
  coord462 : x 462 = (0:ℚ)
  coord463 : x 463 = (nc (nodePaletteIndex 45):ℚ)
  coord464 : x 464 = (nc (nodePaletteIndex 46):ℚ)

structure Coordinates235Part18 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord465 : x 465 = (nc (nodePaletteIndex 47):ℚ)
  coord466 : x 466 = (nc (nodePaletteIndex 48):ℚ)
  coord467 : x 467 = (nc (nodePaletteIndex 49):ℚ)
  coord468 : x 468 = (nc (nodePaletteIndex 50):ℚ)
  coord469 : x 469 = (nc (nodePaletteIndex 51):ℚ)
  coord470 : x 470 = (nc (nodePaletteIndex 52):ℚ)
  coord471 : x 471 = (nc (nodePaletteIndex 53):ℚ)
  coord472 : x 472 = (nc (nodePaletteIndex 54):ℚ)

structure Coordinates235Part19 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord473 : x 473 = (nc (nodePaletteIndex 55):ℚ)
  coord474 : x 474 = (nc (nodePaletteIndex 56):ℚ)
  coord475 : x 475 = (nc (nodePaletteIndex 57):ℚ)
  coord476 : x 476 = (nc (nodePaletteIndex 58):ℚ)
  coord477 : x 477 = (nc (nodePaletteIndex 59):ℚ)
  coord478 : x 478 = (nc (nodePaletteIndex 60):ℚ)
  coord479 : x 479 = (nc (nodePaletteIndex 61):ℚ)
  coord480 : x 480 = (nc (nodePaletteIndex 62):ℚ)

structure Coordinates235Part20 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  coord481 : x 481 = (nc (nodePaletteIndex 63):ℚ)
  coord482 : x 482 = (nc (nodePaletteIndex 64):ℚ)
  coord483 : x 483 = (nc (nodePaletteIndex 65):ℚ)
  coord487 : x 487 = ((nodeBig 2).pole:ℚ)

structure Coordinates235 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    : Prop where
  part0 : Coordinates235Part0 x E A pc nc big nodeBig rho zeros
  part1 : Coordinates235Part1 x E A pc nc big nodeBig rho zeros
  part2 : Coordinates235Part2 x E A pc nc big nodeBig rho zeros
  part3 : Coordinates235Part3 x E A pc nc big nodeBig rho zeros
  part4 : Coordinates235Part4 x E A pc nc big nodeBig rho zeros
  part5 : Coordinates235Part5 x E A pc nc big nodeBig rho zeros
  part6 : Coordinates235Part6 x E A pc nc big nodeBig rho zeros
  part7 : Coordinates235Part7 x E A pc nc big nodeBig rho zeros
  part8 : Coordinates235Part8 x E A pc nc big nodeBig rho zeros
  part9 : Coordinates235Part9 x E A pc nc big nodeBig rho zeros
  part10 : Coordinates235Part10 x E A pc nc big nodeBig rho zeros
  part11 : Coordinates235Part11 x E A pc nc big nodeBig rho zeros
  part12 : Coordinates235Part12 x E A pc nc big nodeBig rho zeros
  part13 : Coordinates235Part13 x E A pc nc big nodeBig rho zeros
  part14 : Coordinates235Part14 x E A pc nc big nodeBig rho zeros
  part15 : Coordinates235Part15 x E A pc nc big nodeBig rho zeros
  part16 : Coordinates235Part16 x E A pc nc big nodeBig rho zeros
  part17 : Coordinates235Part17 x E A pc nc big nodeBig rho zeros
  part18 : Coordinates235Part18 x E A pc nc big nodeBig rho zeros
  part19 : Coordinates235Part19 x E A pc nc big nodeBig rho zeros
  part20 : Coordinates235Part20 x E A pc nc big nodeBig rho zeros

theorem shapeArithmetic235
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    (h0 : rho=(∑ j,(E j).ROrder)+(∑ k,∑ c,(A k c).ROrder)+zeros-(∑ i,(exteriorPalette i).order*(pc i:ℤ))-big.pole+(∑ i,NodePole.rho (nodePalette.get i).pole*(nc i:ℤ))-(∑ k,(nodeBig k).pole))
    : ((rho:ℚ) = (((E 0).ROrder:ℚ) + ((E 1).ROrder:ℚ) + ((E 2).ROrder:ℚ) + ((A 0 0).ROrder:ℚ) + ((A 0 1).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 2).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 3).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 4).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 5).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 0 6).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 0).ROrder:ℚ) + ((A 1 1).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 2).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 3).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 4).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 5).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 1 6).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 0).ROrder:ℚ) + ((A 2 1).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 2).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 3).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 4).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 5).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + ((A 2 6).ROrder:ℚ) + (0:ℚ) + (0:ℚ) + (zeros:ℚ) + ((-1 : ℚ) * (pc 0:ℚ)) + ((-1 : ℚ) * (pc 1:ℚ)) + ((-1 : ℚ) * (pc 2:ℚ)) + ((-2 : ℚ) * (pc 3:ℚ)) + ((-2 : ℚ) * (pc 4:ℚ)) + ((-2 : ℚ) * (pc 5:ℚ)) + ((-3 : ℚ) * (pc 6:ℚ)) + ((-3 : ℚ) * (pc 7:ℚ)) + ((-3 : ℚ) * (pc 8:ℚ)) + ((-4 : ℚ) * (pc 9:ℚ)) + ((-4 : ℚ) * (pc 10:ℚ)) + ((-5 : ℚ) * (pc 11:ℚ)) + ((-5 : ℚ) * (pc 12:ℚ)) + ((-5 : ℚ) * (pc 13:ℚ)) + ((-6 : ℚ) * (pc 14:ℚ)) + ((-6 : ℚ) * (pc 15:ℚ)) + ((-7 : ℚ) * (pc 16:ℚ)) + ((-7 : ℚ) * (pc 17:ℚ)) + ((-7 : ℚ) * (pc 18:ℚ)) + ((-8 : ℚ) * (pc 19:ℚ)) + ((-8 : ℚ) * (pc 20:ℚ)) + ((-9 : ℚ) * (pc 21:ℚ)) + ((-9 : ℚ) * (pc 22:ℚ)) + ((-9 : ℚ) * (pc 23:ℚ)) + ((-10 : ℚ) * (pc 24:ℚ)) + ((-10 : ℚ) * (pc 25:ℚ)) + ((-10 : ℚ) * (pc 26:ℚ)) + ((-11 : ℚ) * (pc 27:ℚ)) + ((-11 : ℚ) * (pc 28:ℚ)) + ((-12 : ℚ) * (pc 29:ℚ)) + ((-12 : ℚ) * (pc 30:ℚ)) + ((-12 : ℚ) * (pc 31:ℚ)) + ((-1 : ℚ) * (big.pole:ℚ)) + ((-1 : ℚ) * (nc (nodePaletteIndex 0):ℚ)) + ((-2 : ℚ) * (nc (nodePaletteIndex 1):ℚ)) + ((-2 : ℚ) * (nc (nodePaletteIndex 2):ℚ)) + ((-3 : ℚ) * (nc (nodePaletteIndex 3):ℚ)) + ((-3 : ℚ) * (nc (nodePaletteIndex 4):ℚ)) + ((-3 : ℚ) * (nc (nodePaletteIndex 5):ℚ)) + ((-4 : ℚ) * (nc (nodePaletteIndex 6):ℚ)) + ((-5 : ℚ) * (nc (nodePaletteIndex 7):ℚ)) + ((-5 : ℚ) * (nc (nodePaletteIndex 8):ℚ)) + ((-6 : ℚ) * (nc (nodePaletteIndex 9):ℚ)) + ((-6 : ℚ) * (nc (nodePaletteIndex 10):ℚ)) + ((-6 : ℚ) * (nc (nodePaletteIndex 11):ℚ)) + ((-7 : ℚ) * (nc (nodePaletteIndex 12):ℚ)) + ((-8 : ℚ) * (nc (nodePaletteIndex 13):ℚ)) + ((-9 : ℚ) * (nc (nodePaletteIndex 14):ℚ)) + ((-9 : ℚ) * (nc (nodePaletteIndex 15):ℚ)) + ((-10 : ℚ) * (nc (nodePaletteIndex 16):ℚ)) + ((-10 : ℚ) * (nc (nodePaletteIndex 17):ℚ)) + ((-10 : ℚ) * (nc (nodePaletteIndex 18):ℚ)) + ((-11 : ℚ) * (nc (nodePaletteIndex 19):ℚ)) + ((-12 : ℚ) * (nc (nodePaletteIndex 20):ℚ)) + ((-12 : ℚ) * (nc (nodePaletteIndex 21):ℚ)) + ((-1 : ℚ) * ((nodeBig 0).pole:ℚ)) + ((-1 : ℚ) * (nc (nodePaletteIndex 22):ℚ)) + ((-1 : ℚ) * (nc (nodePaletteIndex 23):ℚ)) + ((-2 : ℚ) * (nc (nodePaletteIndex 24):ℚ)) + ((-3 : ℚ) * (nc (nodePaletteIndex 25):ℚ)) + ((-3 : ℚ) * (nc (nodePaletteIndex 26):ℚ)) + ((-4 : ℚ) * (nc (nodePaletteIndex 27):ℚ)) + ((-4 : ℚ) * (nc (nodePaletteIndex 28):ℚ)) + ((-4 : ℚ) * (nc (nodePaletteIndex 29):ℚ)) + ((-5 : ℚ) * (nc (nodePaletteIndex 30):ℚ)) + ((-6 : ℚ) * (nc (nodePaletteIndex 31):ℚ)) + ((-6 : ℚ) * (nc (nodePaletteIndex 32):ℚ)) + ((-7 : ℚ) * (nc (nodePaletteIndex 33):ℚ)) + ((-7 : ℚ) * (nc (nodePaletteIndex 34):ℚ)) + ((-8 : ℚ) * (nc (nodePaletteIndex 35):ℚ)) + ((-8 : ℚ) * (nc (nodePaletteIndex 36):ℚ)) + ((-8 : ℚ) * (nc (nodePaletteIndex 37):ℚ)) + ((-9 : ℚ) * (nc (nodePaletteIndex 38):ℚ)) + ((-10 : ℚ) * (nc (nodePaletteIndex 39):ℚ)) + ((-10 : ℚ) * (nc (nodePaletteIndex 40):ℚ)) + ((-11 : ℚ) * (nc (nodePaletteIndex 41):ℚ)) + ((-11 : ℚ) * (nc (nodePaletteIndex 42):ℚ)) + ((-11 : ℚ) * (nc (nodePaletteIndex 43):ℚ)) + ((-12 : ℚ) * (nc (nodePaletteIndex 44):ℚ)) + ((-1 : ℚ) * ((nodeBig 1).pole:ℚ)) + ((-1 : ℚ) * (nc (nodePaletteIndex 45):ℚ)) + ((-2 : ℚ) * (nc (nodePaletteIndex 46):ℚ)) + ((-3 : ℚ) * (nc (nodePaletteIndex 47):ℚ)) + ((-3 : ℚ) * (nc (nodePaletteIndex 48):ℚ)) + ((-4 : ℚ) * (nc (nodePaletteIndex 49):ℚ)) + ((-4 : ℚ) * (nc (nodePaletteIndex 50):ℚ)) + ((-4 : ℚ) * (nc (nodePaletteIndex 51):ℚ)) + ((-5 : ℚ) * (nc (nodePaletteIndex 52):ℚ)) + ((-6 : ℚ) * (nc (nodePaletteIndex 53):ℚ)) + ((-6 : ℚ) * (nc (nodePaletteIndex 54):ℚ)) + ((-7 : ℚ) * (nc (nodePaletteIndex 55):ℚ)) + ((-7 : ℚ) * (nc (nodePaletteIndex 56):ℚ)) + ((-7 : ℚ) * (nc (nodePaletteIndex 57):ℚ)) + ((-8 : ℚ) * (nc (nodePaletteIndex 58):ℚ)) + ((-9 : ℚ) * (nc (nodePaletteIndex 59):ℚ)) + ((-10 : ℚ) * (nc (nodePaletteIndex 60):ℚ)) + ((-10 : ℚ) * (nc (nodePaletteIndex 61):ℚ)) + ((-11 : ℚ) * (nc (nodePaletteIndex 62):ℚ)) + ((-11 : ℚ) * (nc (nodePaletteIndex 63):ℚ)) + ((-11 : ℚ) * (nc (nodePaletteIndex 64):ℚ)) + ((-12 : ℚ) * (nc (nodePaletteIndex 65):ℚ)) + ((-1 : ℚ) * ((nodeBig 2).pole:ℚ)))) := by
  have q0 := congrArg (fun x : ℤ => (x:ℚ)) h0
  try rw [sum_nodePalette] at q0
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66] at q0
  simp only [j0PaletteOrder0,j0PaletteOrder1,j0PaletteOrder2,j0PaletteOrder3,j0PaletteOrder4,j0PaletteOrder5,j0PaletteOrder6,j0PaletteOrder7,j0PaletteOrder8,j0PaletteOrder9,j0PaletteOrder10,j0PaletteOrder11,j0PaletteOrder12,j0PaletteOrder13,j0PaletteOrder14,j0PaletteOrder15,j0PaletteOrder16,j0PaletteOrder17,j0PaletteOrder18,j0PaletteOrder19,j0PaletteOrder20,j0PaletteOrder21,j0PaletteOrder22,j0PaletteOrder23,j0PaletteOrder24,j0PaletteOrder25,j0PaletteOrder26,j0PaletteOrder27,j0PaletteOrder28,j0PaletteOrder29,j0PaletteOrder30,j0PaletteOrder31,j0PaletteRho32,j0PaletteRho33,j0PaletteRho34,j0PaletteRho35,j0PaletteRho36,j0PaletteRho37,j0PaletteRho38,j0PaletteRho39,j0PaletteRho40,j0PaletteRho41,j0PaletteRho42,j0PaletteRho43,j0PaletteRho44,j0PaletteRho45,j0PaletteRho46,j0PaletteRho47,j0PaletteRho48,j0PaletteRho49,j0PaletteRho50,j0PaletteRho51,j0PaletteRho52,j0PaletteRho53,j0PaletteRho54,j0PaletteRho55,j0PaletteRho56,j0PaletteRho57,j0PaletteRho58,j0PaletteRho59,j0PaletteRho60,j0PaletteRho61,j0PaletteRho62,j0PaletteRho63,j0PaletteRho64,j0PaletteRho65,j0PaletteRho66,j0PaletteRho67,j0PaletteRho68,j0PaletteRho69,j0PaletteRho70,j0PaletteRho71,j0PaletteRho72,j0PaletteRho73,j0PaletteRho74,j0PaletteRho75,j0PaletteRho76,j0PaletteRho77,j0PaletteRho78,j0PaletteRho79,j0PaletteRho80,j0PaletteRho81,j0PaletteRho82,j0PaletteRho83,j0PaletteRho84,j0PaletteRho85,j0PaletteRho86,j0PaletteRho87,j0PaletteRho88,j0PaletteRho89,j0PaletteRho90,j0PaletteRho91,j0PaletteRho92,j0PaletteRho93,j0PaletteRho94,j0PaletteRho95,j0PaletteRho96,j0PaletteRho97] at q0
  norm_num [nodeShift,nodeKindOfIndex] at q0
  push_cast at q0
  norm_num
  linarith only [q0]

theorem shape235 (x : ℕ → ℚ)
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    (one : x 0=1)
    (coords : Coordinates235 x E A pc nc big nodeBig rho zeros)
    (h0 : rho=(∑ j,(E j).ROrder)+(∑ k,∑ c,(A k c).ROrder)+zeros-(∑ i,(exteriorPalette i).order*(pc i:ℤ))-big.pole+(∑ i,NodePole.rho (nodePalette.get i).pole*(nc i:ℤ))-(∑ k,(nodeBig k).pole))
    : j0Physical.Holds x 235 := by
  apply semantic235 x one
  simp only [coords.part0.coord8,coords.part0.coord11,coords.part0.coord18,coords.part0.coord24,coords.part0.coord30,coords.part0.coord31,coords.part0.coord32,coords.part0.coord33,coords.part1.coord34,coords.part1.coord35,coords.part1.coord36,coords.part1.coord37,coords.part1.coord38,coords.part1.coord39,coords.part1.coord40,coords.part1.coord41,coords.part2.coord42,coords.part2.coord43,coords.part2.coord44,coords.part2.coord45,coords.part2.coord46,coords.part2.coord47,coords.part2.coord48,coords.part2.coord49,coords.part3.coord50,coords.part3.coord51,coords.part3.coord52,coords.part3.coord53,coords.part3.coord54,coords.part3.coord55,coords.part3.coord56,coords.part3.coord57,coords.part4.coord58,coords.part4.coord59,coords.part4.coord60,coords.part4.coord61,coords.part4.coord62,coords.part4.coord65,coords.part4.coord72,coords.part4.coord78,coords.part5.coord84,coords.part5.coord90,coords.part5.coord96,coords.part5.coord102,coords.part5.coord108,coords.part5.coord114,coords.part5.coord120,coords.part5.coord126,coords.part6.coord132,coords.part6.coord138,coords.part6.coord144,coords.part6.coord150,coords.part6.coord156,coords.part6.coord162,coords.part6.coord168,coords.part6.coord174,coords.part7.coord180,coords.part7.coord181,coords.part7.coord182,coords.part7.coord183,coords.part7.coord184,coords.part7.coord185,coords.part7.coord186,coords.part7.coord187,coords.part8.coord188,coords.part8.coord189,coords.part8.coord190,coords.part8.coord191,coords.part8.coord192,coords.part8.coord193,coords.part8.coord194,coords.part8.coord195,coords.part9.coord196,coords.part9.coord197,coords.part9.coord198,coords.part9.coord199,coords.part9.coord200,coords.part9.coord201,coords.part9.coord202,coords.part9.coord206,coords.part10.coord212,coords.part10.coord218,coords.part10.coord224,coords.part10.coord230,coords.part10.coord236,coords.part10.coord242,coords.part10.coord248,coords.part10.coord254,coords.part11.coord260,coords.part11.coord266,coords.part11.coord272,coords.part11.coord278,coords.part11.coord284,coords.part11.coord290,coords.part11.coord296,coords.part11.coord302,coords.part12.coord308,coords.part12.coord314,coords.part12.coord320,coords.part12.coord321,coords.part12.coord322,coords.part12.coord323,coords.part12.coord324,coords.part12.coord325,coords.part13.coord326,coords.part13.coord327,coords.part13.coord328,coords.part13.coord329,coords.part13.coord330,coords.part13.coord331,coords.part13.coord332,coords.part13.coord333,coords.part14.coord334,coords.part14.coord335,coords.part14.coord336,coords.part14.coord337,coords.part14.coord338,coords.part14.coord339,coords.part14.coord340,coords.part14.coord341,coords.part15.coord342,coords.part15.coord343,coords.part15.coord347,coords.part15.coord354,coords.part15.coord360,coords.part15.coord366,coords.part15.coord372,coords.part15.coord378,coords.part16.coord384,coords.part16.coord390,coords.part16.coord396,coords.part16.coord402,coords.part16.coord408,coords.part16.coord414,coords.part16.coord420,coords.part16.coord426,coords.part17.coord432,coords.part17.coord438,coords.part17.coord444,coords.part17.coord450,coords.part17.coord456,coords.part17.coord462,coords.part17.coord463,coords.part17.coord464,coords.part18.coord465,coords.part18.coord466,coords.part18.coord467,coords.part18.coord468,coords.part18.coord469,coords.part18.coord470,coords.part18.coord471,coords.part18.coord472,coords.part19.coord473,coords.part19.coord474,coords.part19.coord475,coords.part19.coord476,coords.part19.coord477,coords.part19.coord478,coords.part19.coord479,coords.part19.coord480,coords.part20.coord481,coords.part20.coord482,coords.part20.coord483,coords.part20.coord487]
  exact shapeArithmetic235 E A pc nc big nodeBig rho zeros h0

theorem packedShape235
    (E : Fin 3 → ExteriorRootTotals)
    (A : Fin 3 → Fin 7 → NodeRootTotals)
    (pc : Fin 32 → ℕ)
    (nc : Fin nodePalette.length → ℕ)
    (table : Fin 49 → ℚ) (scalar : ℕ → ℚ)
    (big : BigPoleTotals)
    (nodeBig : Fin 3 → BigPoleTotals)
    (rho : ℤ)
    (zeros : ℤ)
    (s8 : scalar 8 = (zeros:ℚ))
    (s11 : scalar 11 = (rho:ℚ))
    (s65 : scalar 65 = (big.pole:ℚ))
    (s206 : scalar 206 = ((nodeBig 0).pole:ℚ))
    (s347 : scalar 347 = ((nodeBig 1).pole:ℚ))
    (s487 : scalar 487 = ((nodeBig 2).pole:ℚ))
    (h0 : rho=(∑ j,(E j).ROrder)+(∑ k,∑ c,(A k c).ROrder)+zeros-(∑ i,(exteriorPalette i).order*(pc i:ℤ))-big.pole+(∑ i,NodePole.rho (nodePalette.get i).pole*(nc i:ℤ))-(∑ k,(nodeBig k).pole))
    : j0Physical.Holds (packJ0 E A pc nc table scalar) 235 := by
  refine shape235 (packJ0 E A pc nc table scalar) E A pc nc big nodeBig rho zeros (packJ0_zero E A pc nc table scalar) ?_ h0
  constructor
  · constructor
    · exact (packJ0_scalar E A pc nc table scalar 8 (by decide)).trans s8
    · exact (packJ0_scalar E A pc nc table scalar 11 (by decide)).trans s11
    · exact packJ0_exterior E A pc nc table scalar 18 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 24 (by decide)
    · exact packJ0_exterior E A pc nc table scalar 30 (by decide)
    · exact packJ0_pole E A pc nc table scalar 0
    · exact packJ0_pole E A pc nc table scalar 1
    · exact packJ0_pole E A pc nc table scalar 2
  · constructor
    · exact packJ0_pole E A pc nc table scalar 3
    · exact packJ0_pole E A pc nc table scalar 4
    · exact packJ0_pole E A pc nc table scalar 5
    · exact packJ0_pole E A pc nc table scalar 6
    · exact packJ0_pole E A pc nc table scalar 7
    · exact packJ0_pole E A pc nc table scalar 8
    · exact packJ0_pole E A pc nc table scalar 9
    · exact packJ0_pole E A pc nc table scalar 10
  · constructor
    · exact packJ0_pole E A pc nc table scalar 11
    · exact packJ0_pole E A pc nc table scalar 12
    · exact packJ0_pole E A pc nc table scalar 13
    · exact packJ0_pole E A pc nc table scalar 14
    · exact packJ0_pole E A pc nc table scalar 15
    · exact packJ0_pole E A pc nc table scalar 16
    · exact packJ0_pole E A pc nc table scalar 17
    · exact packJ0_pole E A pc nc table scalar 18
  · constructor
    · exact packJ0_pole E A pc nc table scalar 19
    · exact packJ0_pole E A pc nc table scalar 20
    · exact packJ0_pole E A pc nc table scalar 21
    · exact packJ0_pole E A pc nc table scalar 22
    · exact packJ0_pole E A pc nc table scalar 23
    · exact packJ0_pole E A pc nc table scalar 24
    · exact packJ0_pole E A pc nc table scalar 25
    · exact packJ0_pole E A pc nc table scalar 26
  · constructor
    · exact packJ0_pole E A pc nc table scalar 27
    · exact packJ0_pole E A pc nc table scalar 28
    · exact packJ0_pole E A pc nc table scalar 29
    · exact packJ0_pole E A pc nc table scalar 30
    · exact packJ0_pole E A pc nc table scalar 31
    · exact (packJ0_scalar E A pc nc table scalar 65 (by decide)).trans s65
    · exact packJ0_node E A pc nc table scalar 72 (by decide)
    · exact packJ0_node E A pc nc table scalar 78 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 84 (by decide)
    · exact packJ0_node E A pc nc table scalar 90 (by decide)
    · exact packJ0_node E A pc nc table scalar 96 (by decide)
    · exact packJ0_node E A pc nc table scalar 102 (by decide)
    · exact packJ0_node E A pc nc table scalar 108 (by decide)
    · exact packJ0_node E A pc nc table scalar 114 (by decide)
    · exact packJ0_node E A pc nc table scalar 120 (by decide)
    · exact packJ0_node E A pc nc table scalar 126 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 132 (by decide)
    · exact packJ0_node E A pc nc table scalar 138 (by decide)
    · exact packJ0_node E A pc nc table scalar 144 (by decide)
    · exact packJ0_node E A pc nc table scalar 150 (by decide)
    · exact packJ0_node E A pc nc table scalar 156 (by decide)
    · exact packJ0_node E A pc nc table scalar 162 (by decide)
    · exact packJ0_node E A pc nc table scalar 168 (by decide)
    · exact packJ0_node E A pc nc table scalar 174 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 180 (by decide)
    · exact packJ0_pole E A pc nc table scalar 32
    · exact packJ0_pole E A pc nc table scalar 33
    · exact packJ0_pole E A pc nc table scalar 34
    · exact packJ0_pole E A pc nc table scalar 35
    · exact packJ0_pole E A pc nc table scalar 36
    · exact packJ0_pole E A pc nc table scalar 37
    · exact packJ0_pole E A pc nc table scalar 38
  · constructor
    · exact packJ0_pole E A pc nc table scalar 39
    · exact packJ0_pole E A pc nc table scalar 40
    · exact packJ0_pole E A pc nc table scalar 41
    · exact packJ0_pole E A pc nc table scalar 42
    · exact packJ0_pole E A pc nc table scalar 43
    · exact packJ0_pole E A pc nc table scalar 44
    · exact packJ0_pole E A pc nc table scalar 45
    · exact packJ0_pole E A pc nc table scalar 46
  · constructor
    · exact packJ0_pole E A pc nc table scalar 47
    · exact packJ0_pole E A pc nc table scalar 48
    · exact packJ0_pole E A pc nc table scalar 49
    · exact packJ0_pole E A pc nc table scalar 50
    · exact packJ0_pole E A pc nc table scalar 51
    · exact packJ0_pole E A pc nc table scalar 52
    · exact packJ0_pole E A pc nc table scalar 53
    · exact (packJ0_scalar E A pc nc table scalar 206 (by decide)).trans s206
  · constructor
    · exact packJ0_node E A pc nc table scalar 212 (by decide)
    · exact packJ0_node E A pc nc table scalar 218 (by decide)
    · exact packJ0_node E A pc nc table scalar 224 (by decide)
    · exact packJ0_node E A pc nc table scalar 230 (by decide)
    · exact packJ0_node E A pc nc table scalar 236 (by decide)
    · exact packJ0_node E A pc nc table scalar 242 (by decide)
    · exact packJ0_node E A pc nc table scalar 248 (by decide)
    · exact packJ0_node E A pc nc table scalar 254 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 260 (by decide)
    · exact packJ0_node E A pc nc table scalar 266 (by decide)
    · exact packJ0_node E A pc nc table scalar 272 (by decide)
    · exact packJ0_node E A pc nc table scalar 278 (by decide)
    · exact packJ0_node E A pc nc table scalar 284 (by decide)
    · exact packJ0_node E A pc nc table scalar 290 (by decide)
    · exact packJ0_node E A pc nc table scalar 296 (by decide)
    · exact packJ0_node E A pc nc table scalar 302 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 308 (by decide)
    · exact packJ0_node E A pc nc table scalar 314 (by decide)
    · exact packJ0_node E A pc nc table scalar 320 (by decide)
    · exact packJ0_pole E A pc nc table scalar 54
    · exact packJ0_pole E A pc nc table scalar 55
    · exact packJ0_pole E A pc nc table scalar 56
    · exact packJ0_pole E A pc nc table scalar 57
    · exact packJ0_pole E A pc nc table scalar 58
  · constructor
    · exact packJ0_pole E A pc nc table scalar 59
    · exact packJ0_pole E A pc nc table scalar 60
    · exact packJ0_pole E A pc nc table scalar 61
    · exact packJ0_pole E A pc nc table scalar 62
    · exact packJ0_pole E A pc nc table scalar 63
    · exact packJ0_pole E A pc nc table scalar 64
    · exact packJ0_pole E A pc nc table scalar 65
    · exact packJ0_pole E A pc nc table scalar 66
  · constructor
    · exact packJ0_pole E A pc nc table scalar 67
    · exact packJ0_pole E A pc nc table scalar 68
    · exact packJ0_pole E A pc nc table scalar 69
    · exact packJ0_pole E A pc nc table scalar 70
    · exact packJ0_pole E A pc nc table scalar 71
    · exact packJ0_pole E A pc nc table scalar 72
    · exact packJ0_pole E A pc nc table scalar 73
    · exact packJ0_pole E A pc nc table scalar 74
  · constructor
    · exact packJ0_pole E A pc nc table scalar 75
    · exact packJ0_pole E A pc nc table scalar 76
    · exact (packJ0_scalar E A pc nc table scalar 347 (by decide)).trans s347
    · exact packJ0_node E A pc nc table scalar 354 (by decide)
    · exact packJ0_node E A pc nc table scalar 360 (by decide)
    · exact packJ0_node E A pc nc table scalar 366 (by decide)
    · exact packJ0_node E A pc nc table scalar 372 (by decide)
    · exact packJ0_node E A pc nc table scalar 378 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 384 (by decide)
    · exact packJ0_node E A pc nc table scalar 390 (by decide)
    · exact packJ0_node E A pc nc table scalar 396 (by decide)
    · exact packJ0_node E A pc nc table scalar 402 (by decide)
    · exact packJ0_node E A pc nc table scalar 408 (by decide)
    · exact packJ0_node E A pc nc table scalar 414 (by decide)
    · exact packJ0_node E A pc nc table scalar 420 (by decide)
    · exact packJ0_node E A pc nc table scalar 426 (by decide)
  · constructor
    · exact packJ0_node E A pc nc table scalar 432 (by decide)
    · exact packJ0_node E A pc nc table scalar 438 (by decide)
    · exact packJ0_node E A pc nc table scalar 444 (by decide)
    · exact packJ0_node E A pc nc table scalar 450 (by decide)
    · exact packJ0_node E A pc nc table scalar 456 (by decide)
    · exact packJ0_node E A pc nc table scalar 462 (by decide)
    · exact packJ0_pole E A pc nc table scalar 77
    · exact packJ0_pole E A pc nc table scalar 78
  · constructor
    · exact packJ0_pole E A pc nc table scalar 79
    · exact packJ0_pole E A pc nc table scalar 80
    · exact packJ0_pole E A pc nc table scalar 81
    · exact packJ0_pole E A pc nc table scalar 82
    · exact packJ0_pole E A pc nc table scalar 83
    · exact packJ0_pole E A pc nc table scalar 84
    · exact packJ0_pole E A pc nc table scalar 85
    · exact packJ0_pole E A pc nc table scalar 86
  · constructor
    · exact packJ0_pole E A pc nc table scalar 87
    · exact packJ0_pole E A pc nc table scalar 88
    · exact packJ0_pole E A pc nc table scalar 89
    · exact packJ0_pole E A pc nc table scalar 90
    · exact packJ0_pole E A pc nc table scalar 91
    · exact packJ0_pole E A pc nc table scalar 92
    · exact packJ0_pole E A pc nc table scalar 93
    · exact packJ0_pole E A pc nc table scalar 94
  · constructor
    · exact packJ0_pole E A pc nc table scalar 95
    · exact packJ0_pole E A pc nc table scalar 96
    · exact packJ0_pole E A pc nc table scalar 97
    · exact (packJ0_scalar E A pc nc table scalar 487 (by decide)).trans s487

section
attribute [local irreducible] j0Physical.Holds
theorem actualGlobalRow235 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : J0Ledger data)
    (kd : KerD45KData S) (diff : (data.d*data.e).derivative≠0) :
    j0Physical.Holds (B.assignment kd) 235 := by
  rw [B.assignment_packed]
  refine packedShape235 B.exterior.totals B.node.totals (count (exteriorPoles data true) B.exteriorSmall.tag) (count (nodePoles data true) B.nodeSmall.tag) (pointB S kd) B.scalarCoordinates (exteriorBigTotals data) (nodeBigTotals data) (spatialDegree data.R) (∑ x∈offRootZeros data,ROrder data x)  ?_  ?_  ?_  ?_  ?_  ?_ (rho_totals data B.exterior B.node B.exteriorSmall B.nodeSmall)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualGlobalPart12
