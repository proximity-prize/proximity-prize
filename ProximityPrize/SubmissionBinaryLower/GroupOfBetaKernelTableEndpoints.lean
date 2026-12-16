import ProximityPrize.SubmissionBinaryLower.Binary6407PrefixProfileCoordinates1
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407PrefixProfileCoordinates0
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407

-- Source unit BetaKernelTableVectorsA.lean
section UnitOfBetaKernelTableVectorsA
set_option Elab.async false
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower
open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

namespace B6407Table4NonK
noncomputable def pointA {D : KerD45Data} (S : KerD45Syzygy D) : Fin 23 → ℚ :=
  p0Vec D.n0 D.n1 D.n2 D.n3 D.nt D.a0 D.a1 D.a2 D.a3
    S.p.natDegree S.R.natDegree S.UP.natDegree S.M21.natDegree S.M20.natDegree S.M10.natDegree
    S.n1U S.n2U S.n3U S.ntU S.a1U S.a2U S.a3U D.W_F


/-! ### Part 3: `T4ABranch.b1c1` (24 branches, `bCase ∈ 0..5`, `nv = 21`) -/
end B6407Table4NonK
end ProximityPrize.SubmissionBinaryLower
end UnitOfBetaKernelTableVectorsA

-- Source unit BetaKernelTableA.lean
section UnitOfBetaKernelTableA
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4NonK B6407UniformExclusion

set_option maxHeartbeats 2600000
set_option maxRecDepth 5600

/-- The numerical window used by both frozen native table exports. -/
structure Window (D : KerD45Data) : Prop where
  upper : (D.W_F : ℚ) / wY ≤ 28 / 5
  gapLo : (0 : ℤ) ≤ (D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
    ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)

theorem Window.lower {D : KerD45Data} : (5242874 : ℚ) / 1048575 ≤ (D.W_F : ℚ) / wY := by
  have lo := D.hWF_lo
  change (5242874 : ℚ) / 1048575 ≤ (D.W_F : ℚ) / 1048575
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show 5242874 ≤ D.W_F by change 5242875 ≤ D.W_F + 1 at lo; omega)

theorem coordinatesA {D : KerD45Data} (S : KerD45Syzygy D) :
    let x := pointA S
    x 0 = D.n0 / (N : ℚ) ∧ x 1 = D.n1 / (N : ℚ) ∧
    x 2 = D.n2 / (N : ℚ) ∧ x 3 = D.n3 / (N : ℚ) ∧ x 4 = D.nt / (N : ℚ) ∧
    x 5 = D.a0 / (N : ℚ) ∧ x 6 = D.a1 / (N : ℚ) ∧
    x 7 = D.a2 / (N : ℚ) ∧ x 8 = D.a3 / (N : ℚ) ∧
    x 9 = 2 * S.p.natDegree / (N : ℚ) ∧ x 10 = S.R.natDegree / (N : ℚ) ∧
    x 11 = S.UP.natDegree / (N : ℚ) ∧ x 12 = S.M21.natDegree / (N : ℚ) ∧
    x 13 = S.M20.natDegree / (N : ℚ) ∧ x 14 = S.M10.natDegree / (N : ℚ) ∧
    x 15 = S.n1U / (N : ℚ) ∧ x 16 = S.n2U / (N : ℚ) ∧ x 17 = S.n3U / (N : ℚ) ∧
    x 22 = D.W_F / (wY : ℚ) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩



end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableA

-- Source unit BetaKernelTableRowsB.lean
section UnitOfBetaKernelTableRowsB
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open B6407IntFarkas B6407T4Rows B6407Table4Common B6407UniformExclusion
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500



end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableRowsB

-- Source unit BetaKernelTableVectorsB.lean
section UnitOfBetaKernelTableVectorsB
set_option Elab.async false
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower
open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

namespace B6407Table4K
attribute [local irreducible] buildT4BRows baseT4Rows
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower
end UnitOfBetaKernelTableVectorsB

-- Source unit BetaKernelTableB.lean
section UnitOfBetaKernelTableB
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4K B6407Table4NonK B6407UniformExclusion

set_option maxHeartbeats 2600000
set_option maxRecDepth 5600






end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableB

-- Source unit BetaKernelTableEndpoints.lean
section UnitOfBetaKernelTableEndpoints
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407NativePlace
open B6407Table4NonK B6407Table4K B6407NativeLabelAssembly

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index





end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableEndpoints
