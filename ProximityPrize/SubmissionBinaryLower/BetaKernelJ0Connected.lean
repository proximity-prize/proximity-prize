import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0ActualNodeRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelSingleMarked_j0
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0CombinedBatches
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0ActualGlobalPart12
set_option Elab.async false

-- merged module BetaKernelJ0RowBlock0
section Merged_BetaKernelJ0RowBlock0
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

private theorem sameRow0 : sourceRow j0Physical.rows 0=
    sourceRow j0SingleMarked.rows 0 := by rfl
private theorem sameRow1 : sourceRow j0Physical.rows 1=
    sourceRow j0SingleMarked.rows 1 := by rfl
private theorem sameRow2 : sourceRow j0Physical.rows 2=
    sourceRow j0SingleMarked.rows 2 := by rfl
private theorem sameRow3 : sourceRow j0Physical.rows 3=
    sourceRow j0SingleMarked.rows 3 := by rfl
private theorem sameRow8 : sourceRow j0Physical.rows 8=
    sourceRow j0SingleMarked.rows 9 := by rfl
private theorem sameRow9 : sourceRow j0Physical.rows 9=
    sourceRow j0SingleMarked.rows 10 := by rfl
private theorem sameRow10 : sourceRow j0Physical.rows 10=
    sourceRow j0SingleMarked.rows 11 := by rfl
private theorem sameRow11 : sourceRow j0Physical.rows 11=
    sourceRow j0SingleMarked.rows 12 := by rfl
private theorem sameRow12 : sourceRow j0Physical.rows 12=
    sourceRow j0SingleMarked.rows 13 := by rfl
private theorem sameRow13 : sourceRow j0Physical.rows 13=
    sourceRow j0SingleMarked.rows 14 := by rfl
private theorem sameRow14 : sourceRow j0Physical.rows 14=
    sourceRow j0SingleMarked.rows 15 := by rfl
private theorem sameRow15 : sourceRow j0Physical.rows 15=
    sourceRow j0SingleMarked.rows 16 := by rfl
private theorem sameRow16 : sourceRow j0Physical.rows 16=
    sourceRow j0SingleMarked.rows 17 := by rfl
private theorem sameRow17 : sourceRow j0Physical.rows 17=
    sourceRow j0SingleMarked.rows 18 := by rfl
private theorem sameRow18 : sourceRow j0Physical.rows 18=
    sourceRow j0SingleMarked.rows 19 := by rfl
private theorem sameRow19 : sourceRow j0Physical.rows 19=
    sourceRow j0SingleMarked.rows 20 := by rfl
private theorem sameRow20 : sourceRow j0Physical.rows 20=
    sourceRow j0SingleMarked.rows 21 := by rfl
private theorem sameRow21 : sourceRow j0Physical.rows 21=
    sourceRow j0SingleMarked.rows 22 := by rfl
private theorem sameRow22 : sourceRow j0Physical.rows 22=
    sourceRow j0SingleMarked.rows 23 := by rfl
private theorem sameRow23 : sourceRow j0Physical.rows 23=
    sourceRow j0SingleMarked.rows 24 := by rfl
private theorem sameRow24 : sourceRow j0Physical.rows 24=
    sourceRow j0SingleMarked.rows 25 := by rfl
private theorem sameRow25 : sourceRow j0Physical.rows 25=
    sourceRow j0SingleMarked.rows 26 := by rfl
private theorem sameRow26 : sourceRow j0Physical.rows 26=
    sourceRow j0SingleMarked.rows 27 := by rfl
private theorem sameRow31 : sourceRow j0Physical.rows 31=
    sourceRow j0SingleMarked.rows 32 := by rfl
private theorem sameRow32 : sourceRow j0Physical.rows 32=
    sourceRow j0SingleMarked.rows 33 := by rfl
private theorem sameRow33 : sourceRow j0Physical.rows 33=
    sourceRow j0SingleMarked.rows 34 := by rfl
private theorem sameRow34 : sourceRow j0Physical.rows 34=
    sourceRow j0SingleMarked.rows 35 := by rfl
private theorem sameRow35 : sourceRow j0Physical.rows 35=
    sourceRow j0SingleMarked.rows 36 := by rfl
private theorem sameRow36 : sourceRow j0Physical.rows 36=
    sourceRow j0SingleMarked.rows 37 := by rfl
private theorem sameRow37 : sourceRow j0Physical.rows 37=
    sourceRow j0SingleMarked.rows 38 := by rfl
private theorem sameRow38 : sourceRow j0Physical.rows 38=
    sourceRow j0SingleMarked.rows 39 := by rfl
private theorem sameRow39 : sourceRow j0Physical.rows 39=
    sourceRow j0SingleMarked.rows 40 := by rfl
theorem j0_row_block0 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 0 ≤ i) (hi : i < 40) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 0).Holds (B.assignment kd)
    rw [sameRow0]
    unfold J0Ledger.assignment
    exact nodeRow0 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 1).Holds (B.assignment kd)
    rw [sameRow1]
    unfold J0Ledger.assignment
    exact nodeRow1 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 2).Holds (B.assignment kd)
    rw [sameRow2]
    unfold J0Ledger.assignment
    exact nodeRow2 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 3).Holds (B.assignment kd)
    rw [sameRow3]
    unfold J0Ledger.assignment
    exact nodeRow3 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · exact actualGlobalRow4 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow5 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow6 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow7 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 8).Holds (B.assignment kd)
    rw [sameRow8]
    unfold J0Ledger.assignment
    exact nodeRow9 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 9).Holds (B.assignment kd)
    rw [sameRow9]
    unfold J0Ledger.assignment
    exact nodeRow10 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 10).Holds (B.assignment kd)
    rw [sameRow10]
    unfold J0Ledger.assignment
    exact nodeRow11 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 11).Holds (B.assignment kd)
    rw [sameRow11]
    unfold J0Ledger.assignment
    exact nodeRow12 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 12).Holds (B.assignment kd)
    rw [sameRow12]
    unfold J0Ledger.assignment
    exact nodeRow13 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 13).Holds (B.assignment kd)
    rw [sameRow13]
    unfold J0Ledger.assignment
    exact nodeRow14 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 14).Holds (B.assignment kd)
    rw [sameRow14]
    unfold J0Ledger.assignment
    exact nodeRow15 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 15).Holds (B.assignment kd)
    rw [sameRow15]
    unfold J0Ledger.assignment
    exact nodeRow16 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 16).Holds (B.assignment kd)
    rw [sameRow16]
    unfold J0Ledger.assignment
    exact nodeRow17 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 17).Holds (B.assignment kd)
    rw [sameRow17]
    unfold J0Ledger.assignment
    exact nodeRow18 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 18).Holds (B.assignment kd)
    rw [sameRow18]
    unfold J0Ledger.assignment
    exact nodeRow19 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 19).Holds (B.assignment kd)
    rw [sameRow19]
    unfold J0Ledger.assignment
    exact nodeRow20 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 20).Holds (B.assignment kd)
    rw [sameRow20]
    unfold J0Ledger.assignment
    exact nodeRow21 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 21).Holds (B.assignment kd)
    rw [sameRow21]
    unfold J0Ledger.assignment
    exact nodeRow22 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 22).Holds (B.assignment kd)
    rw [sameRow22]
    unfold J0Ledger.assignment
    exact nodeRow23 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 23).Holds (B.assignment kd)
    rw [sameRow23]
    unfold J0Ledger.assignment
    exact nodeRow24 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 24).Holds (B.assignment kd)
    rw [sameRow24]
    unfold J0Ledger.assignment
    exact nodeRow25 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 25).Holds (B.assignment kd)
    rw [sameRow25]
    unfold J0Ledger.assignment
    exact nodeRow26 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 26).Holds (B.assignment kd)
    rw [sameRow26]
    change (sourceRow j0SingleMarked.rows 27).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 27=sourceRow j0.rows 488 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 488 (Or.inr (Or.inr (by decide)))
  · exact actualGlobalRow27 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow28 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow29 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow30 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 31).Holds (B.assignment kd)
    rw [sameRow31]
    unfold J0Ledger.assignment
    exact nodeRow32 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 32).Holds (B.assignment kd)
    rw [sameRow32]
    unfold J0Ledger.assignment
    exact nodeRow33 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 33).Holds (B.assignment kd)
    rw [sameRow33]
    unfold J0Ledger.assignment
    exact nodeRow34 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 34).Holds (B.assignment kd)
    rw [sameRow34]
    unfold J0Ledger.assignment
    exact nodeRow35 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 35).Holds (B.assignment kd)
    rw [sameRow35]
    unfold J0Ledger.assignment
    exact nodeRow36 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 36).Holds (B.assignment kd)
    rw [sameRow36]
    unfold J0Ledger.assignment
    exact nodeRow37 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 37).Holds (B.assignment kd)
    rw [sameRow37]
    unfold J0Ledger.assignment
    exact nodeRow38 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 38).Holds (B.assignment kd)
    rw [sameRow38]
    unfold J0Ledger.assignment
    exact nodeRow39 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 39).Holds (B.assignment kd)
    rw [sameRow39]
    unfold J0Ledger.assignment
    exact nodeRow40 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock0

-- merged module BetaKernelJ0RowBlock1
section Merged_BetaKernelJ0RowBlock1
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

private theorem sameRow40 : sourceRow j0Physical.rows 40=
    sourceRow j0SingleMarked.rows 41 := by rfl
private theorem sameRow41 : sourceRow j0Physical.rows 41=
    sourceRow j0SingleMarked.rows 42 := by rfl
private theorem sameRow42 : sourceRow j0Physical.rows 42=
    sourceRow j0SingleMarked.rows 43 := by rfl
private theorem sameRow43 : sourceRow j0Physical.rows 43=
    sourceRow j0SingleMarked.rows 44 := by rfl
private theorem sameRow44 : sourceRow j0Physical.rows 44=
    sourceRow j0SingleMarked.rows 45 := by rfl
private theorem sameRow45 : sourceRow j0Physical.rows 45=
    sourceRow j0SingleMarked.rows 46 := by rfl
private theorem sameRow46 : sourceRow j0Physical.rows 46=
    sourceRow j0SingleMarked.rows 47 := by rfl
private theorem sameRow47 : sourceRow j0Physical.rows 47=
    sourceRow j0SingleMarked.rows 48 := by rfl
private theorem sameRow48 : sourceRow j0Physical.rows 48=
    sourceRow j0SingleMarked.rows 49 := by rfl
private theorem sameRow49 : sourceRow j0Physical.rows 49=
    sourceRow j0SingleMarked.rows 50 := by rfl
private theorem sameRow52 : sourceRow j0Physical.rows 52=
    sourceRow j0SingleMarked.rows 53 := by rfl
private theorem sameRow53 : sourceRow j0Physical.rows 53=
    sourceRow j0SingleMarked.rows 54 := by rfl
private theorem sameRow54 : sourceRow j0Physical.rows 54=
    sourceRow j0SingleMarked.rows 55 := by rfl
private theorem sameRow55 : sourceRow j0Physical.rows 55=
    sourceRow j0SingleMarked.rows 56 := by rfl
private theorem sameRow56 : sourceRow j0Physical.rows 56=
    sourceRow j0SingleMarked.rows 57 := by rfl
private theorem sameRow57 : sourceRow j0Physical.rows 57=
    sourceRow j0SingleMarked.rows 58 := by rfl
private theorem sameRow58 : sourceRow j0Physical.rows 58=
    sourceRow j0SingleMarked.rows 59 := by rfl
private theorem sameRow59 : sourceRow j0Physical.rows 59=
    sourceRow j0SingleMarked.rows 60 := by rfl
private theorem sameRow60 : sourceRow j0Physical.rows 60=
    sourceRow j0SingleMarked.rows 61 := by rfl
private theorem sameRow61 : sourceRow j0Physical.rows 61=
    sourceRow j0SingleMarked.rows 62 := by rfl
private theorem sameRow62 : sourceRow j0Physical.rows 62=
    sourceRow j0SingleMarked.rows 63 := by rfl
private theorem sameRow63 : sourceRow j0Physical.rows 63=
    sourceRow j0SingleMarked.rows 64 := by rfl
private theorem sameRow64 : sourceRow j0Physical.rows 64=
    sourceRow j0SingleMarked.rows 65 := by rfl
private theorem sameRow65 : sourceRow j0Physical.rows 65=
    sourceRow j0SingleMarked.rows 66 := by rfl
private theorem sameRow66 : sourceRow j0Physical.rows 66=
    sourceRow j0SingleMarked.rows 67 := by rfl
private theorem sameRow67 : sourceRow j0Physical.rows 67=
    sourceRow j0SingleMarked.rows 68 := by rfl
private theorem sameRow68 : sourceRow j0Physical.rows 68=
    sourceRow j0SingleMarked.rows 69 := by rfl
private theorem sameRow69 : sourceRow j0Physical.rows 69=
    sourceRow j0SingleMarked.rows 70 := by rfl
private theorem sameRow70 : sourceRow j0Physical.rows 70=
    sourceRow j0SingleMarked.rows 71 := by rfl
private theorem sameRow71 : sourceRow j0Physical.rows 71=
    sourceRow j0SingleMarked.rows 72 := by rfl
private theorem sameRow72 : sourceRow j0Physical.rows 72=
    sourceRow j0SingleMarked.rows 73 := by rfl
private theorem sameRow73 : sourceRow j0Physical.rows 73=
    sourceRow j0SingleMarked.rows 74 := by rfl
private theorem sameRow74 : sourceRow j0Physical.rows 74=
    sourceRow j0SingleMarked.rows 75 := by rfl
private theorem sameRow75 : sourceRow j0Physical.rows 75=
    sourceRow j0SingleMarked.rows 76 := by rfl
private theorem sameRow76 : sourceRow j0Physical.rows 76=
    sourceRow j0SingleMarked.rows 77 := by rfl
private theorem sameRow77 : sourceRow j0Physical.rows 77=
    sourceRow j0SingleMarked.rows 78 := by rfl
private theorem sameRow78 : sourceRow j0Physical.rows 78=
    sourceRow j0SingleMarked.rows 79 := by rfl
private theorem sameRow79 : sourceRow j0Physical.rows 79=
    sourceRow j0SingleMarked.rows 80 := by rfl
theorem j0_row_block1 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 40 ≤ i) (hi : i < 80) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 40).Holds (B.assignment kd)
    rw [sameRow40]
    unfold J0Ledger.assignment
    exact nodeRow41 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 41).Holds (B.assignment kd)
    rw [sameRow41]
    unfold J0Ledger.assignment
    exact nodeRow42 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 42).Holds (B.assignment kd)
    rw [sameRow42]
    unfold J0Ledger.assignment
    exact nodeRow43 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 43).Holds (B.assignment kd)
    rw [sameRow43]
    unfold J0Ledger.assignment
    exact nodeRow44 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 44).Holds (B.assignment kd)
    rw [sameRow44]
    unfold J0Ledger.assignment
    exact nodeRow45 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 45).Holds (B.assignment kd)
    rw [sameRow45]
    unfold J0Ledger.assignment
    exact nodeRow46 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 46).Holds (B.assignment kd)
    rw [sameRow46]
    unfold J0Ledger.assignment
    exact nodeRow47 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 47).Holds (B.assignment kd)
    rw [sameRow47]
    change (sourceRow j0SingleMarked.rows 48).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 48=sourceRow j0.rows 487 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 487 (Or.inr (Or.inr (by decide)))
  · change (sourceRow j0Physical.rows 48).Holds (B.assignment kd)
    rw [sameRow48]
    change (sourceRow j0SingleMarked.rows 49).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 49=sourceRow j0.rows 492 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 492 (Or.inr (Or.inr (by decide)))
  · change (sourceRow j0Physical.rows 49).Holds (B.assignment kd)
    rw [sameRow49]
    change (sourceRow j0SingleMarked.rows 50).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 50=sourceRow j0.rows 498 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 498 (Or.inr (Or.inr (by decide)))
  · exact actualGlobalRow50 B kd diff
  · exact actualGlobalRow51 B kd diff
  · change (sourceRow j0Physical.rows 52).Holds (B.assignment kd)
    rw [sameRow52]
    unfold J0Ledger.assignment
    exact nodeRow53 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 53).Holds (B.assignment kd)
    rw [sameRow53]
    unfold J0Ledger.assignment
    exact nodeRow54 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 54).Holds (B.assignment kd)
    rw [sameRow54]
    unfold J0Ledger.assignment
    exact nodeRow55 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 55).Holds (B.assignment kd)
    rw [sameRow55]
    unfold J0Ledger.assignment
    exact nodeRow56 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 56).Holds (B.assignment kd)
    rw [sameRow56]
    unfold J0Ledger.assignment
    exact nodeRow57 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 57).Holds (B.assignment kd)
    rw [sameRow57]
    unfold J0Ledger.assignment
    exact nodeRow58 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 58).Holds (B.assignment kd)
    rw [sameRow58]
    unfold J0Ledger.assignment
    exact nodeRow59 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 59).Holds (B.assignment kd)
    rw [sameRow59]
    unfold J0Ledger.assignment
    exact nodeRow60 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 60).Holds (B.assignment kd)
    rw [sameRow60]
    unfold J0Ledger.assignment
    exact nodeRow61 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 61).Holds (B.assignment kd)
    rw [sameRow61]
    unfold J0Ledger.assignment
    exact nodeRow62 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 62).Holds (B.assignment kd)
    rw [sameRow62]
    unfold J0Ledger.assignment
    exact nodeRow63 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 63).Holds (B.assignment kd)
    rw [sameRow63]
    unfold J0Ledger.assignment
    exact nodeRow64 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 64).Holds (B.assignment kd)
    rw [sameRow64]
    unfold J0Ledger.assignment
    exact nodeRow65 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 65).Holds (B.assignment kd)
    rw [sameRow65]
    unfold J0Ledger.assignment
    exact nodeRow66 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 66).Holds (B.assignment kd)
    rw [sameRow66]
    unfold J0Ledger.assignment
    exact nodeRow67 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 67).Holds (B.assignment kd)
    rw [sameRow67]
    unfold J0Ledger.assignment
    exact nodeRow68 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 68).Holds (B.assignment kd)
    rw [sameRow68]
    unfold J0Ledger.assignment
    exact nodeRow69 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 69).Holds (B.assignment kd)
    rw [sameRow69]
    unfold J0Ledger.assignment
    exact nodeRow70 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 70).Holds (B.assignment kd)
    rw [sameRow70]
    unfold J0Ledger.assignment
    exact nodeRow71 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 71).Holds (B.assignment kd)
    rw [sameRow71]
    unfold J0Ledger.assignment
    exact nodeRow72 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 72).Holds (B.assignment kd)
    rw [sameRow72]
    unfold J0Ledger.assignment
    exact nodeRow73 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 73).Holds (B.assignment kd)
    rw [sameRow73]
    unfold J0Ledger.assignment
    exact nodeRow74 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 74).Holds (B.assignment kd)
    rw [sameRow74]
    unfold J0Ledger.assignment
    exact nodeRow75 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 75).Holds (B.assignment kd)
    rw [sameRow75]
    unfold J0Ledger.assignment
    exact nodeRow76 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 76).Holds (B.assignment kd)
    rw [sameRow76]
    unfold J0Ledger.assignment
    exact nodeRow77 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 77).Holds (B.assignment kd)
    rw [sameRow77]
    unfold J0Ledger.assignment
    exact nodeRow78 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 78).Holds (B.assignment kd)
    rw [sameRow78]
    unfold J0Ledger.assignment
    exact nodeRow79 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 79).Holds (B.assignment kd)
    rw [sameRow79]
    unfold J0Ledger.assignment
    exact nodeRow80 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock1

-- merged module BetaKernelJ0RowBlock2
section Merged_BetaKernelJ0RowBlock2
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

private theorem sameRow80 : sourceRow j0Physical.rows 80=
    sourceRow j0SingleMarked.rows 81 := by rfl
private theorem sameRow81 : sourceRow j0Physical.rows 81=
    sourceRow j0SingleMarked.rows 82 := by rfl
private theorem sameRow82 : sourceRow j0Physical.rows 82=
    sourceRow j0SingleMarked.rows 83 := by rfl
private theorem sameRow83 : sourceRow j0Physical.rows 83=
    sourceRow j0SingleMarked.rows 84 := by rfl
private theorem sameRow84 : sourceRow j0Physical.rows 84=
    sourceRow j0SingleMarked.rows 85 := by rfl
private theorem sameRow85 : sourceRow j0Physical.rows 85=
    sourceRow j0SingleMarked.rows 86 := by rfl
private theorem sameRow86 : sourceRow j0Physical.rows 86=
    sourceRow j0SingleMarked.rows 92 := by rfl
private theorem sameRow92 : sourceRow j0Physical.rows 92=
    sourceRow j0SingleMarked.rows 100 := by rfl
private theorem sameRow93 : sourceRow j0Physical.rows 93=
    sourceRow j0SingleMarked.rows 101 := by rfl
private theorem sameRow94 : sourceRow j0Physical.rows 94=
    sourceRow j0SingleMarked.rows 102 := by rfl
private theorem sameRow95 : sourceRow j0Physical.rows 95=
    sourceRow j0SingleMarked.rows 103 := by rfl
private theorem sameRow96 : sourceRow j0Physical.rows 96=
    sourceRow j0SingleMarked.rows 104 := by rfl
private theorem sameRow97 : sourceRow j0Physical.rows 97=
    sourceRow j0SingleMarked.rows 105 := by rfl
private theorem sameRow98 : sourceRow j0Physical.rows 98=
    sourceRow j0SingleMarked.rows 106 := by rfl
private theorem sameRow99 : sourceRow j0Physical.rows 99=
    sourceRow j0SingleMarked.rows 107 := by rfl
private theorem sameRow100 : sourceRow j0Physical.rows 100=
    sourceRow j0SingleMarked.rows 108 := by rfl
private theorem sameRow101 : sourceRow j0Physical.rows 101=
    sourceRow j0SingleMarked.rows 109 := by rfl
private theorem sameRow102 : sourceRow j0Physical.rows 102=
    sourceRow j0SingleMarked.rows 110 := by rfl
private theorem sameRow103 : sourceRow j0Physical.rows 103=
    sourceRow j0SingleMarked.rows 111 := by rfl
private theorem sameRow104 : sourceRow j0Physical.rows 104=
    sourceRow j0SingleMarked.rows 112 := by rfl
private theorem sameRow105 : sourceRow j0Physical.rows 105=
    sourceRow j0SingleMarked.rows 113 := by rfl
private theorem sameRow106 : sourceRow j0Physical.rows 106=
    sourceRow j0SingleMarked.rows 114 := by rfl
private theorem sameRow107 : sourceRow j0Physical.rows 107=
    sourceRow j0SingleMarked.rows 115 := by rfl
private theorem sameRow108 : sourceRow j0Physical.rows 108=
    sourceRow j0SingleMarked.rows 116 := by rfl
private theorem sameRow109 : sourceRow j0Physical.rows 109=
    sourceRow j0SingleMarked.rows 117 := by rfl
private theorem sameRow110 : sourceRow j0Physical.rows 110=
    sourceRow j0SingleMarked.rows 118 := by rfl
private theorem sameRow111 : sourceRow j0Physical.rows 111=
    sourceRow j0SingleMarked.rows 119 := by rfl
private theorem sameRow112 : sourceRow j0Physical.rows 112=
    sourceRow j0SingleMarked.rows 120 := by rfl
private theorem sameRow113 : sourceRow j0Physical.rows 113=
    sourceRow j0SingleMarked.rows 121 := by rfl
private theorem sameRow114 : sourceRow j0Physical.rows 114=
    sourceRow j0SingleMarked.rows 122 := by rfl
private theorem sameRow115 : sourceRow j0Physical.rows 115=
    sourceRow j0SingleMarked.rows 123 := by rfl
private theorem sameRow116 : sourceRow j0Physical.rows 116=
    sourceRow j0SingleMarked.rows 124 := by rfl
private theorem sameRow117 : sourceRow j0Physical.rows 117=
    sourceRow j0SingleMarked.rows 126 := by rfl
private theorem sameRow118 : sourceRow j0Physical.rows 118=
    sourceRow j0SingleMarked.rows 127 := by rfl
private theorem sameRow119 : sourceRow j0Physical.rows 119=
    sourceRow j0SingleMarked.rows 128 := by rfl
theorem j0_row_block2 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 80 ≤ i) (hi : i < 120) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 80).Holds (B.assignment kd)
    rw [sameRow80]
    unfold J0Ledger.assignment
    exact nodeRow81 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 81).Holds (B.assignment kd)
    rw [sameRow81]
    unfold J0Ledger.assignment
    exact nodeRow82 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 82).Holds (B.assignment kd)
    rw [sameRow82]
    unfold J0Ledger.assignment
    exact nodeRow83 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 83).Holds (B.assignment kd)
    rw [sameRow83]
    unfold J0Ledger.assignment
    exact nodeRow84 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 84).Holds (B.assignment kd)
    rw [sameRow84]
    unfold J0Ledger.assignment
    exact nodeRow85 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 85).Holds (B.assignment kd)
    rw [sameRow85]
    change (sourceRow j0SingleMarked.rows 86).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 86=sourceRow j0.rows 493 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 493 (Or.inr (Or.inr (by decide)))
  · change (sourceRow j0Physical.rows 86).Holds (B.assignment kd)
    rw [sameRow86]
    change (sourceRow j0SingleMarked.rows 92).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 92=sourceRow j0.rows 939 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 939 (Or.inl ⟨22,rfl⟩)
  · exact actualGlobalRow87 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow88 B kd diff
  · exact actualGlobalRow89 B kd diff
  · exact actualGlobalRow90 B kd diff
  · exact actualGlobalRow91 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 92).Holds (B.assignment kd)
    rw [sameRow92]
    unfold J0Ledger.assignment
    exact nodeRow100 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 93).Holds (B.assignment kd)
    rw [sameRow93]
    unfold J0Ledger.assignment
    exact nodeRow101 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 94).Holds (B.assignment kd)
    rw [sameRow94]
    unfold J0Ledger.assignment
    exact nodeRow102 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 95).Holds (B.assignment kd)
    rw [sameRow95]
    unfold J0Ledger.assignment
    exact nodeRow103 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 96).Holds (B.assignment kd)
    rw [sameRow96]
    unfold J0Ledger.assignment
    exact nodeRow104 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 97).Holds (B.assignment kd)
    rw [sameRow97]
    unfold J0Ledger.assignment
    exact nodeRow105 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 98).Holds (B.assignment kd)
    rw [sameRow98]
    unfold J0Ledger.assignment
    exact nodeRow106 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 99).Holds (B.assignment kd)
    rw [sameRow99]
    unfold J0Ledger.assignment
    exact nodeRow107 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 100).Holds (B.assignment kd)
    rw [sameRow100]
    unfold J0Ledger.assignment
    exact nodeRow108 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 101).Holds (B.assignment kd)
    rw [sameRow101]
    unfold J0Ledger.assignment
    exact nodeRow109 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 102).Holds (B.assignment kd)
    rw [sameRow102]
    unfold J0Ledger.assignment
    exact nodeRow110 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 103).Holds (B.assignment kd)
    rw [sameRow103]
    unfold J0Ledger.assignment
    exact nodeRow111 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 104).Holds (B.assignment kd)
    rw [sameRow104]
    unfold J0Ledger.assignment
    exact nodeRow112 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 105).Holds (B.assignment kd)
    rw [sameRow105]
    unfold J0Ledger.assignment
    exact nodeRow113 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 106).Holds (B.assignment kd)
    rw [sameRow106]
    unfold J0Ledger.assignment
    exact nodeRow114 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 107).Holds (B.assignment kd)
    rw [sameRow107]
    unfold J0Ledger.assignment
    exact nodeRow115 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 108).Holds (B.assignment kd)
    rw [sameRow108]
    unfold J0Ledger.assignment
    exact nodeRow116 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 109).Holds (B.assignment kd)
    rw [sameRow109]
    unfold J0Ledger.assignment
    exact nodeRow117 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 110).Holds (B.assignment kd)
    rw [sameRow110]
    unfold J0Ledger.assignment
    exact nodeRow118 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 111).Holds (B.assignment kd)
    rw [sameRow111]
    unfold J0Ledger.assignment
    exact nodeRow119 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 112).Holds (B.assignment kd)
    rw [sameRow112]
    unfold J0Ledger.assignment
    exact nodeRow120 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 113).Holds (B.assignment kd)
    rw [sameRow113]
    unfold J0Ledger.assignment
    exact nodeRow121 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 114).Holds (B.assignment kd)
    rw [sameRow114]
    unfold J0Ledger.assignment
    exact nodeRow122 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 115).Holds (B.assignment kd)
    rw [sameRow115]
    unfold J0Ledger.assignment
    exact nodeRow123 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 116).Holds (B.assignment kd)
    rw [sameRow116]
    change (sourceRow j0SingleMarked.rows 124).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 124=sourceRow j0.rows 495 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 495 (Or.inr (Or.inr (by decide)))
  · change (sourceRow j0Physical.rows 117).Holds (B.assignment kd)
    rw [sameRow117]
    unfold J0Ledger.assignment
    exact nodeRow126 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 118).Holds (B.assignment kd)
    rw [sameRow118]
    unfold J0Ledger.assignment
    exact nodeRow127 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 119).Holds (B.assignment kd)
    rw [sameRow119]
    unfold J0Ledger.assignment
    exact nodeRow128 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock2

-- merged module BetaKernelJ0RowBlock3
section Merged_BetaKernelJ0RowBlock3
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

private theorem sameRow120 : sourceRow j0Physical.rows 120=
    sourceRow j0SingleMarked.rows 129 := by rfl
private theorem sameRow121 : sourceRow j0Physical.rows 121=
    sourceRow j0SingleMarked.rows 130 := by rfl
private theorem sameRow122 : sourceRow j0Physical.rows 122=
    sourceRow j0SingleMarked.rows 131 := by rfl
private theorem sameRow123 : sourceRow j0Physical.rows 123=
    sourceRow j0SingleMarked.rows 132 := by rfl
private theorem sameRow124 : sourceRow j0Physical.rows 124=
    sourceRow j0SingleMarked.rows 133 := by rfl
private theorem sameRow125 : sourceRow j0Physical.rows 125=
    sourceRow j0SingleMarked.rows 134 := by rfl
private theorem sameRow126 : sourceRow j0Physical.rows 126=
    sourceRow j0SingleMarked.rows 135 := by rfl
private theorem sameRow127 : sourceRow j0Physical.rows 127=
    sourceRow j0SingleMarked.rows 136 := by rfl
private theorem sameRow128 : sourceRow j0Physical.rows 128=
    sourceRow j0SingleMarked.rows 137 := by rfl
private theorem sameRow129 : sourceRow j0Physical.rows 129=
    sourceRow j0SingleMarked.rows 138 := by rfl
private theorem sameRow130 : sourceRow j0Physical.rows 130=
    sourceRow j0SingleMarked.rows 139 := by rfl
private theorem sameRow131 : sourceRow j0Physical.rows 131=
    sourceRow j0SingleMarked.rows 140 := by rfl
private theorem sameRow132 : sourceRow j0Physical.rows 132=
    sourceRow j0SingleMarked.rows 141 := by rfl
private theorem sameRow133 : sourceRow j0Physical.rows 133=
    sourceRow j0SingleMarked.rows 142 := by rfl
private theorem sameRow134 : sourceRow j0Physical.rows 134=
    sourceRow j0SingleMarked.rows 143 := by rfl
private theorem sameRow135 : sourceRow j0Physical.rows 135=
    sourceRow j0SingleMarked.rows 144 := by rfl
private theorem sameRow136 : sourceRow j0Physical.rows 136=
    sourceRow j0SingleMarked.rows 145 := by rfl
private theorem sameRow137 : sourceRow j0Physical.rows 137=
    sourceRow j0SingleMarked.rows 146 := by rfl
private theorem sameRow138 : sourceRow j0Physical.rows 138=
    sourceRow j0SingleMarked.rows 147 := by rfl
private theorem sameRow139 : sourceRow j0Physical.rows 139=
    sourceRow j0SingleMarked.rows 148 := by rfl
private theorem sameRow140 : sourceRow j0Physical.rows 140=
    sourceRow j0SingleMarked.rows 149 := by rfl
private theorem sameRow141 : sourceRow j0Physical.rows 141=
    sourceRow j0SingleMarked.rows 150 := by rfl
private theorem sameRow142 : sourceRow j0Physical.rows 142=
    sourceRow j0SingleMarked.rows 151 := by rfl
private theorem sameRow143 : sourceRow j0Physical.rows 143=
    sourceRow j0SingleMarked.rows 152 := by rfl
private theorem sameRow144 : sourceRow j0Physical.rows 144=
    sourceRow j0SingleMarked.rows 153 := by rfl
private theorem sameRow145 : sourceRow j0Physical.rows 145=
    sourceRow j0SingleMarked.rows 154 := by rfl
private theorem sameRow146 : sourceRow j0Physical.rows 146=
    sourceRow j0SingleMarked.rows 155 := by rfl
private theorem sameRow147 : sourceRow j0Physical.rows 147=
    sourceRow j0SingleMarked.rows 156 := by rfl
private theorem sameRow148 : sourceRow j0Physical.rows 148=
    sourceRow j0SingleMarked.rows 157 := by rfl
private theorem sameRow149 : sourceRow j0Physical.rows 149=
    sourceRow j0SingleMarked.rows 158 := by rfl
private theorem sameRow150 : sourceRow j0Physical.rows 150=
    sourceRow j0SingleMarked.rows 159 := by rfl
private theorem sameRow151 : sourceRow j0Physical.rows 151=
    sourceRow j0SingleMarked.rows 160 := by rfl
private theorem sameRow152 : sourceRow j0Physical.rows 152=
    sourceRow j0SingleMarked.rows 161 := by rfl
private theorem sameRow153 : sourceRow j0Physical.rows 153=
    sourceRow j0SingleMarked.rows 162 := by rfl
private theorem sameRow154 : sourceRow j0Physical.rows 154=
    sourceRow j0SingleMarked.rows 163 := by rfl
private theorem sameRow155 : sourceRow j0Physical.rows 155=
    sourceRow j0SingleMarked.rows 164 := by rfl
private theorem sameRow156 : sourceRow j0Physical.rows 156=
    sourceRow j0SingleMarked.rows 165 := by rfl
private theorem sameRow157 : sourceRow j0Physical.rows 157=
    sourceRow j0SingleMarked.rows 166 := by rfl
private theorem sameRow158 : sourceRow j0Physical.rows 158=
    sourceRow j0SingleMarked.rows 167 := by rfl
private theorem sameRow159 : sourceRow j0Physical.rows 159=
    sourceRow j0SingleMarked.rows 168 := by rfl
theorem j0_row_block3 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 120 ≤ i) (hi : i < 160) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 120).Holds (B.assignment kd)
    rw [sameRow120]
    unfold J0Ledger.assignment
    exact nodeRow129 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 121).Holds (B.assignment kd)
    rw [sameRow121]
    unfold J0Ledger.assignment
    exact nodeRow130 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 122).Holds (B.assignment kd)
    rw [sameRow122]
    unfold J0Ledger.assignment
    exact nodeRow131 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 123).Holds (B.assignment kd)
    rw [sameRow123]
    unfold J0Ledger.assignment
    exact nodeRow132 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 124).Holds (B.assignment kd)
    rw [sameRow124]
    unfold J0Ledger.assignment
    exact nodeRow133 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 125).Holds (B.assignment kd)
    rw [sameRow125]
    unfold J0Ledger.assignment
    exact nodeRow134 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 126).Holds (B.assignment kd)
    rw [sameRow126]
    unfold J0Ledger.assignment
    exact nodeRow135 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 127).Holds (B.assignment kd)
    rw [sameRow127]
    unfold J0Ledger.assignment
    exact nodeRow136 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 128).Holds (B.assignment kd)
    rw [sameRow128]
    unfold J0Ledger.assignment
    exact nodeRow137 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 129).Holds (B.assignment kd)
    rw [sameRow129]
    unfold J0Ledger.assignment
    exact nodeRow138 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 130).Holds (B.assignment kd)
    rw [sameRow130]
    unfold J0Ledger.assignment
    exact nodeRow139 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 131).Holds (B.assignment kd)
    rw [sameRow131]
    unfold J0Ledger.assignment
    exact nodeRow140 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 132).Holds (B.assignment kd)
    rw [sameRow132]
    unfold J0Ledger.assignment
    exact nodeRow141 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 133).Holds (B.assignment kd)
    rw [sameRow133]
    unfold J0Ledger.assignment
    exact nodeRow142 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 134).Holds (B.assignment kd)
    rw [sameRow134]
    unfold J0Ledger.assignment
    exact nodeRow143 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 135).Holds (B.assignment kd)
    rw [sameRow135]
    unfold J0Ledger.assignment
    exact nodeRow144 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 136).Holds (B.assignment kd)
    rw [sameRow136]
    unfold J0Ledger.assignment
    exact nodeRow145 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 137).Holds (B.assignment kd)
    rw [sameRow137]
    unfold J0Ledger.assignment
    exact nodeRow146 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 138).Holds (B.assignment kd)
    rw [sameRow138]
    unfold J0Ledger.assignment
    exact nodeRow147 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 139).Holds (B.assignment kd)
    rw [sameRow139]
    unfold J0Ledger.assignment
    exact nodeRow148 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 140).Holds (B.assignment kd)
    rw [sameRow140]
    unfold J0Ledger.assignment
    exact nodeRow149 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 141).Holds (B.assignment kd)
    rw [sameRow141]
    unfold J0Ledger.assignment
    exact nodeRow150 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 142).Holds (B.assignment kd)
    rw [sameRow142]
    unfold J0Ledger.assignment
    exact nodeRow151 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 143).Holds (B.assignment kd)
    rw [sameRow143]
    unfold J0Ledger.assignment
    exact nodeRow152 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 144).Holds (B.assignment kd)
    rw [sameRow144]
    unfold J0Ledger.assignment
    exact nodeRow153 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 145).Holds (B.assignment kd)
    rw [sameRow145]
    unfold J0Ledger.assignment
    exact nodeRow154 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 146).Holds (B.assignment kd)
    rw [sameRow146]
    unfold J0Ledger.assignment
    exact nodeRow155 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 147).Holds (B.assignment kd)
    rw [sameRow147]
    unfold J0Ledger.assignment
    exact nodeRow156 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 148).Holds (B.assignment kd)
    rw [sameRow148]
    unfold J0Ledger.assignment
    exact nodeRow157 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 149).Holds (B.assignment kd)
    rw [sameRow149]
    unfold J0Ledger.assignment
    exact nodeRow158 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 150).Holds (B.assignment kd)
    rw [sameRow150]
    unfold J0Ledger.assignment
    exact nodeRow159 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 151).Holds (B.assignment kd)
    rw [sameRow151]
    unfold J0Ledger.assignment
    exact nodeRow160 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 152).Holds (B.assignment kd)
    rw [sameRow152]
    unfold J0Ledger.assignment
    exact nodeRow161 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 153).Holds (B.assignment kd)
    rw [sameRow153]
    unfold J0Ledger.assignment
    exact nodeRow162 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 154).Holds (B.assignment kd)
    rw [sameRow154]
    unfold J0Ledger.assignment
    exact nodeRow163 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 155).Holds (B.assignment kd)
    rw [sameRow155]
    unfold J0Ledger.assignment
    exact nodeRow164 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 156).Holds (B.assignment kd)
    rw [sameRow156]
    unfold J0Ledger.assignment
    exact nodeRow165 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 157).Holds (B.assignment kd)
    rw [sameRow157]
    unfold J0Ledger.assignment
    exact nodeRow166 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 158).Holds (B.assignment kd)
    rw [sameRow158]
    unfold J0Ledger.assignment
    exact nodeRow167 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 159).Holds (B.assignment kd)
    rw [sameRow159]
    unfold J0Ledger.assignment
    exact nodeRow168 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock3

-- merged module BetaKernelJ0RowBlock4
section Merged_BetaKernelJ0RowBlock4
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

private theorem sameRow160 : sourceRow j0Physical.rows 160=
    sourceRow j0SingleMarked.rows 169 := by rfl
private theorem sameRow161 : sourceRow j0Physical.rows 161=
    sourceRow j0SingleMarked.rows 170 := by rfl
private theorem sameRow162 : sourceRow j0Physical.rows 162=
    sourceRow j0SingleMarked.rows 171 := by rfl
private theorem sameRow163 : sourceRow j0Physical.rows 163=
    sourceRow j0SingleMarked.rows 172 := by rfl
private theorem sameRow164 : sourceRow j0Physical.rows 164=
    sourceRow j0SingleMarked.rows 173 := by rfl
private theorem sameRow165 : sourceRow j0Physical.rows 165=
    sourceRow j0SingleMarked.rows 174 := by rfl
private theorem sameRow166 : sourceRow j0Physical.rows 166=
    sourceRow j0SingleMarked.rows 175 := by rfl
private theorem sameRow167 : sourceRow j0Physical.rows 167=
    sourceRow j0SingleMarked.rows 176 := by rfl
private theorem sameRow168 : sourceRow j0Physical.rows 168=
    sourceRow j0SingleMarked.rows 177 := by rfl
private theorem sameRow169 : sourceRow j0Physical.rows 169=
    sourceRow j0SingleMarked.rows 178 := by rfl
private theorem sameRow170 : sourceRow j0Physical.rows 170=
    sourceRow j0SingleMarked.rows 179 := by rfl
private theorem sameRow171 : sourceRow j0Physical.rows 171=
    sourceRow j0SingleMarked.rows 180 := by rfl
private theorem sameRow172 : sourceRow j0Physical.rows 172=
    sourceRow j0SingleMarked.rows 181 := by rfl
private theorem sameRow173 : sourceRow j0Physical.rows 173=
    sourceRow j0SingleMarked.rows 182 := by rfl
private theorem sameRow174 : sourceRow j0Physical.rows 174=
    sourceRow j0SingleMarked.rows 183 := by rfl
private theorem sameRow175 : sourceRow j0Physical.rows 175=
    sourceRow j0SingleMarked.rows 184 := by rfl
private theorem sameRow176 : sourceRow j0Physical.rows 176=
    sourceRow j0SingleMarked.rows 185 := by rfl
private theorem sameRow177 : sourceRow j0Physical.rows 177=
    sourceRow j0SingleMarked.rows 186 := by rfl
private theorem sameRow178 : sourceRow j0Physical.rows 178=
    sourceRow j0SingleMarked.rows 187 := by rfl
private theorem sameRow179 : sourceRow j0Physical.rows 179=
    sourceRow j0SingleMarked.rows 188 := by rfl
private theorem sameRow180 : sourceRow j0Physical.rows 180=
    sourceRow j0SingleMarked.rows 189 := by rfl
private theorem sameRow181 : sourceRow j0Physical.rows 181=
    sourceRow j0SingleMarked.rows 190 := by rfl
private theorem sameRow182 : sourceRow j0Physical.rows 182=
    sourceRow j0SingleMarked.rows 191 := by rfl
private theorem sameRow183 : sourceRow j0Physical.rows 183=
    sourceRow j0SingleMarked.rows 192 := by rfl
private theorem sameRow184 : sourceRow j0Physical.rows 184=
    sourceRow j0SingleMarked.rows 193 := by rfl
private theorem sameRow185 : sourceRow j0Physical.rows 185=
    sourceRow j0SingleMarked.rows 194 := by rfl
private theorem sameRow186 : sourceRow j0Physical.rows 186=
    sourceRow j0SingleMarked.rows 195 := by rfl
private theorem sameRow187 : sourceRow j0Physical.rows 187=
    sourceRow j0SingleMarked.rows 196 := by rfl
private theorem sameRow188 : sourceRow j0Physical.rows 188=
    sourceRow j0SingleMarked.rows 197 := by rfl
private theorem sameRow189 : sourceRow j0Physical.rows 189=
    sourceRow j0SingleMarked.rows 198 := by rfl
private theorem sameRow190 : sourceRow j0Physical.rows 190=
    sourceRow j0SingleMarked.rows 199 := by rfl
private theorem sameRow191 : sourceRow j0Physical.rows 191=
    sourceRow j0SingleMarked.rows 200 := by rfl
private theorem sameRow192 : sourceRow j0Physical.rows 192=
    sourceRow j0SingleMarked.rows 201 := by rfl
private theorem sameRow193 : sourceRow j0Physical.rows 193=
    sourceRow j0SingleMarked.rows 202 := by rfl
private theorem sameRow194 : sourceRow j0Physical.rows 194=
    sourceRow j0SingleMarked.rows 203 := by rfl
private theorem sameRow195 : sourceRow j0Physical.rows 195=
    sourceRow j0SingleMarked.rows 204 := by rfl
private theorem sameRow196 : sourceRow j0Physical.rows 196=
    sourceRow j0SingleMarked.rows 205 := by rfl
private theorem sameRow197 : sourceRow j0Physical.rows 197=
    sourceRow j0SingleMarked.rows 206 := by rfl
private theorem sameRow198 : sourceRow j0Physical.rows 198=
    sourceRow j0SingleMarked.rows 207 := by rfl
private theorem sameRow199 : sourceRow j0Physical.rows 199=
    sourceRow j0SingleMarked.rows 208 := by rfl
theorem j0_row_block4 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 160 ≤ i) (hi : i < 200) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 160).Holds (B.assignment kd)
    rw [sameRow160]
    unfold J0Ledger.assignment
    exact nodeRow169 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 161).Holds (B.assignment kd)
    rw [sameRow161]
    unfold J0Ledger.assignment
    exact nodeRow170 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 162).Holds (B.assignment kd)
    rw [sameRow162]
    unfold J0Ledger.assignment
    exact nodeRow171 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 163).Holds (B.assignment kd)
    rw [sameRow163]
    unfold J0Ledger.assignment
    exact nodeRow172 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 164).Holds (B.assignment kd)
    rw [sameRow164]
    unfold J0Ledger.assignment
    exact nodeRow173 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 165).Holds (B.assignment kd)
    rw [sameRow165]
    change (sourceRow j0SingleMarked.rows 174).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 174=sourceRow j0.rows 486 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 486 (Or.inr (Or.inr (by decide)))
  · change (sourceRow j0Physical.rows 166).Holds (B.assignment kd)
    rw [sameRow166]
    change (sourceRow j0SingleMarked.rows 175).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 175=sourceRow j0.rows 491 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 491 (Or.inr (Or.inr (by decide)))
  · change (sourceRow j0Physical.rows 167).Holds (B.assignment kd)
    rw [sameRow167]
    unfold J0Ledger.assignment
    exact nodeRow176 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 168).Holds (B.assignment kd)
    rw [sameRow168]
    unfold J0Ledger.assignment
    exact nodeRow177 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 169).Holds (B.assignment kd)
    rw [sameRow169]
    unfold J0Ledger.assignment
    exact nodeRow178 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 170).Holds (B.assignment kd)
    rw [sameRow170]
    unfold J0Ledger.assignment
    exact nodeRow179 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 171).Holds (B.assignment kd)
    rw [sameRow171]
    unfold J0Ledger.assignment
    exact nodeRow180 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 172).Holds (B.assignment kd)
    rw [sameRow172]
    unfold J0Ledger.assignment
    exact nodeRow181 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 173).Holds (B.assignment kd)
    rw [sameRow173]
    unfold J0Ledger.assignment
    exact nodeRow182 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 174).Holds (B.assignment kd)
    rw [sameRow174]
    unfold J0Ledger.assignment
    exact nodeRow183 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 175).Holds (B.assignment kd)
    rw [sameRow175]
    unfold J0Ledger.assignment
    exact nodeRow184 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 176).Holds (B.assignment kd)
    rw [sameRow176]
    unfold J0Ledger.assignment
    exact nodeRow185 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 177).Holds (B.assignment kd)
    rw [sameRow177]
    unfold J0Ledger.assignment
    exact nodeRow186 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 178).Holds (B.assignment kd)
    rw [sameRow178]
    unfold J0Ledger.assignment
    exact nodeRow187 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 179).Holds (B.assignment kd)
    rw [sameRow179]
    unfold J0Ledger.assignment
    exact nodeRow188 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 180).Holds (B.assignment kd)
    rw [sameRow180]
    unfold J0Ledger.assignment
    exact nodeRow189 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 181).Holds (B.assignment kd)
    rw [sameRow181]
    unfold J0Ledger.assignment
    exact nodeRow190 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 182).Holds (B.assignment kd)
    rw [sameRow182]
    unfold J0Ledger.assignment
    exact nodeRow191 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 183).Holds (B.assignment kd)
    rw [sameRow183]
    unfold J0Ledger.assignment
    exact nodeRow192 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 184).Holds (B.assignment kd)
    rw [sameRow184]
    unfold J0Ledger.assignment
    exact nodeRow193 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 185).Holds (B.assignment kd)
    rw [sameRow185]
    unfold J0Ledger.assignment
    exact nodeRow194 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 186).Holds (B.assignment kd)
    rw [sameRow186]
    unfold J0Ledger.assignment
    exact nodeRow195 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 187).Holds (B.assignment kd)
    rw [sameRow187]
    unfold J0Ledger.assignment
    exact nodeRow196 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 188).Holds (B.assignment kd)
    rw [sameRow188]
    unfold J0Ledger.assignment
    exact nodeRow197 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 189).Holds (B.assignment kd)
    rw [sameRow189]
    unfold J0Ledger.assignment
    exact nodeRow198 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 190).Holds (B.assignment kd)
    rw [sameRow190]
    unfold J0Ledger.assignment
    exact nodeRow199 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 191).Holds (B.assignment kd)
    rw [sameRow191]
    unfold J0Ledger.assignment
    exact nodeRow200 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 192).Holds (B.assignment kd)
    rw [sameRow192]
    unfold J0Ledger.assignment
    exact nodeRow201 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 193).Holds (B.assignment kd)
    rw [sameRow193]
    unfold J0Ledger.assignment
    exact nodeRow202 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 194).Holds (B.assignment kd)
    rw [sameRow194]
    unfold J0Ledger.assignment
    exact nodeRow203 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 195).Holds (B.assignment kd)
    rw [sameRow195]
    unfold J0Ledger.assignment
    exact nodeRow204 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 196).Holds (B.assignment kd)
    rw [sameRow196]
    unfold J0Ledger.assignment
    exact nodeRow205 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 197).Holds (B.assignment kd)
    rw [sameRow197]
    unfold J0Ledger.assignment
    exact nodeRow206 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 198).Holds (B.assignment kd)
    rw [sameRow198]
    unfold J0Ledger.assignment
    exact nodeRow207 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 199).Holds (B.assignment kd)
    rw [sameRow199]
    unfold J0Ledger.assignment
    exact nodeRow208 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock4

-- merged module BetaKernelJ0RowBlock5
section Merged_BetaKernelJ0RowBlock5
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

private theorem sameRow200 : sourceRow j0Physical.rows 200=
    sourceRow j0SingleMarked.rows 210 := by rfl
private theorem sameRow201 : sourceRow j0Physical.rows 201=
    sourceRow j0SingleMarked.rows 211 := by rfl
private theorem sameRow202 : sourceRow j0Physical.rows 202=
    sourceRow j0SingleMarked.rows 212 := by rfl
private theorem sameRow203 : sourceRow j0Physical.rows 203=
    sourceRow j0SingleMarked.rows 213 := by rfl
private theorem sameRow204 : sourceRow j0Physical.rows 204=
    sourceRow j0SingleMarked.rows 214 := by rfl
private theorem sameRow205 : sourceRow j0Physical.rows 205=
    sourceRow j0SingleMarked.rows 215 := by rfl
private theorem sameRow209 : sourceRow j0Physical.rows 209=
    sourceRow j0SingleMarked.rows 219 := by rfl
private theorem sameRow210 : sourceRow j0Physical.rows 210=
    sourceRow j0SingleMarked.rows 220 := by rfl
private theorem sameRow211 : sourceRow j0Physical.rows 211=
    sourceRow j0SingleMarked.rows 221 := by rfl
private theorem sameRow212 : sourceRow j0Physical.rows 212=
    sourceRow j0SingleMarked.rows 222 := by rfl
private theorem sameRow213 : sourceRow j0Physical.rows 213=
    sourceRow j0SingleMarked.rows 223 := by rfl
private theorem sameRow214 : sourceRow j0Physical.rows 214=
    sourceRow j0SingleMarked.rows 224 := by rfl
private theorem sameRow215 : sourceRow j0Physical.rows 215=
    sourceRow j0SingleMarked.rows 225 := by rfl
private theorem sameRow216 : sourceRow j0Physical.rows 216=
    sourceRow j0SingleMarked.rows 226 := by rfl
private theorem sameRow217 : sourceRow j0Physical.rows 217=
    sourceRow j0SingleMarked.rows 227 := by rfl
private theorem sameRow218 : sourceRow j0Physical.rows 218=
    sourceRow j0SingleMarked.rows 228 := by rfl
private theorem sameRow219 : sourceRow j0Physical.rows 219=
    sourceRow j0SingleMarked.rows 229 := by rfl
private theorem sameRow220 : sourceRow j0Physical.rows 220=
    sourceRow j0SingleMarked.rows 230 := by rfl
private theorem sameRow221 : sourceRow j0Physical.rows 221=
    sourceRow j0SingleMarked.rows 231 := by rfl
private theorem sameRow222 : sourceRow j0Physical.rows 222=
    sourceRow j0SingleMarked.rows 232 := by rfl
private theorem sameRow223 : sourceRow j0Physical.rows 223=
    sourceRow j0SingleMarked.rows 233 := by rfl
private theorem sameRow224 : sourceRow j0Physical.rows 224=
    sourceRow j0SingleMarked.rows 234 := by rfl
private theorem sameRow225 : sourceRow j0Physical.rows 225=
    sourceRow j0SingleMarked.rows 235 := by rfl
private theorem sameRow226 : sourceRow j0Physical.rows 226=
    sourceRow j0SingleMarked.rows 236 := by rfl
private theorem sameRow227 : sourceRow j0Physical.rows 227=
    sourceRow j0SingleMarked.rows 237 := by rfl
private theorem sameRow228 : sourceRow j0Physical.rows 228=
    sourceRow j0SingleMarked.rows 238 := by rfl
private theorem sameRow229 : sourceRow j0Physical.rows 229=
    sourceRow j0SingleMarked.rows 239 := by rfl
theorem j0_row_block5 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 200 ≤ i) (hi : i < 240) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 200).Holds (B.assignment kd)
    rw [sameRow200]
    unfold J0Ledger.assignment
    exact nodeRow210 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 201).Holds (B.assignment kd)
    rw [sameRow201]
    unfold J0Ledger.assignment
    exact nodeRow211 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 202).Holds (B.assignment kd)
    rw [sameRow202]
    unfold J0Ledger.assignment
    exact nodeRow212 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 203).Holds (B.assignment kd)
    rw [sameRow203]
    unfold J0Ledger.assignment
    exact nodeRow213 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 204).Holds (B.assignment kd)
    rw [sameRow204]
    unfold J0Ledger.assignment
    exact nodeRow214 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 205).Holds (B.assignment kd)
    rw [sameRow205]
    unfold J0Ledger.assignment
    exact nodeRow215 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · exact actualGlobalRow206 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow207 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow208 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 209).Holds (B.assignment kd)
    rw [sameRow209]
    unfold J0Ledger.assignment
    exact nodeRow219 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 210).Holds (B.assignment kd)
    rw [sameRow210]
    unfold J0Ledger.assignment
    exact nodeRow220 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 211).Holds (B.assignment kd)
    rw [sameRow211]
    unfold J0Ledger.assignment
    exact nodeRow221 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 212).Holds (B.assignment kd)
    rw [sameRow212]
    unfold J0Ledger.assignment
    exact nodeRow222 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 213).Holds (B.assignment kd)
    rw [sameRow213]
    unfold J0Ledger.assignment
    exact nodeRow223 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 214).Holds (B.assignment kd)
    rw [sameRow214]
    unfold J0Ledger.assignment
    exact nodeRow224 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 215).Holds (B.assignment kd)
    rw [sameRow215]
    unfold J0Ledger.assignment
    exact nodeRow225 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 216).Holds (B.assignment kd)
    rw [sameRow216]
    unfold J0Ledger.assignment
    exact nodeRow226 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 217).Holds (B.assignment kd)
    rw [sameRow217]
    unfold J0Ledger.assignment
    exact nodeRow227 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 218).Holds (B.assignment kd)
    rw [sameRow218]
    unfold J0Ledger.assignment
    exact nodeRow228 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 219).Holds (B.assignment kd)
    rw [sameRow219]
    unfold J0Ledger.assignment
    exact nodeRow229 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 220).Holds (B.assignment kd)
    rw [sameRow220]
    unfold J0Ledger.assignment
    exact nodeRow230 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 221).Holds (B.assignment kd)
    rw [sameRow221]
    unfold J0Ledger.assignment
    exact nodeRow231 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 222).Holds (B.assignment kd)
    rw [sameRow222]
    unfold J0Ledger.assignment
    exact nodeRow232 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 223).Holds (B.assignment kd)
    rw [sameRow223]
    unfold J0Ledger.assignment
    exact nodeRow233 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 224).Holds (B.assignment kd)
    rw [sameRow224]
    unfold J0Ledger.assignment
    exact nodeRow234 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 225).Holds (B.assignment kd)
    rw [sameRow225]
    unfold J0Ledger.assignment
    exact nodeRow235 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 226).Holds (B.assignment kd)
    rw [sameRow226]
    unfold J0Ledger.assignment
    exact nodeRow236 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 227).Holds (B.assignment kd)
    rw [sameRow227]
    unfold J0Ledger.assignment
    exact nodeRow237 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 228).Holds (B.assignment kd)
    rw [sameRow228]
    unfold J0Ledger.assignment
    exact nodeRow238 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 229).Holds (B.assignment kd)
    rw [sameRow229]
    unfold J0Ledger.assignment
    exact nodeRow239 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · exact actualGlobalRow230 B kd diff
  · exact actualGlobalRow231 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow232 B kd diff
  · exact actualGlobalRow233 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow234 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow235 B kd diff
  · exact actualGlobalRow236 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow237 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow238 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow239 d low geom deriv B p0 m21 diff tangent alphabet unpaid
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock5

-- merged module BetaKernelJ0RowBlock6
section Merged_BetaKernelJ0RowBlock6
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

private theorem sameRow240 : sourceRow j0Physical.rows 240=
    sourceRow j0SingleMarked.rows 257 := by rfl
private theorem sameRow241 : sourceRow j0Physical.rows 241=
    sourceRow j0SingleMarked.rows 258 := by rfl
private theorem sameRow242 : sourceRow j0Physical.rows 242=
    sourceRow j0SingleMarked.rows 259 := by rfl
private theorem sameRow243 : sourceRow j0Physical.rows 243=
    sourceRow j0SingleMarked.rows 260 := by rfl
private theorem sameRow244 : sourceRow j0Physical.rows 244=
    sourceRow j0SingleMarked.rows 261 := by rfl
private theorem sameRow245 : sourceRow j0Physical.rows 245=
    sourceRow j0SingleMarked.rows 262 := by rfl
private theorem sameRow246 : sourceRow j0Physical.rows 246=
    sourceRow j0SingleMarked.rows 263 := by rfl
private theorem sameRow247 : sourceRow j0Physical.rows 247=
    sourceRow j0SingleMarked.rows 264 := by rfl
private theorem sameRow248 : sourceRow j0Physical.rows 248=
    sourceRow j0SingleMarked.rows 265 := by rfl
private theorem sameRow249 : sourceRow j0Physical.rows 249=
    sourceRow j0SingleMarked.rows 266 := by rfl
private theorem sameRow250 : sourceRow j0Physical.rows 250=
    sourceRow j0SingleMarked.rows 267 := by rfl
private theorem sameRow251 : sourceRow j0Physical.rows 251=
    sourceRow j0SingleMarked.rows 268 := by rfl
private theorem sameRow252 : sourceRow j0Physical.rows 252=
    sourceRow j0SingleMarked.rows 269 := by rfl
private theorem sameRow253 : sourceRow j0Physical.rows 253=
    sourceRow j0SingleMarked.rows 270 := by rfl
private theorem sameRow254 : sourceRow j0Physical.rows 254=
    sourceRow j0SingleMarked.rows 271 := by rfl
private theorem sameRow255 : sourceRow j0Physical.rows 255=
    sourceRow j0SingleMarked.rows 272 := by rfl
private theorem sameRow256 : sourceRow j0Physical.rows 256=
    sourceRow j0SingleMarked.rows 273 := by rfl
private theorem sameRow257 : sourceRow j0Physical.rows 257=
    sourceRow j0SingleMarked.rows 274 := by rfl
private theorem sameRow258 : sourceRow j0Physical.rows 258=
    sourceRow j0SingleMarked.rows 275 := by rfl
private theorem sameRow259 : sourceRow j0Physical.rows 259=
    sourceRow j0SingleMarked.rows 276 := by rfl
private theorem sameRow260 : sourceRow j0Physical.rows 260=
    sourceRow j0SingleMarked.rows 277 := by rfl
private theorem sameRow261 : sourceRow j0Physical.rows 261=
    sourceRow j0SingleMarked.rows 278 := by rfl
private theorem sameRow262 : sourceRow j0Physical.rows 262=
    sourceRow j0SingleMarked.rows 279 := by rfl
private theorem sameRow263 : sourceRow j0Physical.rows 263=
    sourceRow j0SingleMarked.rows 280 := by rfl
private theorem sameRow264 : sourceRow j0Physical.rows 264=
    sourceRow j0SingleMarked.rows 281 := by rfl
private theorem sameRow265 : sourceRow j0Physical.rows 265=
    sourceRow j0SingleMarked.rows 282 := by rfl
private theorem sameRow266 : sourceRow j0Physical.rows 266=
    sourceRow j0SingleMarked.rows 283 := by rfl
private theorem sameRow267 : sourceRow j0Physical.rows 267=
    sourceRow j0SingleMarked.rows 284 := by rfl
private theorem sameRow268 : sourceRow j0Physical.rows 268=
    sourceRow j0SingleMarked.rows 285 := by rfl
private theorem sameRow269 : sourceRow j0Physical.rows 269=
    sourceRow j0SingleMarked.rows 286 := by rfl
private theorem sameRow270 : sourceRow j0Physical.rows 270=
    sourceRow j0SingleMarked.rows 287 := by rfl
private theorem sameRow271 : sourceRow j0Physical.rows 271=
    sourceRow j0SingleMarked.rows 288 := by rfl
private theorem sameRow272 : sourceRow j0Physical.rows 272=
    sourceRow j0SingleMarked.rows 289 := by rfl
private theorem sameRow273 : sourceRow j0Physical.rows 273=
    sourceRow j0SingleMarked.rows 290 := by rfl
private theorem sameRow274 : sourceRow j0Physical.rows 274=
    sourceRow j0SingleMarked.rows 291 := by rfl
private theorem sameRow275 : sourceRow j0Physical.rows 275=
    sourceRow j0SingleMarked.rows 292 := by rfl
private theorem sameRow276 : sourceRow j0Physical.rows 276=
    sourceRow j0SingleMarked.rows 293 := by rfl
private theorem sameRow277 : sourceRow j0Physical.rows 277=
    sourceRow j0SingleMarked.rows 294 := by rfl
private theorem sameRow278 : sourceRow j0Physical.rows 278=
    sourceRow j0SingleMarked.rows 295 := by rfl
private theorem sameRow279 : sourceRow j0Physical.rows 279=
    sourceRow j0SingleMarked.rows 296 := by rfl
theorem j0_row_block6 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 240 ≤ i) (hi : i < 280) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 240).Holds (B.assignment kd)
    rw [sameRow240]
    change (sourceRow j0SingleMarked.rows 257).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 257=sourceRow j0.rows 186 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 186 (Or.inr (Or.inl ⟨77,rfl⟩))
  · change (sourceRow j0Physical.rows 241).Holds (B.assignment kd)
    rw [sameRow241]
    change (sourceRow j0SingleMarked.rows 258).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 258=sourceRow j0.rows 307 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 307 (Or.inr (Or.inl ⟨78,rfl⟩))
  · change (sourceRow j0Physical.rows 242).Holds (B.assignment kd)
    rw [sameRow242]
    change (sourceRow j0SingleMarked.rows 259).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 259=sourceRow j0.rows 82 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 82 (Or.inr (Or.inl ⟨87,rfl⟩))
  · change (sourceRow j0Physical.rows 243).Holds (B.assignment kd)
    rw [sameRow243]
    change (sourceRow j0SingleMarked.rows 260).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 260=sourceRow j0.rows 438 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 438 (Or.inr (Or.inl ⟨88,rfl⟩))
  · change (sourceRow j0Physical.rows 244).Holds (B.assignment kd)
    rw [sameRow244]
    change (sourceRow j0SingleMarked.rows 261).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 261=sourceRow j0.rows 170 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 170 (Or.inr (Or.inl ⟨89,rfl⟩))
  · change (sourceRow j0Physical.rows 245).Holds (B.assignment kd)
    rw [sameRow245]
    change (sourceRow j0SingleMarked.rows 262).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 262=sourceRow j0.rows 268 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 268 (Or.inr (Or.inl ⟨90,rfl⟩))
  · change (sourceRow j0Physical.rows 246).Holds (B.assignment kd)
    rw [sameRow246]
    change (sourceRow j0SingleMarked.rows 263).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 263=sourceRow j0.rows 265 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 265 (Or.inr (Or.inl ⟨91,rfl⟩))
  · change (sourceRow j0Physical.rows 247).Holds (B.assignment kd)
    rw [sameRow247]
    change (sourceRow j0SingleMarked.rows 264).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 264=sourceRow j0.rows 142 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 142 (Or.inr (Or.inl ⟨92,rfl⟩))
  · change (sourceRow j0Physical.rows 248).Holds (B.assignment kd)
    rw [sameRow248]
    change (sourceRow j0SingleMarked.rows 265).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 265=sourceRow j0.rows 108 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 108 (Or.inr (Or.inl ⟨93,rfl⟩))
  · change (sourceRow j0Physical.rows 249).Holds (B.assignment kd)
    rw [sameRow249]
    change (sourceRow j0SingleMarked.rows 266).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 266=sourceRow j0.rows 77 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 77 (Or.inr (Or.inl ⟨94,rfl⟩))
  · change (sourceRow j0Physical.rows 250).Holds (B.assignment kd)
    rw [sameRow250]
    change (sourceRow j0SingleMarked.rows 267).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 267=sourceRow j0.rows 464 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 464 (Or.inr (Or.inl ⟨95,rfl⟩))
  · change (sourceRow j0Physical.rows 251).Holds (B.assignment kd)
    rw [sameRow251]
    change (sourceRow j0SingleMarked.rows 268).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 268=sourceRow j0.rows 25 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 25 (Or.inr (Or.inl ⟨96,rfl⟩))
  · change (sourceRow j0Physical.rows 252).Holds (B.assignment kd)
    rw [sameRow252]
    change (sourceRow j0SingleMarked.rows 269).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 269=sourceRow j0.rows 203 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 203 (Or.inr (Or.inl ⟨79,rfl⟩))
  · change (sourceRow j0Physical.rows 253).Holds (B.assignment kd)
    rw [sameRow253]
    change (sourceRow j0SingleMarked.rows 270).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 270=sourceRow j0.rows 218 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 218 (Or.inr (Or.inl ⟨97,rfl⟩))
  · change (sourceRow j0Physical.rows 254).Holds (B.assignment kd)
    rw [sameRow254]
    change (sourceRow j0SingleMarked.rows 271).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 271=sourceRow j0.rows 200 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 200 (Or.inr (Or.inl ⟨80,rfl⟩))
  · change (sourceRow j0Physical.rows 255).Holds (B.assignment kd)
    rw [sameRow255]
    change (sourceRow j0SingleMarked.rows 272).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 272=sourceRow j0.rows 37 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 37 (Or.inr (Or.inl ⟨81,rfl⟩))
  · change (sourceRow j0Physical.rows 256).Holds (B.assignment kd)
    rw [sameRow256]
    change (sourceRow j0SingleMarked.rows 273).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 273=sourceRow j0.rows 224 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 224 (Or.inr (Or.inl ⟨82,rfl⟩))
  · change (sourceRow j0Physical.rows 257).Holds (B.assignment kd)
    rw [sameRow257]
    change (sourceRow j0SingleMarked.rows 274).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 274=sourceRow j0.rows 454 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 454 (Or.inr (Or.inl ⟨83,rfl⟩))
  · change (sourceRow j0Physical.rows 258).Holds (B.assignment kd)
    rw [sameRow258]
    change (sourceRow j0SingleMarked.rows 275).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 275=sourceRow j0.rows 65 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 65 (Or.inr (Or.inl ⟨84,rfl⟩))
  · change (sourceRow j0Physical.rows 259).Holds (B.assignment kd)
    rw [sameRow259]
    change (sourceRow j0SingleMarked.rows 276).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 276=sourceRow j0.rows 401 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 401 (Or.inr (Or.inl ⟨85,rfl⟩))
  · change (sourceRow j0Physical.rows 260).Holds (B.assignment kd)
    rw [sameRow260]
    change (sourceRow j0SingleMarked.rows 277).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 277=sourceRow j0.rows 84 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 84 (Or.inr (Or.inl ⟨86,rfl⟩))
  · change (sourceRow j0Physical.rows 261).Holds (B.assignment kd)
    rw [sameRow261]
    change (sourceRow j0SingleMarked.rows 278).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 278=sourceRow j0.rows 191 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 191 (Or.inr (Or.inl ⟨32,rfl⟩))
  · change (sourceRow j0Physical.rows 262).Holds (B.assignment kd)
    rw [sameRow262]
    change (sourceRow j0SingleMarked.rows 279).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 279=sourceRow j0.rows 234 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 234 (Or.inr (Or.inl ⟨33,rfl⟩))
  · change (sourceRow j0Physical.rows 263).Holds (B.assignment kd)
    rw [sameRow263]
    change (sourceRow j0SingleMarked.rows 280).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 280=sourceRow j0.rows 140 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 140 (Or.inr (Or.inl ⟨42,rfl⟩))
  · change (sourceRow j0Physical.rows 264).Holds (B.assignment kd)
    rw [sameRow264]
    change (sourceRow j0SingleMarked.rows 281).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 281=sourceRow j0.rows 416 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 416 (Or.inr (Or.inl ⟨43,rfl⟩))
  · change (sourceRow j0Physical.rows 265).Holds (B.assignment kd)
    rw [sameRow265]
    change (sourceRow j0SingleMarked.rows 282).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 282=sourceRow j0.rows 226 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 226 (Or.inr (Or.inl ⟨44,rfl⟩))
  · change (sourceRow j0Physical.rows 266).Holds (B.assignment kd)
    rw [sameRow266]
    change (sourceRow j0SingleMarked.rows 283).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 283=sourceRow j0.rows 180 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 180 (Or.inr (Or.inl ⟨45,rfl⟩))
  · change (sourceRow j0Physical.rows 267).Holds (B.assignment kd)
    rw [sameRow267]
    change (sourceRow j0SingleMarked.rows 284).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 284=sourceRow j0.rows 431 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 431 (Or.inr (Or.inl ⟨46,rfl⟩))
  · change (sourceRow j0Physical.rows 268).Holds (B.assignment kd)
    rw [sameRow268]
    change (sourceRow j0SingleMarked.rows 285).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 285=sourceRow j0.rows 147 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 147 (Or.inr (Or.inl ⟨47,rfl⟩))
  · change (sourceRow j0Physical.rows 269).Holds (B.assignment kd)
    rw [sameRow269]
    change (sourceRow j0SingleMarked.rows 286).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 286=sourceRow j0.rows 120 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 120 (Or.inr (Or.inl ⟨48,rfl⟩))
  · change (sourceRow j0Physical.rows 270).Holds (B.assignment kd)
    rw [sameRow270]
    change (sourceRow j0SingleMarked.rows 287).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 287=sourceRow j0.rows 260 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 260 (Or.inr (Or.inl ⟨49,rfl⟩))
  · change (sourceRow j0Physical.rows 271).Holds (B.assignment kd)
    rw [sameRow271]
    change (sourceRow j0SingleMarked.rows 288).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 288=sourceRow j0.rows 187 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 187 (Or.inr (Or.inl ⟨50,rfl⟩))
  · change (sourceRow j0Physical.rows 272).Holds (B.assignment kd)
    rw [sameRow272]
    change (sourceRow j0SingleMarked.rows 289).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 289=sourceRow j0.rows 446 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 446 (Or.inr (Or.inl ⟨51,rfl⟩))
  · change (sourceRow j0Physical.rows 273).Holds (B.assignment kd)
    rw [sameRow273]
    change (sourceRow j0SingleMarked.rows 290).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 290=sourceRow j0.rows 110 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 110 (Or.inr (Or.inl ⟨34,rfl⟩))
  · change (sourceRow j0Physical.rows 274).Holds (B.assignment kd)
    rw [sameRow274]
    change (sourceRow j0SingleMarked.rows 291).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 291=sourceRow j0.rows 267 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 267 (Or.inr (Or.inl ⟨52,rfl⟩))
  · change (sourceRow j0Physical.rows 275).Holds (B.assignment kd)
    rw [sameRow275]
    change (sourceRow j0SingleMarked.rows 292).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 292=sourceRow j0.rows 266 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 266 (Or.inr (Or.inl ⟨53,rfl⟩))
  · change (sourceRow j0Physical.rows 276).Holds (B.assignment kd)
    rw [sameRow276]
    change (sourceRow j0SingleMarked.rows 293).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 293=sourceRow j0.rows 404 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 404 (Or.inr (Or.inl ⟨35,rfl⟩))
  · change (sourceRow j0Physical.rows 277).Holds (B.assignment kd)
    rw [sameRow277]
    change (sourceRow j0SingleMarked.rows 294).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 294=sourceRow j0.rows 43 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 43 (Or.inr (Or.inl ⟨36,rfl⟩))
  · change (sourceRow j0Physical.rows 278).Holds (B.assignment kd)
    rw [sameRow278]
    change (sourceRow j0SingleMarked.rows 295).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 295=sourceRow j0.rows 88 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 88 (Or.inr (Or.inl ⟨37,rfl⟩))
  · change (sourceRow j0Physical.rows 279).Holds (B.assignment kd)
    rw [sameRow279]
    change (sourceRow j0SingleMarked.rows 296).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 296=sourceRow j0.rows 439 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 439 (Or.inr (Or.inl ⟨38,rfl⟩))
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock6

-- merged module BetaKernelJ0RowBlock7
section Merged_BetaKernelJ0RowBlock7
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

private theorem sameRow280 : sourceRow j0Physical.rows 280=
    sourceRow j0SingleMarked.rows 297 := by rfl
private theorem sameRow281 : sourceRow j0Physical.rows 281=
    sourceRow j0SingleMarked.rows 298 := by rfl
private theorem sameRow282 : sourceRow j0Physical.rows 282=
    sourceRow j0SingleMarked.rows 299 := by rfl
private theorem sameRow283 : sourceRow j0Physical.rows 283=
    sourceRow j0SingleMarked.rows 300 := by rfl
private theorem sameRow284 : sourceRow j0Physical.rows 284=
    sourceRow j0SingleMarked.rows 301 := by rfl
private theorem sameRow285 : sourceRow j0Physical.rows 285=
    sourceRow j0SingleMarked.rows 302 := by rfl
private theorem sameRow286 : sourceRow j0Physical.rows 286=
    sourceRow j0SingleMarked.rows 303 := by rfl
private theorem sameRow287 : sourceRow j0Physical.rows 287=
    sourceRow j0SingleMarked.rows 304 := by rfl
private theorem sameRow288 : sourceRow j0Physical.rows 288=
    sourceRow j0SingleMarked.rows 305 := by rfl
private theorem sameRow289 : sourceRow j0Physical.rows 289=
    sourceRow j0SingleMarked.rows 306 := by rfl
private theorem sameRow290 : sourceRow j0Physical.rows 290=
    sourceRow j0SingleMarked.rows 307 := by rfl
private theorem sameRow291 : sourceRow j0Physical.rows 291=
    sourceRow j0SingleMarked.rows 308 := by rfl
private theorem sameRow292 : sourceRow j0Physical.rows 292=
    sourceRow j0SingleMarked.rows 309 := by rfl
private theorem sameRow293 : sourceRow j0Physical.rows 293=
    sourceRow j0SingleMarked.rows 310 := by rfl
private theorem sameRow294 : sourceRow j0Physical.rows 294=
    sourceRow j0SingleMarked.rows 311 := by rfl
private theorem sameRow295 : sourceRow j0Physical.rows 295=
    sourceRow j0SingleMarked.rows 312 := by rfl
private theorem sameRow296 : sourceRow j0Physical.rows 296=
    sourceRow j0SingleMarked.rows 313 := by rfl
private theorem sameRow297 : sourceRow j0Physical.rows 297=
    sourceRow j0SingleMarked.rows 314 := by rfl
private theorem sameRow298 : sourceRow j0Physical.rows 298=
    sourceRow j0SingleMarked.rows 315 := by rfl
private theorem sameRow299 : sourceRow j0Physical.rows 299=
    sourceRow j0SingleMarked.rows 316 := by rfl
private theorem sameRow300 : sourceRow j0Physical.rows 300=
    sourceRow j0SingleMarked.rows 317 := by rfl
private theorem sameRow301 : sourceRow j0Physical.rows 301=
    sourceRow j0SingleMarked.rows 318 := by rfl
private theorem sameRow302 : sourceRow j0Physical.rows 302=
    sourceRow j0SingleMarked.rows 319 := by rfl
private theorem sameRow303 : sourceRow j0Physical.rows 303=
    sourceRow j0SingleMarked.rows 320 := by rfl
private theorem sameRow304 : sourceRow j0Physical.rows 304=
    sourceRow j0SingleMarked.rows 321 := by rfl
private theorem sameRow305 : sourceRow j0Physical.rows 305=
    sourceRow j0SingleMarked.rows 322 := by rfl
private theorem sameRow308 : sourceRow j0Physical.rows 308=
    sourceRow j0SingleMarked.rows 325 := by rfl
private theorem sameRow309 : sourceRow j0Physical.rows 309=
    sourceRow j0SingleMarked.rows 326 := by rfl
private theorem sameRow310 : sourceRow j0Physical.rows 310=
    sourceRow j0SingleMarked.rows 327 := by rfl
private theorem sameRow311 : sourceRow j0Physical.rows 311=
    sourceRow j0SingleMarked.rows 328 := by rfl
private theorem sameRow312 : sourceRow j0Physical.rows 312=
    sourceRow j0SingleMarked.rows 329 := by rfl
private theorem sameRow313 : sourceRow j0Physical.rows 313=
    sourceRow j0SingleMarked.rows 330 := by rfl
private theorem sameRow314 : sourceRow j0Physical.rows 314=
    sourceRow j0SingleMarked.rows 331 := by rfl
private theorem sameRow315 : sourceRow j0Physical.rows 315=
    sourceRow j0SingleMarked.rows 332 := by rfl
private theorem sameRow316 : sourceRow j0Physical.rows 316=
    sourceRow j0SingleMarked.rows 333 := by rfl
private theorem sameRow317 : sourceRow j0Physical.rows 317=
    sourceRow j0SingleMarked.rows 334 := by rfl
private theorem sameRow318 : sourceRow j0Physical.rows 318=
    sourceRow j0SingleMarked.rows 335 := by rfl
private theorem sameRow319 : sourceRow j0Physical.rows 319=
    sourceRow j0SingleMarked.rows 336 := by rfl
theorem j0_row_block7 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 280 ≤ i) (hi : i < 320) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 280).Holds (B.assignment kd)
    rw [sameRow280]
    change (sourceRow j0SingleMarked.rows 297).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 297=sourceRow j0.rows 403 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 403 (Or.inr (Or.inl ⟨39,rfl⟩))
  · change (sourceRow j0Physical.rows 281).Holds (B.assignment kd)
    rw [sameRow281]
    change (sourceRow j0SingleMarked.rows 298).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 298=sourceRow j0.rows 304 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 304 (Or.inr (Or.inl ⟨40,rfl⟩))
  · change (sourceRow j0Physical.rows 282).Holds (B.assignment kd)
    rw [sameRow282]
    change (sourceRow j0SingleMarked.rows 299).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 299=sourceRow j0.rows 146 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 146 (Or.inr (Or.inl ⟨41,rfl⟩))
  · change (sourceRow j0Physical.rows 283).Holds (B.assignment kd)
    rw [sameRow283]
    change (sourceRow j0SingleMarked.rows 300).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 300=sourceRow j0.rows 18 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 18 (Or.inr (Or.inl ⟨54,rfl⟩))
  · change (sourceRow j0Physical.rows 284).Holds (B.assignment kd)
    rw [sameRow284]
    change (sourceRow j0SingleMarked.rows 301).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 301=sourceRow j0.rows 255 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 255 (Or.inr (Or.inl ⟨55,rfl⟩))
  · change (sourceRow j0Physical.rows 285).Holds (B.assignment kd)
    rw [sameRow285]
    change (sourceRow j0SingleMarked.rows 302).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 302=sourceRow j0.rows 7 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 7 (Or.inr (Or.inl ⟨64,rfl⟩))
  · change (sourceRow j0Physical.rows 286).Holds (B.assignment kd)
    rw [sameRow286]
    change (sourceRow j0SingleMarked.rows 303).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 303=sourceRow j0.rows 451 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 451 (Or.inr (Or.inl ⟨65,rfl⟩))
  · change (sourceRow j0Physical.rows 287).Holds (B.assignment kd)
    rw [sameRow287]
    change (sourceRow j0SingleMarked.rows 304).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 304=sourceRow j0.rows 210 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 210 (Or.inr (Or.inl ⟨66,rfl⟩))
  · change (sourceRow j0Physical.rows 288).Holds (B.assignment kd)
    rw [sameRow288]
    change (sourceRow j0SingleMarked.rows 305).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 305=sourceRow j0.rows 334 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 334 (Or.inr (Or.inl ⟨67,rfl⟩))
  · change (sourceRow j0Physical.rows 289).Holds (B.assignment kd)
    rw [sameRow289]
    change (sourceRow j0SingleMarked.rows 306).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 306=sourceRow j0.rows 81 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 81 (Or.inr (Or.inl ⟨68,rfl⟩))
  · change (sourceRow j0Physical.rows 290).Holds (B.assignment kd)
    rw [sameRow290]
    change (sourceRow j0SingleMarked.rows 307).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 307=sourceRow j0.rows 257 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 257 (Or.inr (Or.inl ⟨69,rfl⟩))
  · change (sourceRow j0Physical.rows 291).Holds (B.assignment kd)
    rw [sameRow291]
    change (sourceRow j0SingleMarked.rows 308).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 308=sourceRow j0.rows 97 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 97 (Or.inr (Or.inl ⟨70,rfl⟩))
  · change (sourceRow j0Physical.rows 292).Holds (B.assignment kd)
    rw [sameRow292]
    change (sourceRow j0SingleMarked.rows 309).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 309=sourceRow j0.rows 343 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 343 (Or.inr (Or.inl ⟨71,rfl⟩))
  · change (sourceRow j0Physical.rows 293).Holds (B.assignment kd)
    rw [sameRow293]
    change (sourceRow j0SingleMarked.rows 310).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 310=sourceRow j0.rows 30 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 30 (Or.inr (Or.inl ⟨72,rfl⟩))
  · change (sourceRow j0Physical.rows 294).Holds (B.assignment kd)
    rw [sameRow294]
    change (sourceRow j0SingleMarked.rows 311).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 311=sourceRow j0.rows 105 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 105 (Or.inr (Or.inl ⟨73,rfl⟩))
  · change (sourceRow j0Physical.rows 295).Holds (B.assignment kd)
    rw [sameRow295]
    change (sourceRow j0SingleMarked.rows 312).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 312=sourceRow j0.rows 29 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 29 (Or.inr (Or.inl ⟨56,rfl⟩))
  · change (sourceRow j0Physical.rows 296).Holds (B.assignment kd)
    rw [sameRow296]
    change (sourceRow j0SingleMarked.rows 313).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 313=sourceRow j0.rows 6 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 6 (Or.inr (Or.inl ⟨74,rfl⟩))
  · change (sourceRow j0Physical.rows 297).Holds (B.assignment kd)
    rw [sameRow297]
    change (sourceRow j0SingleMarked.rows 314).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 314=sourceRow j0.rows 408 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 408 (Or.inr (Or.inl ⟨75,rfl⟩))
  · change (sourceRow j0Physical.rows 298).Holds (B.assignment kd)
    rw [sameRow298]
    change (sourceRow j0SingleMarked.rows 315).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 315=sourceRow j0.rows 24 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 24 (Or.inr (Or.inl ⟨76,rfl⟩))
  · change (sourceRow j0Physical.rows 299).Holds (B.assignment kd)
    rw [sameRow299]
    change (sourceRow j0SingleMarked.rows 316).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 316=sourceRow j0.rows 473 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 473 (Or.inr (Or.inl ⟨57,rfl⟩))
  · change (sourceRow j0Physical.rows 300).Holds (B.assignment kd)
    rw [sameRow300]
    change (sourceRow j0SingleMarked.rows 317).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 317=sourceRow j0.rows 303 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 303 (Or.inr (Or.inl ⟨58,rfl⟩))
  · change (sourceRow j0Physical.rows 301).Holds (B.assignment kd)
    rw [sameRow301]
    change (sourceRow j0SingleMarked.rows 318).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 318=sourceRow j0.rows 69 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 69 (Or.inr (Or.inl ⟨59,rfl⟩))
  · change (sourceRow j0Physical.rows 302).Holds (B.assignment kd)
    rw [sameRow302]
    change (sourceRow j0SingleMarked.rows 319).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 319=sourceRow j0.rows 407 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 407 (Or.inr (Or.inl ⟨60,rfl⟩))
  · change (sourceRow j0Physical.rows 303).Holds (B.assignment kd)
    rw [sameRow303]
    change (sourceRow j0SingleMarked.rows 320).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 320=sourceRow j0.rows 231 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 231 (Or.inr (Or.inl ⟨61,rfl⟩))
  · change (sourceRow j0Physical.rows 304).Holds (B.assignment kd)
    rw [sameRow304]
    change (sourceRow j0SingleMarked.rows 321).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 321=sourceRow j0.rows 377 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 377 (Or.inr (Or.inl ⟨62,rfl⟩))
  · change (sourceRow j0Physical.rows 305).Holds (B.assignment kd)
    rw [sameRow305]
    change (sourceRow j0SingleMarked.rows 322).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 322=sourceRow j0.rows 160 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 160 (Or.inr (Or.inl ⟨63,rfl⟩))
  · exact actualGlobalRow306 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow307 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 308).Holds (B.assignment kd)
    rw [sameRow308]
    unfold J0Ledger.assignment
    exact nodeRow325 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 309).Holds (B.assignment kd)
    rw [sameRow309]
    unfold J0Ledger.assignment
    exact nodeRow326 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 310).Holds (B.assignment kd)
    rw [sameRow310]
    unfold J0Ledger.assignment
    exact nodeRow327 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 311).Holds (B.assignment kd)
    rw [sameRow311]
    unfold J0Ledger.assignment
    exact nodeRow328 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 312).Holds (B.assignment kd)
    rw [sameRow312]
    unfold J0Ledger.assignment
    exact nodeRow329 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 313).Holds (B.assignment kd)
    rw [sameRow313]
    unfold J0Ledger.assignment
    exact nodeRow330 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 314).Holds (B.assignment kd)
    rw [sameRow314]
    unfold J0Ledger.assignment
    exact nodeRow331 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 315).Holds (B.assignment kd)
    rw [sameRow315]
    unfold J0Ledger.assignment
    exact nodeRow332 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 316).Holds (B.assignment kd)
    rw [sameRow316]
    unfold J0Ledger.assignment
    exact nodeRow333 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 317).Holds (B.assignment kd)
    rw [sameRow317]
    unfold J0Ledger.assignment
    exact nodeRow334 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 318).Holds (B.assignment kd)
    rw [sameRow318]
    unfold J0Ledger.assignment
    exact nodeRow335 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 319).Holds (B.assignment kd)
    rw [sameRow319]
    unfold J0Ledger.assignment
    exact nodeRow336 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock7

-- merged module BetaKernelJ0RowBlock8
section Merged_BetaKernelJ0RowBlock8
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

private theorem sameRow320 : sourceRow j0Physical.rows 320=
    sourceRow j0SingleMarked.rows 337 := by rfl
private theorem sameRow321 : sourceRow j0Physical.rows 321=
    sourceRow j0SingleMarked.rows 338 := by rfl
private theorem sameRow322 : sourceRow j0Physical.rows 322=
    sourceRow j0SingleMarked.rows 339 := by rfl
private theorem sameRow323 : sourceRow j0Physical.rows 323=
    sourceRow j0SingleMarked.rows 340 := by rfl
private theorem sameRow324 : sourceRow j0Physical.rows 324=
    sourceRow j0SingleMarked.rows 341 := by rfl
private theorem sameRow325 : sourceRow j0Physical.rows 325=
    sourceRow j0SingleMarked.rows 342 := by rfl
private theorem sameRow326 : sourceRow j0Physical.rows 326=
    sourceRow j0SingleMarked.rows 343 := by rfl
private theorem sameRow327 : sourceRow j0Physical.rows 327=
    sourceRow j0SingleMarked.rows 344 := by rfl
private theorem sameRow328 : sourceRow j0Physical.rows 328=
    sourceRow j0SingleMarked.rows 345 := by rfl
private theorem sameRow329 : sourceRow j0Physical.rows 329=
    sourceRow j0SingleMarked.rows 346 := by rfl
private theorem sameRow330 : sourceRow j0Physical.rows 330=
    sourceRow j0SingleMarked.rows 347 := by rfl
private theorem sameRow331 : sourceRow j0Physical.rows 331=
    sourceRow j0SingleMarked.rows 348 := by rfl
private theorem sameRow332 : sourceRow j0Physical.rows 332=
    sourceRow j0SingleMarked.rows 349 := by rfl
private theorem sameRow333 : sourceRow j0Physical.rows 333=
    sourceRow j0SingleMarked.rows 350 := by rfl
private theorem sameRow334 : sourceRow j0Physical.rows 334=
    sourceRow j0SingleMarked.rows 351 := by rfl
private theorem sameRow337 : sourceRow j0Physical.rows 337=
    sourceRow j0SingleMarked.rows 354 := by rfl
private theorem sameRow338 : sourceRow j0Physical.rows 338=
    sourceRow j0SingleMarked.rows 355 := by rfl
private theorem sameRow339 : sourceRow j0Physical.rows 339=
    sourceRow j0SingleMarked.rows 356 := by rfl
private theorem sameRow340 : sourceRow j0Physical.rows 340=
    sourceRow j0SingleMarked.rows 357 := by rfl
private theorem sameRow341 : sourceRow j0Physical.rows 341=
    sourceRow j0SingleMarked.rows 358 := by rfl
private theorem sameRow342 : sourceRow j0Physical.rows 342=
    sourceRow j0SingleMarked.rows 359 := by rfl
private theorem sameRow345 : sourceRow j0Physical.rows 345=
    sourceRow j0SingleMarked.rows 360 := by rfl
private theorem sameRow346 : sourceRow j0Physical.rows 346=
    sourceRow j0SingleMarked.rows 361 := by rfl
private theorem sameRow347 : sourceRow j0Physical.rows 347=
    sourceRow j0SingleMarked.rows 362 := by rfl
private theorem sameRow348 : sourceRow j0Physical.rows 348=
    sourceRow j0SingleMarked.rows 363 := by rfl
private theorem sameRow349 : sourceRow j0Physical.rows 349=
    sourceRow j0SingleMarked.rows 364 := by rfl
private theorem sameRow350 : sourceRow j0Physical.rows 350=
    sourceRow j0SingleMarked.rows 365 := by rfl
private theorem sameRow351 : sourceRow j0Physical.rows 351=
    sourceRow j0SingleMarked.rows 366 := by rfl
private theorem sameRow352 : sourceRow j0Physical.rows 352=
    sourceRow j0SingleMarked.rows 367 := by rfl
private theorem sameRow353 : sourceRow j0Physical.rows 353=
    sourceRow j0SingleMarked.rows 368 := by rfl
private theorem sameRow354 : sourceRow j0Physical.rows 354=
    sourceRow j0SingleMarked.rows 369 := by rfl
private theorem sameRow355 : sourceRow j0Physical.rows 355=
    sourceRow j0SingleMarked.rows 370 := by rfl
private theorem sameRow356 : sourceRow j0Physical.rows 356=
    sourceRow j0SingleMarked.rows 371 := by rfl
private theorem sameRow357 : sourceRow j0Physical.rows 357=
    sourceRow j0SingleMarked.rows 372 := by rfl
private theorem sameRow358 : sourceRow j0Physical.rows 358=
    sourceRow j0SingleMarked.rows 373 := by rfl
private theorem sameRow359 : sourceRow j0Physical.rows 359=
    sourceRow j0SingleMarked.rows 374 := by rfl
theorem j0_row_block8 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 320 ≤ i) (hi : i < 360) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 320).Holds (B.assignment kd)
    rw [sameRow320]
    unfold J0Ledger.assignment
    exact nodeRow337 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 321).Holds (B.assignment kd)
    rw [sameRow321]
    unfold J0Ledger.assignment
    exact nodeRow338 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 322).Holds (B.assignment kd)
    rw [sameRow322]
    unfold J0Ledger.assignment
    exact nodeRow339 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 323).Holds (B.assignment kd)
    rw [sameRow323]
    unfold J0Ledger.assignment
    exact nodeRow340 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 324).Holds (B.assignment kd)
    rw [sameRow324]
    unfold J0Ledger.assignment
    exact nodeRow341 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 325).Holds (B.assignment kd)
    rw [sameRow325]
    unfold J0Ledger.assignment
    exact nodeRow342 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 326).Holds (B.assignment kd)
    rw [sameRow326]
    unfold J0Ledger.assignment
    exact nodeRow343 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 327).Holds (B.assignment kd)
    rw [sameRow327]
    unfold J0Ledger.assignment
    exact nodeRow344 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 328).Holds (B.assignment kd)
    rw [sameRow328]
    unfold J0Ledger.assignment
    exact nodeRow345 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 329).Holds (B.assignment kd)
    rw [sameRow329]
    unfold J0Ledger.assignment
    exact nodeRow346 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 330).Holds (B.assignment kd)
    rw [sameRow330]
    unfold J0Ledger.assignment
    exact nodeRow347 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 331).Holds (B.assignment kd)
    rw [sameRow331]
    unfold J0Ledger.assignment
    exact nodeRow348 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 332).Holds (B.assignment kd)
    rw [sameRow332]
    unfold J0Ledger.assignment
    exact nodeRow349 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 333).Holds (B.assignment kd)
    rw [sameRow333]
    unfold J0Ledger.assignment
    exact nodeRow350 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 334).Holds (B.assignment kd)
    rw [sameRow334]
    unfold J0Ledger.assignment
    exact nodeRow351 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · exact actualGlobalRow335 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow336 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 337).Holds (B.assignment kd)
    rw [sameRow337]
    unfold J0Ledger.assignment
    exact nodeRow354 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 338).Holds (B.assignment kd)
    rw [sameRow338]
    unfold J0Ledger.assignment
    exact nodeRow355 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 339).Holds (B.assignment kd)
    rw [sameRow339]
    unfold J0Ledger.assignment
    exact nodeRow356 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 340).Holds (B.assignment kd)
    rw [sameRow340]
    unfold J0Ledger.assignment
    exact nodeRow357 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 341).Holds (B.assignment kd)
    rw [sameRow341]
    unfold J0Ledger.assignment
    exact nodeRow358 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 342).Holds (B.assignment kd)
    rw [sameRow342]
    unfold J0Ledger.assignment
    exact nodeRow359 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · exact actualGlobalRow343 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow344 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 345).Holds (B.assignment kd)
    rw [sameRow345]
    unfold J0Ledger.assignment
    exact nodeRow360 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 346).Holds (B.assignment kd)
    rw [sameRow346]
    unfold J0Ledger.assignment
    exact nodeRow361 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 347).Holds (B.assignment kd)
    rw [sameRow347]
    unfold J0Ledger.assignment
    exact nodeRow362 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 348).Holds (B.assignment kd)
    rw [sameRow348]
    unfold J0Ledger.assignment
    exact nodeRow363 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 349).Holds (B.assignment kd)
    rw [sameRow349]
    unfold J0Ledger.assignment
    exact nodeRow364 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 350).Holds (B.assignment kd)
    rw [sameRow350]
    unfold J0Ledger.assignment
    exact nodeRow365 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 351).Holds (B.assignment kd)
    rw [sameRow351]
    unfold J0Ledger.assignment
    exact nodeRow366 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 352).Holds (B.assignment kd)
    rw [sameRow352]
    unfold J0Ledger.assignment
    exact nodeRow367 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 353).Holds (B.assignment kd)
    rw [sameRow353]
    unfold J0Ledger.assignment
    exact nodeRow368 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 354).Holds (B.assignment kd)
    rw [sameRow354]
    unfold J0Ledger.assignment
    exact nodeRow369 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 355).Holds (B.assignment kd)
    rw [sameRow355]
    unfold J0Ledger.assignment
    exact nodeRow370 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 356).Holds (B.assignment kd)
    rw [sameRow356]
    unfold J0Ledger.assignment
    exact nodeRow371 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 357).Holds (B.assignment kd)
    rw [sameRow357]
    unfold J0Ledger.assignment
    exact nodeRow372 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 358).Holds (B.assignment kd)
    rw [sameRow358]
    unfold J0Ledger.assignment
    exact nodeRow373 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 359).Holds (B.assignment kd)
    rw [sameRow359]
    unfold J0Ledger.assignment
    exact nodeRow374 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock8

-- merged module BetaKernelJ0RowBlock9
section Merged_BetaKernelJ0RowBlock9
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

private theorem sameRow360 : sourceRow j0Physical.rows 360=
    sourceRow j0SingleMarked.rows 375 := by rfl
private theorem sameRow361 : sourceRow j0Physical.rows 361=
    sourceRow j0SingleMarked.rows 376 := by rfl
private theorem sameRow362 : sourceRow j0Physical.rows 362=
    sourceRow j0SingleMarked.rows 377 := by rfl
private theorem sameRow363 : sourceRow j0Physical.rows 363=
    sourceRow j0SingleMarked.rows 378 := by rfl
private theorem sameRow364 : sourceRow j0Physical.rows 364=
    sourceRow j0SingleMarked.rows 379 := by rfl
private theorem sameRow365 : sourceRow j0Physical.rows 365=
    sourceRow j0SingleMarked.rows 380 := by rfl
private theorem sameRow366 : sourceRow j0Physical.rows 366=
    sourceRow j0SingleMarked.rows 381 := by rfl
private theorem sameRow367 : sourceRow j0Physical.rows 367=
    sourceRow j0SingleMarked.rows 382 := by rfl
private theorem sameRow368 : sourceRow j0Physical.rows 368=
    sourceRow j0SingleMarked.rows 383 := by rfl
private theorem sameRow369 : sourceRow j0Physical.rows 369=
    sourceRow j0SingleMarked.rows 384 := by rfl
private theorem sameRow370 : sourceRow j0Physical.rows 370=
    sourceRow j0SingleMarked.rows 385 := by rfl
private theorem sameRow371 : sourceRow j0Physical.rows 371=
    sourceRow j0SingleMarked.rows 386 := by rfl
private theorem sameRow372 : sourceRow j0Physical.rows 372=
    sourceRow j0SingleMarked.rows 387 := by rfl
private theorem sameRow373 : sourceRow j0Physical.rows 373=
    sourceRow j0SingleMarked.rows 388 := by rfl
private theorem sameRow374 : sourceRow j0Physical.rows 374=
    sourceRow j0SingleMarked.rows 389 := by rfl
private theorem sameRow375 : sourceRow j0Physical.rows 375=
    sourceRow j0SingleMarked.rows 390 := by rfl
private theorem sameRow376 : sourceRow j0Physical.rows 376=
    sourceRow j0SingleMarked.rows 391 := by rfl
private theorem sameRow377 : sourceRow j0Physical.rows 377=
    sourceRow j0SingleMarked.rows 392 := by rfl
private theorem sameRow378 : sourceRow j0Physical.rows 378=
    sourceRow j0SingleMarked.rows 393 := by rfl
private theorem sameRow379 : sourceRow j0Physical.rows 379=
    sourceRow j0SingleMarked.rows 394 := by rfl
private theorem sameRow380 : sourceRow j0Physical.rows 380=
    sourceRow j0SingleMarked.rows 395 := by rfl
private theorem sameRow381 : sourceRow j0Physical.rows 381=
    sourceRow j0SingleMarked.rows 396 := by rfl
private theorem sameRow382 : sourceRow j0Physical.rows 382=
    sourceRow j0SingleMarked.rows 397 := by rfl
private theorem sameRow383 : sourceRow j0Physical.rows 383=
    sourceRow j0SingleMarked.rows 398 := by rfl
private theorem sameRow384 : sourceRow j0Physical.rows 384=
    sourceRow j0SingleMarked.rows 399 := by rfl
private theorem sameRow385 : sourceRow j0Physical.rows 385=
    sourceRow j0SingleMarked.rows 400 := by rfl
private theorem sameRow386 : sourceRow j0Physical.rows 386=
    sourceRow j0SingleMarked.rows 401 := by rfl
private theorem sameRow387 : sourceRow j0Physical.rows 387=
    sourceRow j0SingleMarked.rows 402 := by rfl
private theorem sameRow388 : sourceRow j0Physical.rows 388=
    sourceRow j0SingleMarked.rows 403 := by rfl
private theorem sameRow389 : sourceRow j0Physical.rows 389=
    sourceRow j0SingleMarked.rows 404 := by rfl
private theorem sameRow390 : sourceRow j0Physical.rows 390=
    sourceRow j0SingleMarked.rows 405 := by rfl
private theorem sameRow391 : sourceRow j0Physical.rows 391=
    sourceRow j0SingleMarked.rows 406 := by rfl
private theorem sameRow392 : sourceRow j0Physical.rows 392=
    sourceRow j0SingleMarked.rows 407 := by rfl
private theorem sameRow393 : sourceRow j0Physical.rows 393=
    sourceRow j0SingleMarked.rows 408 := by rfl
private theorem sameRow394 : sourceRow j0Physical.rows 394=
    sourceRow j0SingleMarked.rows 409 := by rfl
private theorem sameRow395 : sourceRow j0Physical.rows 395=
    sourceRow j0SingleMarked.rows 410 := by rfl
theorem j0_row_block9 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 360 ≤ i) (hi : i < 400) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · change (sourceRow j0Physical.rows 360).Holds (B.assignment kd)
    rw [sameRow360]
    unfold J0Ledger.assignment
    exact nodeRow375 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 361).Holds (B.assignment kd)
    rw [sameRow361]
    unfold J0Ledger.assignment
    exact nodeRow376 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 362).Holds (B.assignment kd)
    rw [sameRow362]
    unfold J0Ledger.assignment
    exact nodeRow377 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 363).Holds (B.assignment kd)
    rw [sameRow363]
    unfold J0Ledger.assignment
    exact nodeRow378 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 364).Holds (B.assignment kd)
    rw [sameRow364]
    change (sourceRow j0SingleMarked.rows 379).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 379=sourceRow j0.rows 57 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 57 (Or.inr (Or.inl ⟨0,rfl⟩))
  · change (sourceRow j0Physical.rows 365).Holds (B.assignment kd)
    rw [sameRow365]
    change (sourceRow j0SingleMarked.rows 380).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 380=sourceRow j0.rows 415 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 415 (Or.inr (Or.inl ⟨1,rfl⟩))
  · change (sourceRow j0Physical.rows 366).Holds (B.assignment kd)
    rw [sameRow366]
    change (sourceRow j0SingleMarked.rows 381).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 381=sourceRow j0.rows 241 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 241 (Or.inr (Or.inl ⟨10,rfl⟩))
  · change (sourceRow j0Physical.rows 367).Holds (B.assignment kd)
    rw [sameRow367]
    change (sourceRow j0SingleMarked.rows 382).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 382=sourceRow j0.rows 316 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 316 (Or.inr (Or.inl ⟨11,rfl⟩))
  · change (sourceRow j0Physical.rows 368).Holds (B.assignment kd)
    rw [sameRow368]
    change (sourceRow j0SingleMarked.rows 383).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 383=sourceRow j0.rows 392 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 392 (Or.inr (Or.inl ⟨12,rfl⟩))
  · change (sourceRow j0Physical.rows 369).Holds (B.assignment kd)
    rw [sameRow369]
    change (sourceRow j0SingleMarked.rows 384).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 384=sourceRow j0.rows 183 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 183 (Or.inr (Or.inl ⟨13,rfl⟩))
  · change (sourceRow j0Physical.rows 370).Holds (B.assignment kd)
    rw [sameRow370]
    change (sourceRow j0SingleMarked.rows 385).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 385=sourceRow j0.rows 335 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 335 (Or.inr (Or.inl ⟨14,rfl⟩))
  · change (sourceRow j0Physical.rows 371).Holds (B.assignment kd)
    rw [sameRow371]
    change (sourceRow j0SingleMarked.rows 386).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 386=sourceRow j0.rows 195 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 195 (Or.inr (Or.inl ⟨15,rfl⟩))
  · change (sourceRow j0Physical.rows 372).Holds (B.assignment kd)
    rw [sameRow372]
    change (sourceRow j0SingleMarked.rows 387).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 387=sourceRow j0.rows 323 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 323 (Or.inr (Or.inl ⟨16,rfl⟩))
  · change (sourceRow j0Physical.rows 373).Holds (B.assignment kd)
    rw [sameRow373]
    change (sourceRow j0SingleMarked.rows 388).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 388=sourceRow j0.rows 99 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 99 (Or.inr (Or.inl ⟨17,rfl⟩))
  · change (sourceRow j0Physical.rows 374).Holds (B.assignment kd)
    rw [sameRow374]
    change (sourceRow j0SingleMarked.rows 389).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 389=sourceRow j0.rows 333 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 333 (Or.inr (Or.inl ⟨18,rfl⟩))
  · change (sourceRow j0Physical.rows 375).Holds (B.assignment kd)
    rw [sameRow375]
    change (sourceRow j0SingleMarked.rows 390).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 390=sourceRow j0.rows 216 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 216 (Or.inr (Or.inl ⟨19,rfl⟩))
  · change (sourceRow j0Physical.rows 376).Holds (B.assignment kd)
    rw [sameRow376]
    change (sourceRow j0SingleMarked.rows 391).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 391=sourceRow j0.rows 205 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 205 (Or.inr (Or.inl ⟨2,rfl⟩))
  · change (sourceRow j0Physical.rows 377).Holds (B.assignment kd)
    rw [sameRow377]
    change (sourceRow j0SingleMarked.rows 392).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 392=sourceRow j0.rows 102 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 102 (Or.inr (Or.inl ⟨20,rfl⟩))
  · change (sourceRow j0Physical.rows 378).Holds (B.assignment kd)
    rw [sameRow378]
    change (sourceRow j0SingleMarked.rows 393).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 393=sourceRow j0.rows 375 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 375 (Or.inr (Or.inl ⟨21,rfl⟩))
  · change (sourceRow j0Physical.rows 379).Holds (B.assignment kd)
    rw [sameRow379]
    change (sourceRow j0SingleMarked.rows 394).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 394=sourceRow j0.rows 76 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 76 (Or.inr (Or.inl ⟨22,rfl⟩))
  · change (sourceRow j0Physical.rows 380).Holds (B.assignment kd)
    rw [sameRow380]
    change (sourceRow j0SingleMarked.rows 395).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 395=sourceRow j0.rows 199 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 199 (Or.inr (Or.inl ⟨23,rfl⟩))
  · change (sourceRow j0Physical.rows 381).Holds (B.assignment kd)
    rw [sameRow381]
    change (sourceRow j0SingleMarked.rows 396).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 396=sourceRow j0.rows 274 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 274 (Or.inr (Or.inl ⟨24,rfl⟩))
  · change (sourceRow j0Physical.rows 382).Holds (B.assignment kd)
    rw [sameRow382]
    change (sourceRow j0SingleMarked.rows 397).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 397=sourceRow j0.rows 143 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 143 (Or.inr (Or.inl ⟨25,rfl⟩))
  · change (sourceRow j0Physical.rows 383).Holds (B.assignment kd)
    rw [sameRow383]
    change (sourceRow j0SingleMarked.rows 398).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 398=sourceRow j0.rows 271 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 271 (Or.inr (Or.inl ⟨26,rfl⟩))
  · change (sourceRow j0Physical.rows 384).Holds (B.assignment kd)
    rw [sameRow384]
    change (sourceRow j0SingleMarked.rows 399).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 399=sourceRow j0.rows 83 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 83 (Or.inr (Or.inl ⟨27,rfl⟩))
  · change (sourceRow j0Physical.rows 385).Holds (B.assignment kd)
    rw [sameRow385]
    change (sourceRow j0SingleMarked.rows 400).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 400=sourceRow j0.rows 330 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 330 (Or.inr (Or.inl ⟨28,rfl⟩))
  · change (sourceRow j0Physical.rows 386).Holds (B.assignment kd)
    rw [sameRow386]
    change (sourceRow j0SingleMarked.rows 401).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 401=sourceRow j0.rows 90 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 90 (Or.inr (Or.inl ⟨29,rfl⟩))
  · change (sourceRow j0Physical.rows 387).Holds (B.assignment kd)
    rw [sameRow387]
    change (sourceRow j0SingleMarked.rows 402).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 402=sourceRow j0.rows 252 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 252 (Or.inr (Or.inl ⟨3,rfl⟩))
  · change (sourceRow j0Physical.rows 388).Holds (B.assignment kd)
    rw [sameRow388]
    change (sourceRow j0SingleMarked.rows 403).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 403=sourceRow j0.rows 201 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 201 (Or.inr (Or.inl ⟨30,rfl⟩))
  · change (sourceRow j0Physical.rows 389).Holds (B.assignment kd)
    rw [sameRow389]
    change (sourceRow j0SingleMarked.rows 404).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 404=sourceRow j0.rows 213 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 213 (Or.inr (Or.inl ⟨31,rfl⟩))
  · change (sourceRow j0Physical.rows 390).Holds (B.assignment kd)
    rw [sameRow390]
    change (sourceRow j0SingleMarked.rows 405).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 405=sourceRow j0.rows 413 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 413 (Or.inr (Or.inl ⟨4,rfl⟩))
  · change (sourceRow j0Physical.rows 391).Holds (B.assignment kd)
    rw [sameRow391]
    change (sourceRow j0SingleMarked.rows 406).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 406=sourceRow j0.rows 49 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 49 (Or.inr (Or.inl ⟨5,rfl⟩))
  · change (sourceRow j0Physical.rows 392).Holds (B.assignment kd)
    rw [sameRow392]
    change (sourceRow j0SingleMarked.rows 407).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 407=sourceRow j0.rows 373 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 373 (Or.inr (Or.inl ⟨6,rfl⟩))
  · change (sourceRow j0Physical.rows 393).Holds (B.assignment kd)
    rw [sameRow393]
    change (sourceRow j0SingleMarked.rows 408).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 408=sourceRow j0.rows 94 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 94 (Or.inr (Or.inl ⟨7,rfl⟩))
  · change (sourceRow j0Physical.rows 394).Holds (B.assignment kd)
    rw [sameRow394]
    change (sourceRow j0SingleMarked.rows 409).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 409=sourceRow j0.rows 356 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 356 (Or.inr (Or.inl ⟨8,rfl⟩))
  · change (sourceRow j0Physical.rows 395).Holds (B.assignment kd)
    rw [sameRow395]
    change (sourceRow j0SingleMarked.rows 410).Holds (B.assignment kd)
    rw [show sourceRow j0SingleMarked.rows 410=sourceRow j0.rows 477 from rfl]
    unfold J0Ledger.assignment
    exact j0_batch_row kd B.exterior B.exteriorSmall B.nodeSmall (nativeWindow low)
      (installNodeRoots B.node B.scalarCoordinates) 477 (Or.inr (Or.inl ⟨9,rfl⟩))
  · exact actualGlobalRow396 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow397 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow398 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow399 d low geom deriv B p0 m21 diff tangent alphabet unpaid
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock9

-- merged module BetaKernelJ0RowBlock10
section Merged_BetaKernelJ0RowBlock10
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

private theorem sameRow401 : sourceRow j0Physical.rows 401=
    sourceRow j0SingleMarked.rows 417 := by rfl
private theorem sameRow402 : sourceRow j0Physical.rows 402=
    sourceRow j0SingleMarked.rows 418 := by rfl
private theorem sameRow403 : sourceRow j0Physical.rows 403=
    sourceRow j0SingleMarked.rows 419 := by rfl
private theorem sameRow404 : sourceRow j0Physical.rows 404=
    sourceRow j0SingleMarked.rows 420 := by rfl
private theorem sameRow405 : sourceRow j0Physical.rows 405=
    sourceRow j0SingleMarked.rows 421 := by rfl
private theorem sameRow406 : sourceRow j0Physical.rows 406=
    sourceRow j0SingleMarked.rows 422 := by rfl
private theorem sameRow407 : sourceRow j0Physical.rows 407=
    sourceRow j0SingleMarked.rows 423 := by rfl
private theorem sameRow408 : sourceRow j0Physical.rows 408=
    sourceRow j0SingleMarked.rows 424 := by rfl
private theorem sameRow409 : sourceRow j0Physical.rows 409=
    sourceRow j0SingleMarked.rows 425 := by rfl
private theorem sameRow410 : sourceRow j0Physical.rows 410=
    sourceRow j0SingleMarked.rows 426 := by rfl
private theorem sameRow411 : sourceRow j0Physical.rows 411=
    sourceRow j0SingleMarked.rows 427 := by rfl
private theorem sameRow412 : sourceRow j0Physical.rows 412=
    sourceRow j0SingleMarked.rows 428 := by rfl
private theorem sameRow413 : sourceRow j0Physical.rows 413=
    sourceRow j0SingleMarked.rows 429 := by rfl
private theorem sameRow414 : sourceRow j0Physical.rows 414=
    sourceRow j0SingleMarked.rows 430 := by rfl
private theorem sameRow415 : sourceRow j0Physical.rows 415=
    sourceRow j0SingleMarked.rows 431 := by rfl
private theorem sameRow416 : sourceRow j0Physical.rows 416=
    sourceRow j0SingleMarked.rows 432 := by rfl
private theorem sameRow417 : sourceRow j0Physical.rows 417=
    sourceRow j0SingleMarked.rows 433 := by rfl
private theorem sameRow418 : sourceRow j0Physical.rows 418=
    sourceRow j0SingleMarked.rows 434 := by rfl
private theorem sameRow419 : sourceRow j0Physical.rows 419=
    sourceRow j0SingleMarked.rows 435 := by rfl
private theorem sameRow420 : sourceRow j0Physical.rows 420=
    sourceRow j0SingleMarked.rows 436 := by rfl
private theorem sameRow421 : sourceRow j0Physical.rows 421=
    sourceRow j0SingleMarked.rows 437 := by rfl
private theorem sameRow422 : sourceRow j0Physical.rows 422=
    sourceRow j0SingleMarked.rows 438 := by rfl
private theorem sameRow423 : sourceRow j0Physical.rows 423=
    sourceRow j0SingleMarked.rows 439 := by rfl
private theorem sameRow424 : sourceRow j0Physical.rows 424=
    sourceRow j0SingleMarked.rows 440 := by rfl
private theorem sameRow425 : sourceRow j0Physical.rows 425=
    sourceRow j0SingleMarked.rows 441 := by rfl
private theorem sameRow426 : sourceRow j0Physical.rows 426=
    sourceRow j0SingleMarked.rows 442 := by rfl
private theorem sameRow427 : sourceRow j0Physical.rows 427=
    sourceRow j0SingleMarked.rows 443 := by rfl
private theorem sameRow428 : sourceRow j0Physical.rows 428=
    sourceRow j0SingleMarked.rows 444 := by rfl
private theorem sameRow429 : sourceRow j0Physical.rows 429=
    sourceRow j0SingleMarked.rows 445 := by rfl
private theorem sameRow430 : sourceRow j0Physical.rows 430=
    sourceRow j0SingleMarked.rows 446 := by rfl
theorem j0_row_block10 {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) (i : ℕ) (lo : 400 ≤ i) (hi : i < 436) :
    j0Physical.Holds (B.assignment (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  interval_cases i
  · exact actualGlobalRow400 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · change (sourceRow j0Physical.rows 401).Holds (B.assignment kd)
    rw [sameRow401]
    unfold J0Ledger.assignment
    exact nodeRow417 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 402).Holds (B.assignment kd)
    rw [sameRow402]
    unfold J0Ledger.assignment
    exact nodeRow418 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 403).Holds (B.assignment kd)
    rw [sameRow403]
    unfold J0Ledger.assignment
    exact nodeRow419 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 404).Holds (B.assignment kd)
    rw [sameRow404]
    unfold J0Ledger.assignment
    exact nodeRow420 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 405).Holds (B.assignment kd)
    rw [sameRow405]
    unfold J0Ledger.assignment
    exact nodeRow421 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 406).Holds (B.assignment kd)
    rw [sameRow406]
    unfold J0Ledger.assignment
    exact nodeRow422 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 407).Holds (B.assignment kd)
    rw [sameRow407]
    unfold J0Ledger.assignment
    exact nodeRow423 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 408).Holds (B.assignment kd)
    rw [sameRow408]
    unfold J0Ledger.assignment
    exact nodeRow424 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 409).Holds (B.assignment kd)
    rw [sameRow409]
    unfold J0Ledger.assignment
    exact nodeRow425 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 410).Holds (B.assignment kd)
    rw [sameRow410]
    unfold J0Ledger.assignment
    exact nodeRow426 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 411).Holds (B.assignment kd)
    rw [sameRow411]
    unfold J0Ledger.assignment
    exact nodeRow427 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 412).Holds (B.assignment kd)
    rw [sameRow412]
    unfold J0Ledger.assignment
    exact nodeRow428 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 413).Holds (B.assignment kd)
    rw [sameRow413]
    unfold J0Ledger.assignment
    exact nodeRow429 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 414).Holds (B.assignment kd)
    rw [sameRow414]
    unfold J0Ledger.assignment
    exact nodeRow430 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 415).Holds (B.assignment kd)
    rw [sameRow415]
    unfold J0Ledger.assignment
    exact nodeRow431 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 416).Holds (B.assignment kd)
    rw [sameRow416]
    unfold J0Ledger.assignment
    exact nodeRow432 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 417).Holds (B.assignment kd)
    rw [sameRow417]
    unfold J0Ledger.assignment
    exact nodeRow433 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 418).Holds (B.assignment kd)
    rw [sameRow418]
    unfold J0Ledger.assignment
    exact nodeRow434 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 419).Holds (B.assignment kd)
    rw [sameRow419]
    unfold J0Ledger.assignment
    exact nodeRow435 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 420).Holds (B.assignment kd)
    rw [sameRow420]
    unfold J0Ledger.assignment
    exact nodeRow436 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 421).Holds (B.assignment kd)
    rw [sameRow421]
    unfold J0Ledger.assignment
    exact nodeRow437 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 422).Holds (B.assignment kd)
    rw [sameRow422]
    unfold J0Ledger.assignment
    exact nodeRow438 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 423).Holds (B.assignment kd)
    rw [sameRow423]
    unfold J0Ledger.assignment
    exact nodeRow439 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 424).Holds (B.assignment kd)
    rw [sameRow424]
    unfold J0Ledger.assignment
    exact nodeRow440 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 425).Holds (B.assignment kd)
    rw [sameRow425]
    unfold J0Ledger.assignment
    exact nodeRow441 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 426).Holds (B.assignment kd)
    rw [sameRow426]
    unfold J0Ledger.assignment
    exact nodeRow442 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 427).Holds (B.assignment kd)
    rw [sameRow427]
    unfold J0Ledger.assignment
    exact nodeRow443 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 428).Holds (B.assignment kd)
    rw [sameRow428]
    unfold J0Ledger.assignment
    exact nodeRow444 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 429).Holds (B.assignment kd)
    rw [sameRow429]
    unfold J0Ledger.assignment
    exact nodeRow445 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · change (sourceRow j0Physical.rows 430).Holds (B.assignment kd)
    rw [sameRow430]
    unfold J0Ledger.assignment
    exact nodeRow446 kd B.exterior B.exteriorSmall B.nodeSmall B.node B.scalarCoordinates
  · exact actualGlobalRow431 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow432 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow433 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow434 d low geom deriv B p0 m21 diff tangent alphabet unpaid
  · exact actualGlobalRow435 d low geom deriv B p0 m21 diff tangent alphabet unpaid
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0RowBlock10

-- merged module BetaKernelJ0Connected
section Merged_BetaKernelJ0Connected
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

theorem native_j0_exclude {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (B : J0Ledger data) (p0 : S.P0=0) (m21 : S.M21≠0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) : False := by
  let kd := mkKerD45KData S p0 m21
  apply j0Physical.physical_infeasible (B.assignment kd) (B.assignment_constant kd)
  intro i hi
  have h : i < 436 := by simpa [j0Physical.active,j0Physical.activeall] using hi
  by_cases hi0 : i < 40
  · exact j0_row_block0 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi0
  by_cases hi1 : i < 80
  · exact j0_row_block1 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi1
  by_cases hi2 : i < 120
  · exact j0_row_block2 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi2
  by_cases hi3 : i < 160
  · exact j0_row_block3 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi3
  by_cases hi4 : i < 200
  · exact j0_row_block4 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi4
  by_cases hi5 : i < 240
  · exact j0_row_block5 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi5
  by_cases hi6 : i < 280
  · exact j0_row_block6 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi6
  by_cases hi7 : i < 320
  · exact j0_row_block7 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi7
  by_cases hi8 : i < 360
  · exact j0_row_block8 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi8
  by_cases hi9 : i < 400
  · exact j0_row_block9 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) hi9
  exact j0_row_block10 d low geom deriv B p0 m21 diff tangent alphabet unpaid i (by omega) h
theorem native_level_zero_impossible {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (G : PlaceInputs d.D p q r) (p0 : S.P0=0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*(d.D.n0:ℤ)+3*((d.D.n1:ℤ)-J0Ledger.finiteOneCount d.D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount d.D:ℤ)+2*J0Ledger.exceptionalCount d.D+6*d.D.n3≤65399)
    (unpaid : ¬AffinePassFor f (J0Ledger.taxDegree d.D)) : False := by
  have g := (native_representative_beta_gates d low geom).2
  have m21 := native_M21_nonzero_of_middle S G.middle g
  let B := J0Ledger.native data G (fun i => (low.orderCap i).trans (by decide))
  exact native_j0_exclude d low geom deriv B p0 m21 diff tangent alphabet unpaid
theorem native_level_zero_scored {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    {S : KerD45Syzygy d.D} {p q r : Fld[X]} {data : NativeFlatBetaData S p q r}
    (G : PlaceInputs d.D p q r) (p0 : S.P0=0)
    (diff : (data.d*data.e).derivative≠0)
    (tangent : 6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤23699)
    (alphabet : (nativeFiniteOneSites d.D).card+2*B6407H16Total.nativeExceptional d.D+6*d.D.n3≤65399)
    (denDegree : ℕ) (stable : J0Ledger.taxDegree d.D=denDegree) (unpaid : ¬AffinePassFor f denDegree) : False := by
  have sub : (nativeFiniteOneSites d.D).card≤d.D.n1 := by
    unfold nativeFiniteOneSites KerD45Data.n1
    exact Finset.card_le_card (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩)
  have ta := Int.ofNat_le.mpr tangent
  push_cast [Nat.cast_sub sub] at ta
  have al := Int.ofNat_le.mpr alphabet
  push_cast at al
  exact native_level_zero_impossible d low geom deriv G p0 diff ta al (stable ▸ unpaid)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0Connected
