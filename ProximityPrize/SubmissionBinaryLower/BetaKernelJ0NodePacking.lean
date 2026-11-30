import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0NodeTotals
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0CombinedBatches
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common B6407Table4K BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option maxRecDepth 7000
set_option maxHeartbeats 3100000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

def NodeRootTotals.coordinate (t : NodeRootTotals) : ℕ → ℤ
  | 0 => t.count
  | 1 => t.tau
  | 2 => t.leading
  | 3 => t.middle
  | 4 => t.planePole
  | _ => t.ROrder

def nodeRootStart (k : Fin 3) : ℕ :=
  match k.val with
  | 0 => 67
  | 1 => 207
  | _ => 349

noncomputable def nodeRootGroupValue {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs : Finset I} (A : NodeRootAssignment data rs)
    (k : Fin 3) (i : ℕ) : ℚ :=
  let c := (i-nodeRootStart k) / 6
  let j := (i-nodeRootStart k) % 6
  if c=0 then ((A.totals k 0).coordinate j:ℚ)
  else if (c-1)%3 = 0 then
    ((A.totals k ⟨((c-1)/3+1)%7,Nat.mod_lt _ (by decide)⟩).coordinate j:ℚ)
  else 0

noncomputable def installNodeRoots {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs : Finset I} (A : NodeRootAssignment data rs)
    (other : ℕ → ℚ) (i : ℕ) : ℚ :=
  if 67 ≤ i ∧ i < 181 then nodeRootGroupValue A 0 i
  else if 207 ≤ i ∧ i < 321 then nodeRootGroupValue A 1 i
  else if 349 ≤ i ∧ i < 463 then nodeRootGroupValue A 2 i
  else other i

theorem j0Coordinates_other {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (other : ℕ → ℚ) (i : ℕ) (nz : i ≠ 0) (nr : ¬(13 ≤ i ∧ i < 31))
    (np : ∀ j, poleSlot j≠i) (nt : ∀ j, Table.j0.tableSlot j≠i) :
    j0Coordinates kd roots exterior nodes other i=other i := by
  have ep : ¬ ∃ v, poleSlot v=i := fun ⟨v,h⟩ => np v h
  have et : ¬ ∃ v, Table.j0.tableSlot v=i := fun ⟨v,h⟩ => nt v h
  simp only [j0Coordinates,withSmallBatches,exteriorRootCoordinates,dite_eq_right nr,
    Table.j0.withTableB,overlay,ite_eq_right nz,dite_eq_right ep,dite_eq_right et]

theorem j0Coordinates_nodeRoot {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    {as : Finset I} (A : NodeRootAssignment data as) (other : ℕ → ℚ)
    (i : ℕ) (inRange : (67 ≤ i ∧ i < 181) ∨ (207 ≤ i ∧ i < 321) ∨ (349 ≤ i ∧ i < 463)) :
    j0Coordinates kd roots exterior nodes (installNodeRoots A other) i=installNodeRoots A other i := by
  apply j0Coordinates_other
  · omega
  · omega
  · intro j
    have h := j.isLt
    unfold poleSlot
    split_ifs <;> omega
  · intro j
    have h := j.isLt
    unfold Table.j0.tableSlot
    omega


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
