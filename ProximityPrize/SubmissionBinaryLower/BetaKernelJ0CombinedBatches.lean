import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PoleAttach
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableBindB_j0
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativePlace B6407Table4Common B6407Table4K BetaKernel.Table

set_option maxHeartbeats 4800000
set_option maxRecDepth 9000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

private theorem overlay_commute {n k : ℕ} (left : Fin n → ℕ) (right : Fin k → ℕ)
    (disjoint : ∀ l r, left l ≠ right r)
    (l : Fin n → ℚ) (r : Fin k → ℚ) (x : ℕ → ℚ) :
    overlay left l (overlay right r x)=overlay right r (overlay left l x) := by
  funext i
  by_cases i0 : i=0
  · simp [overlay,i0]
  by_cases ha : ∃ j, left j=i
  · have nb : ¬ ∃ j, right j=i := by
      obtain ⟨j,hj⟩ := ha
      rintro ⟨j',hj'⟩
      exact disjoint j j' (hj.trans hj'.symm)
    simp [overlay,i0,ha,nb]
  · by_cases hb : ∃ j, right j=i
    · simp [overlay,i0,ha,hb]
    · simp [overlay,i0,ha,hb]

private theorem exterior_commute {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L}
    (roots : ExteriorRootAssignment data sites) (y : Fin 49 → ℚ) (x : ℕ → ℚ) :
    exteriorRootCoordinates roots (overlay Table.j0.tableSlot y x)=
      overlay Table.j0.tableSlot y (exteriorRootCoordinates roots x) := by
  funext i
  by_cases ix : (13 ≤ i ∧ i < 31)
  · have z : i≠0 := by omega
    have absent : ¬ ∃ j, Table.j0.tableSlot j=i := by
      rintro ⟨j,e⟩
      unfold Table.j0.tableSlot at e
      omega
    simp [exteriorRootCoordinates,overlay,ix,z,absent]
  · simp [exteriorRootCoordinates,overlay,ix]

private theorem small_commute {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (roots : ExteriorRootAssignment data rs) (exterior : ExteriorAssignment data es)
    (nodes : NodeAssignment data ns) (y : Fin 49 → ℚ) (x : ℕ → ℚ) :
    withSmallBatches roots exterior nodes (overlay Table.j0.tableSlot y x)=
      overlay Table.j0.tableSlot y (withSmallBatches roots exterior nodes x) := by
  unfold withSmallBatches
  rw [overlay_commute poleSlot Table.j0.tableSlot]
  · exact exterior_commute roots y _
  · intro i j
    unfold poleSlot Table.j0.tableSlot
    have hi := i.isLt
    split_ifs <;> omega

/-- The actual native Table 4B witness and the three finite beta batches
write disjoint coordinates of the corrected j0 model. -/
noncomputable def j0Coordinates {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs) (exterior : ExteriorAssignment data es)
    (nodes : NodeAssignment data ns) (other : ℕ → ℚ) : ℕ → ℚ :=
  withSmallBatches roots exterior nodes (Table.j0.withTableB S kd other)

theorem j0Coordinates_zero {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs) (exterior : ExteriorAssignment data es)
    (nodes : NodeAssignment data ns) (other : ℕ → ℚ) :
    j0Coordinates kd roots exterior nodes other 0=1 := by
  change (withSmallBatches roots exterior nodes (overlay Table.j0.tableSlot (pointB S kd) other)) 0=1
  rw [small_commute]
  exact overlay_zero _ _ _

theorem j0_batch_row {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs) (exterior : ExteriorAssignment data es)
    (nodes : NodeAssignment data ns) (window : Window D) (other : ℕ → ℚ) (i : ℕ)
    (known : i∈Set.range Table.j0.realizedIndex ∨ i∈Set.range poleRowIndex ∨ i∈exteriorRootRows) :
    BetaKernel.j0.Holds (j0Coordinates kd roots exterior nodes other) i := by
  rcases known with table | pole | root
  · obtain ⟨j,rfl⟩ := table
    change BetaKernel.j0.Holds (withSmallBatches roots exterior nodes (overlay Table.j0.tableSlot (pointB S kd) other)) _
    rw [small_commute]
    have h := realizeB_at S kd window
    exact Table.j0.realizedB _ _ h.1 h.2 j
  · obtain ⟨j,rfl⟩ := pole
    exact poleRows_hold roots exterior nodes (Table.j0.withTableB S kd other) j
  · exact rootRows_of_batches roots exterior nodes (Table.j0.withTableB S kd other) i root



end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
