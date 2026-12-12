import ProximityPrize.SubmissionBinaryLower.BetaKernelSingleMarked_j0
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0NodePacking
set_option Elab.async false

-- merged module BetaKernelJ0ActualNodeRowsPart0
section Merged_BetaKernelJ0ActualNodeRowsPart0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open SingleMarkedRowTable BetaKernel.Table
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

theorem nodeRow0 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 0 := by
  change r0.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r0,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 391 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 396 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 393 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((-1 : ℤ) * ((A.totals 2 3).count)) ≤ (((A.totals 2 3).leading) + ((2 : ℤ) * ((A.totals 2 3).ROrder)))) := by
    rcases A.budgets 2 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 1 := by
  change r1.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r1,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 397 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 402 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 399 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow2 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 2 := by
  change r2.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r2,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 403 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 408 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 405 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow3 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 3 := by
  change r3.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r3,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 349 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 354 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 351 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((-1 : ℤ) * ((A.totals 2 0).count)) ≤ (((A.totals 2 0).leading) + ((2 : ℤ) * ((A.totals 2 0).ROrder)))) := by
    rcases A.budgets 2 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow9 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 9 := by
  change r9.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r9,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 359 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 360 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 356 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((2 : ℤ) * ((A.totals 2 1).tau)) ≤ (((A.totals 2 1).planePole) + ((A.totals 2 1).ROrder))) := by
    rcases A.budgets 2 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow10 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 10 := by
  change r10.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r10,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 365 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 366 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 362 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow11 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 11 := by
  change r11.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r11,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 371 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 372 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 368 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow12 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 12 := by
  change r12.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r12,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 377 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 378 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 374 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((2 : ℤ) * ((A.totals 2 2).tau)) ≤ (((A.totals 2 2).planePole) + ((A.totals 2 2).ROrder))) := by
    rcases A.budgets 2 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow13 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 13 := by
  change r13.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r13,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 383 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 384 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 380 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow14 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 14 := by
  change r14.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r14,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 389 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 390 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 386 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow15 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 15 := by
  change r15.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r15,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 77 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 78 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 74 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((2 : ℤ) * ((A.totals 0 1).tau)) ≤ (((A.totals 0 1).planePole) + ((A.totals 0 1).ROrder))) := by
    rcases A.budgets 0 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow16 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 16 := by
  change r16.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r16,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 83 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 84 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 80 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow17 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 17 := by
  change r17.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r17,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 89 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 90 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 86 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow18 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 18 := by
  change r18.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r18,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 95 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 96 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 92 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((2 : ℤ) * ((A.totals 0 2).tau)) ≤ (((A.totals 0 2).planePole) + ((A.totals 0 2).ROrder))) := by
    rcases A.budgets 0 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow19 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 19 := by
  change r19.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r19,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 101 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 102 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 98 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow20 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 20 := by
  change r20.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r20,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 107 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 108 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 104 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow21 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 21 := by
  change r21.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r21,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 217 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 218 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 214 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((2 : ℤ) * ((A.totals 1 1).tau)) ≤ (((A.totals 1 1).planePole) + ((A.totals 1 1).ROrder))) := by
    rcases A.budgets 1 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow22 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 22 := by
  change r22.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r22,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 223 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 224 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 220 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow23 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 23 := by
  change r23.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r23,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 229 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 230 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 226 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow24 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 24 := by
  change r24.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r24,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 235 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 236 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 232 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((2 : ℤ) * ((A.totals 1 2).tau)) ≤ (((A.totals 1 2).planePole) + ((A.totals 1 2).ROrder))) := by
    rcases A.budgets 1 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow25 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 25 := by
  change r25.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r25,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 241 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 242 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 238 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow26 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 26 := by
  change r26.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r26,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 247 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 248 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 244 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow32 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 32 := by
  change r32.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r32,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 76 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 77 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 73 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((3 : ℤ) * ((A.totals 0 1).count)) ≤ (((A.totals 0 1).count) + ((-2 : ℤ) * ((A.totals 0 1).planePole)) + ((A.totals 0 1).middle))) := by
    rcases A.budgets 0 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow33 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 33 := by
  change r33.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r33,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 82 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 83 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 79 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow34 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 34 := by
  change r34.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r34,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 88 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 89 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 85 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow35 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 35 := by
  change r35.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r35,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 67 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 72 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 69 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 68 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((3 : ℤ) * ((A.totals 0 0).count)) ≤ (((A.totals 0 0).leading) + ((4 : ℤ) * ((A.totals 0 0).count)) + ((4 : ℤ) * ((A.totals 0 0).ROrder)) + ((-8 : ℤ) * ((A.totals 0 0).tau)))) := by
    rcases A.budgets 0 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow36 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 36 := by
  change r36.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r36,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 109 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 114 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 111 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 110 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((3 : ℤ) * ((A.totals 0 3).count)) ≤ (((A.totals 0 3).leading) + ((4 : ℤ) * ((A.totals 0 3).count)) + ((4 : ℤ) * ((A.totals 0 3).ROrder)) + ((-8 : ℤ) * ((A.totals 0 3).tau)))) := by
    rcases A.budgets 0 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow37 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 37 := by
  change r37.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r37,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 115 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 120 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 117 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 116 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow38 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 38 := by
  change r38.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r38,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 121 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 126 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 123 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 122 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow39 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 39 := by
  change r39.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r39,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 148 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 149 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 145 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((3 : ℤ) * ((A.totals 0 5).count)) ≤ (((A.totals 0 5).count) + ((-2 : ℤ) * ((A.totals 0 5).planePole)) + ((A.totals 0 5).middle))) := by
    rcases A.budgets 0 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow40 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 40 := by
  change r40.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r40,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 145 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 150 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 147 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((3 : ℤ) * ((A.totals 0 5).count)) ≤ (((A.totals 0 5).leading) + ((4 : ℤ) * ((A.totals 0 5).ROrder)) + ((3 : ℤ) * ((A.totals 0 5).count)))) := by
    rcases A.budgets 0 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow41 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 41 := by
  change r41.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r41,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 154 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 155 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 151 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow42 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 42 := by
  change r42.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r42,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 151 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 156 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 153 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow43 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 43 := by
  change r43.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r43,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 160 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 161 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 157 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow44 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 44 := by
  change r44.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r44,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 157 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 162 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 159 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow45 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 45 := by
  change r45.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r45,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 359 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 357 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((4 : ℤ) * ((A.totals 2 1).planePole)) ≤ ((A.totals 2 1).leading)) := by
    rcases A.budgets 2 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualNodeRowsPart0

-- merged module BetaKernelJ0ActualNodeRowsPart1
section Merged_BetaKernelJ0ActualNodeRowsPart1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open SingleMarkedRowTable BetaKernel.Table
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

theorem nodeRow46 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 46 := by
  change r46.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r46,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 365 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 363 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow47 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 47 := by
  change r47.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r47,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 371 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 369 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow53 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 53 := by
  change r53.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r53,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 77 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 73 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 75 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((4 : ℤ) * ((A.totals 0 1).planePole)) + ((3 : ℤ) * ((A.totals 0 1).count))) ≤ ((A.totals 0 1).leading)) := by
    rcases A.budgets 0 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow54 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 54 := by
  change r54.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r54,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 83 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 79 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 81 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow55 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 55 := by
  change r55.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r55,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 89 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 85 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 87 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow56 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 56 := by
  change r56.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r56,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 217 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 213 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 215 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((4 : ℤ) * ((A.totals 1 1).planePole)) + ((A.totals 1 1).count)) ≤ ((A.totals 1 1).leading)) := by
    rcases A.budgets 1 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow57 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 57 := by
  change r57.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r57,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 223 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 219 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 221 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow58 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 58 := by
  change r58.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r58,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 229 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 225 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 227 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow59 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 59 := by
  change r59.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r59,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 376 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 377 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 373 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 375 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 374 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 2 2).planePole)) + ((2 : ℤ) * ((A.totals 2 2).count)) + ((-1 : ℤ) * ((A.totals 2 2).middle))) ≤ (((A.totals 2 2).leading) + ((8 : ℤ) * ((A.totals 2 2).tau)))) := by
    rcases A.budgets 2 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow60 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 60 := by
  change r60.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r60,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 382 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 383 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 379 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 381 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 380 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow61 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 61 := by
  change r61.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r61,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 388 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 389 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 385 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 387 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 386 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow62 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 62 := by
  change r62.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r62,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 412 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 413 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 409 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 411 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 410 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 2 4).planePole)) + ((2 : ℤ) * ((A.totals 2 4).count)) + ((-1 : ℤ) * ((A.totals 2 4).middle))) ≤ (((A.totals 2 4).leading) + ((8 : ℤ) * ((A.totals 2 4).tau)))) := by
    rcases A.budgets 2 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow63 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 63 := by
  change r63.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r63,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 418 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 419 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 415 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 417 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 416 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow64 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 64 := by
  change r64.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r64,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 424 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 425 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 421 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 423 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 422 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow65 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 65 := by
  change r65.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r65,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 448 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 449 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 445 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 447 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 446 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 2 6).planePole)) + ((2 : ℤ) * ((A.totals 2 6).count)) + ((-1 : ℤ) * ((A.totals 2 6).middle))) ≤ (((A.totals 2 6).leading) + ((8 : ℤ) * ((A.totals 2 6).tau)))) := by
    rcases A.budgets 2 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow66 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 66 := by
  change r66.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r66,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 454 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 455 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 451 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 453 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 452 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow67 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 67 := by
  change r67.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r67,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 460 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 461 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 457 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 459 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 458 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow68 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 68 := by
  change r68.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r68,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 94 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 95 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 91 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 93 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 92 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 0 2).planePole)) + ((6 : ℤ) * ((A.totals 0 2).count)) + ((-1 : ℤ) * ((A.totals 0 2).middle))) ≤ (((A.totals 0 2).leading) + ((8 : ℤ) * ((A.totals 0 2).tau)))) := by
    rcases A.budgets 0 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow69 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 69 := by
  change r69.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r69,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 100 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 101 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 97 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 99 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 98 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow70 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 70 := by
  change r70.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r70,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 106 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 107 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 103 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 105 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 104 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow71 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 71 := by
  change r71.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r71,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 130 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 131 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 127 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 129 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 128 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 0 4).planePole)) + ((6 : ℤ) * ((A.totals 0 4).count)) + ((-1 : ℤ) * ((A.totals 0 4).middle))) ≤ (((A.totals 0 4).leading) + ((8 : ℤ) * ((A.totals 0 4).tau)))) := by
    rcases A.budgets 0 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow72 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 72 := by
  change r72.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r72,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 136 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 137 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 133 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 135 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 134 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow73 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 73 := by
  change r73.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r73,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 142 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 143 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 139 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 141 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 140 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow74 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 74 := by
  change r74.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r74,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 166 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 167 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 163 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 165 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 164 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 0 6).planePole)) + ((6 : ℤ) * ((A.totals 0 6).count)) + ((-1 : ℤ) * ((A.totals 0 6).middle))) ≤ (((A.totals 0 6).leading) + ((8 : ℤ) * ((A.totals 0 6).tau)))) := by
    rcases A.budgets 0 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow75 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 75 := by
  change r75.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r75,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 172 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 173 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 169 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 171 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 170 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow76 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 76 := by
  change r76.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r76,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 178 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 179 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 175 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 177 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 176 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow77 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 77 := by
  change r77.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r77,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 234 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 235 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 231 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 233 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 232 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 1 2).planePole)) + ((3 : ℤ) * ((A.totals 1 2).count)) + ((-1 : ℤ) * ((A.totals 1 2).middle))) ≤ (((A.totals 1 2).leading) + ((8 : ℤ) * ((A.totals 1 2).tau)))) := by
    rcases A.budgets 1 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow78 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 78 := by
  change r78.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r78,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 240 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 241 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 237 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 239 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 238 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow79 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 79 := by
  change r79.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r79,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 246 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 247 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 243 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 245 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 244 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow80 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 80 := by
  change r80.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r80,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 270 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 271 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 267 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 269 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 268 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 1 4).planePole)) + ((3 : ℤ) * ((A.totals 1 4).count)) + ((-1 : ℤ) * ((A.totals 1 4).middle))) ≤ (((A.totals 1 4).leading) + ((8 : ℤ) * ((A.totals 1 4).tau)))) := by
    rcases A.budgets 1 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow81 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 81 := by
  change r81.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r81,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 276 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 277 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 273 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 275 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 274 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow82 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 82 := by
  change r82.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r82,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 282 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 283 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 279 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 281 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 280 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow83 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 83 := by
  change r83.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r83,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 306 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 307 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 303 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 305 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 304 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((5 : ℤ) * ((A.totals 1 6).planePole)) + ((3 : ℤ) * ((A.totals 1 6).count)) + ((-1 : ℤ) * ((A.totals 1 6).middle))) ≤ (((A.totals 1 6).leading) + ((8 : ℤ) * ((A.totals 1 6).tau)))) := by
    rcases A.budgets 1 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow84 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 84 := by
  change r84.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r84,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 312 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 313 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 309 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 311 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 310 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow85 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 85 := by
  change r85.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r85,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 318 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 319 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 315 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 317 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 316 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow100 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 100 := by
  change r100.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r100,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 358 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 359 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((-2 : ℤ) * ((A.totals 2 1).planePole)) + ((A.totals 2 1).middle))) := by
    rcases A.budgets 2 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualNodeRowsPart1

-- merged module BetaKernelJ0ActualNodeRowsPart2
section Merged_BetaKernelJ0ActualNodeRowsPart2
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open SingleMarkedRowTable BetaKernel.Table
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

theorem nodeRow101 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 101 := by
  change r101.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r101,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 364 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 365 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow102 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 102 := by
  change r102.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r102,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 370 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 371 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow103 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 103 := by
  change r103.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r103,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 430 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 431 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((-2 : ℤ) * ((A.totals 2 5).planePole)) + ((A.totals 2 5).middle))) := by
    rcases A.budgets 2 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow104 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 104 := by
  change r104.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r104,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 436 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 437 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow105 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 105 := by
  change r105.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r105,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 442 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 443 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow106 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 106 := by
  change r106.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r106,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 391 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 396 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 393 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 392 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 2 3).leading) + ((4 : ℤ) * ((A.totals 2 3).count)) + ((4 : ℤ) * ((A.totals 2 3).ROrder)) + ((-8 : ℤ) * ((A.totals 2 3).tau)))) := by
    rcases A.budgets 2 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow107 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 107 := by
  change r107.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r107,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 397 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 402 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 399 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 398 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow108 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 108 := by
  change r108.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r108,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 403 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 408 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 405 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 404 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow109 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 109 := by
  change r109.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r109,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 427 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 432 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 429 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 2 5).leading) + ((4 : ℤ) * ((A.totals 2 5).ROrder)) + ((3 : ℤ) * ((A.totals 2 5).count)))) := by
    rcases A.budgets 2 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow110 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 110 := by
  change r110.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r110,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 433 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 438 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 435 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow111 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 111 := by
  change r111.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r111,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 439 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 444 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 441 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow112 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 112 := by
  change r112.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r112,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 349 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 354 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 351 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 350 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 2 0).leading) + ((4 : ℤ) * ((A.totals 2 0).count)) + ((4 : ℤ) * ((A.totals 2 0).ROrder)) + ((-8 : ℤ) * ((A.totals 2 0).tau)))) := by
    rcases A.budgets 2 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow113 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 113 := by
  change r113.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r113,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 72 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 69 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 0 0).leading) + ((2 : ℤ) * ((A.totals 0 0).ROrder)))) := by
    rcases A.budgets 0 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow114 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 114 := by
  change r114.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r114,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 114 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 111 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 0 3).leading) + ((2 : ℤ) * ((A.totals 0 3).ROrder)))) := by
    rcases A.budgets 0 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow115 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 115 := by
  change r115.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r115,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 120 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 117 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow116 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 116 := by
  change r116.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r116,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 126 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 123 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow117 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 117 := by
  change r117.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r117,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 212 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 209 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 1 0).leading) + ((2 : ℤ) * ((A.totals 1 0).ROrder)))) := by
    rcases A.budgets 1 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow118 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 118 := by
  change r118.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r118,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 254 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 251 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 1 3).leading) + ((2 : ℤ) * ((A.totals 1 3).ROrder)))) := by
    rcases A.budgets 1 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow119 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 119 := by
  change r119.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r119,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 260 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 257 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow120 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 120 := by
  change r120.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r120,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 266 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 263 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow121 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 121 := by
  change r121.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r121,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 290 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 287 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((0 : ℤ) ≤ (((A.totals 1 5).leading) + ((2 : ℤ) * ((A.totals 1 5).ROrder)))) := by
    rcases A.budgets 1 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow122 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 122 := by
  change r122.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r122,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 296 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 293 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow123 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 123 := by
  change r123.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r123,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 302 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 299 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow126 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 126 := by
  change r126.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r126,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 359 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 355 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 360 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 357 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 1).planePole) ≤ (((2 : ℤ) * ((A.totals 2 1).leading)) + ((4 : ℤ) * ((A.totals 2 1).ROrder)) + ((2 : ℤ) * ((A.totals 2 1).count)))) := by
    rcases A.budgets 2 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow127 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 127 := by
  change r127.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r127,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 365 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 361 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 366 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 363 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow128 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 128 := by
  change r128.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r128,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 371 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 367 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 372 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 369 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow129 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 129 := by
  change r129.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r129,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 377 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 373 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 378 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 375 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 2).planePole) ≤ (((2 : ℤ) * ((A.totals 2 2).leading)) + ((4 : ℤ) * ((A.totals 2 2).ROrder)) + ((2 : ℤ) * ((A.totals 2 2).count)))) := by
    rcases A.budgets 2 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow130 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 130 := by
  change r130.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r130,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 383 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 379 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 384 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 381 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow131 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 131 := by
  change r131.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r131,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 389 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 385 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 390 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 387 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow132 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 132 := by
  change r132.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r132,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 413 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 409 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 414 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 411 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 4).planePole) ≤ (((2 : ℤ) * ((A.totals 2 4).leading)) + ((4 : ℤ) * ((A.totals 2 4).ROrder)) + ((2 : ℤ) * ((A.totals 2 4).count)))) := by
    rcases A.budgets 2 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow133 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 133 := by
  change r133.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r133,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 419 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 415 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 420 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 417 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow134 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 134 := by
  change r134.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r134,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 425 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 421 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 426 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 423 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow135 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 135 := by
  change r135.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r135,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 431 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 427 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 432 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 429 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 5).planePole) ≤ (((2 : ℤ) * ((A.totals 2 5).leading)) + ((4 : ℤ) * ((A.totals 2 5).ROrder)) + ((2 : ℤ) * ((A.totals 2 5).count)))) := by
    rcases A.budgets 2 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow136 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 136 := by
  change r136.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r136,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 437 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 433 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 438 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 435 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow137 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 137 := by
  change r137.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r137,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 443 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 439 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 444 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 441 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow138 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 138 := by
  change r138.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r138,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 449 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 445 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 450 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 447 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 6).planePole) ≤ (((2 : ℤ) * ((A.totals 2 6).leading)) + ((4 : ℤ) * ((A.totals 2 6).ROrder)) + ((2 : ℤ) * ((A.totals 2 6).count)))) := by
    rcases A.budgets 2 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualNodeRowsPart2

-- merged module BetaKernelJ0ActualNodeRowsPart3
section Merged_BetaKernelJ0ActualNodeRowsPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open SingleMarkedRowTable BetaKernel.Table
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

theorem nodeRow139 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 139 := by
  change r139.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r139,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 455 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 451 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 456 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 453 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow140 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 140 := by
  change r140.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r140,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 461 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 457 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 462 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 459 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow141 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 141 := by
  change r141.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r141,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 77 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 73 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 78 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 75 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 1).planePole) ≤ (((2 : ℤ) * ((A.totals 0 1).leading)) + ((4 : ℤ) * ((A.totals 0 1).ROrder)) + ((-1 : ℤ) * ((A.totals 0 1).count)))) := by
    rcases A.budgets 0 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow142 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 142 := by
  change r142.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r142,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 83 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 79 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 84 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 81 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow143 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 143 := by
  change r143.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r143,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 89 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 85 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 90 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 87 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow144 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 144 := by
  change r144.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r144,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 95 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 91 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 96 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 93 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 2).planePole) ≤ (((2 : ℤ) * ((A.totals 0 2).leading)) + ((4 : ℤ) * ((A.totals 0 2).ROrder)) + ((-1 : ℤ) * ((A.totals 0 2).count)))) := by
    rcases A.budgets 0 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow145 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 145 := by
  change r145.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r145,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 101 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 97 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 102 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 99 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow146 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 146 := by
  change r146.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r146,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 107 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 103 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 108 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 105 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow147 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 147 := by
  change r147.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r147,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 131 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 127 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 132 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 129 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 4).planePole) ≤ (((2 : ℤ) * ((A.totals 0 4).leading)) + ((4 : ℤ) * ((A.totals 0 4).ROrder)) + ((-1 : ℤ) * ((A.totals 0 4).count)))) := by
    rcases A.budgets 0 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow148 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 148 := by
  change r148.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r148,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 137 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 133 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 138 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 135 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow149 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 149 := by
  change r149.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r149,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 143 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 139 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 144 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 141 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow150 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 150 := by
  change r150.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r150,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 149 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 145 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 150 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 147 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 5).planePole) ≤ (((2 : ℤ) * ((A.totals 0 5).leading)) + ((4 : ℤ) * ((A.totals 0 5).ROrder)) + ((-1 : ℤ) * ((A.totals 0 5).count)))) := by
    rcases A.budgets 0 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow151 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 151 := by
  change r151.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r151,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 155 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 151 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 156 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 153 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow152 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 152 := by
  change r152.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r152,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 161 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 157 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 162 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 159 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow153 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 153 := by
  change r153.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r153,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 167 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 163 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 168 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 165 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 6).planePole) ≤ (((2 : ℤ) * ((A.totals 0 6).leading)) + ((4 : ℤ) * ((A.totals 0 6).ROrder)) + ((-1 : ℤ) * ((A.totals 0 6).count)))) := by
    rcases A.budgets 0 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow154 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 154 := by
  change r154.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r154,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 173 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 169 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 174 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 171 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow155 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 155 := by
  change r155.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r155,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 179 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 175 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 180 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 177 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow156 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 156 := by
  change r156.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r156,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 217 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 213 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 218 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 215 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 1).planePole) ≤ (((2 : ℤ) * ((A.totals 1 1).leading)) + ((4 : ℤ) * ((A.totals 1 1).ROrder)) + ((A.totals 1 1).count))) := by
    rcases A.budgets 1 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow157 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 157 := by
  change r157.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r157,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 223 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 219 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 224 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 221 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow158 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 158 := by
  change r158.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r158,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 229 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 225 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 230 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 227 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow159 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 159 := by
  change r159.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r159,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 235 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 231 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 236 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 233 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 2).planePole) ≤ (((2 : ℤ) * ((A.totals 1 2).leading)) + ((4 : ℤ) * ((A.totals 1 2).ROrder)) + ((A.totals 1 2).count))) := by
    rcases A.budgets 1 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow160 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 160 := by
  change r160.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r160,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 241 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 237 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 242 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 239 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow161 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 161 := by
  change r161.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r161,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 247 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 243 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 248 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 245 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow162 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 162 := by
  change r162.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r162,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 253 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 249 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 254 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 251 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 3).planePole) ≤ (((2 : ℤ) * ((A.totals 1 3).leading)) + ((4 : ℤ) * ((A.totals 1 3).ROrder)) + ((A.totals 1 3).count))) := by
    rcases A.budgets 1 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow163 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 163 := by
  change r163.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r163,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 259 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 255 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 260 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 257 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow164 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 164 := by
  change r164.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r164,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 265 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 261 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 266 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 263 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow165 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 165 := by
  change r165.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r165,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 271 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 267 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 272 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 269 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 4).planePole) ≤ (((2 : ℤ) * ((A.totals 1 4).leading)) + ((4 : ℤ) * ((A.totals 1 4).ROrder)) + ((A.totals 1 4).count))) := by
    rcases A.budgets 1 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow166 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 166 := by
  change r166.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r166,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 277 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 273 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 278 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 275 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow167 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 167 := by
  change r167.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r167,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 283 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 279 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 284 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 281 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow168 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 168 := by
  change r168.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r168,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 289 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 285 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 290 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 287 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 5).planePole) ≤ (((2 : ℤ) * ((A.totals 1 5).leading)) + ((4 : ℤ) * ((A.totals 1 5).ROrder)) + ((A.totals 1 5).count))) := by
    rcases A.budgets 1 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow169 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 169 := by
  change r169.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r169,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 295 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 291 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 296 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 293 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow170 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 170 := by
  change r170.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r170,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 301 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 297 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 302 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 299 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow171 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 171 := by
  change r171.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r171,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 307 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 303 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 308 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 305 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 6).planePole) ≤ (((2 : ℤ) * ((A.totals 1 6).leading)) + ((4 : ℤ) * ((A.totals 1 6).ROrder)) + ((A.totals 1 6).count))) := by
    rcases A.budgets 1 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow172 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 172 := by
  change r172.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r172,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 313 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 309 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 314 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 311 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow173 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 173 := by
  change r173.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r173,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 319 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 315 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 320 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 317 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow176 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 176 := by
  change r176.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r176,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 391 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 392 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 3).count) ≤ ((A.totals 2 3).tau)) := by
    rcases A.budgets 2 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualNodeRowsPart3

-- merged module BetaKernelJ0ActualNodeRowsPart4
section Merged_BetaKernelJ0ActualNodeRowsPart4
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open SingleMarkedRowTable BetaKernel.Table
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

theorem nodeRow177 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 177 := by
  change r177.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r177,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 397 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 398 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow178 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 178 := by
  change r178.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r178,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 403 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 404 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow179 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 179 := by
  change r179.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r179,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 409 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 410 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 4).count) ≤ ((A.totals 2 4).tau)) := by
    rcases A.budgets 2 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow180 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 180 := by
  change r180.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r180,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 415 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 416 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow181 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 181 := by
  change r181.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r181,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 421 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 422 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow182 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 182 := by
  change r182.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r182,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 427 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 428 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 5).count) ≤ ((A.totals 2 5).tau)) := by
    rcases A.budgets 2 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow183 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 183 := by
  change r183.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r183,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 433 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 434 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow184 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 184 := by
  change r184.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r184,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 439 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 440 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow185 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 185 := by
  change r185.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r185,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 349 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 350 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 0).count) ≤ ((A.totals 2 0).tau)) := by
    rcases A.budgets 2 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow186 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 186 := by
  change r186.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r186,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 67 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 68 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 0).count) ≤ ((A.totals 0 0).tau)) := by
    rcases A.budgets 0 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow187 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 187 := by
  change r187.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r187,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 109 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 110 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 3).count) ≤ ((A.totals 0 3).tau)) := by
    rcases A.budgets 0 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow188 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 188 := by
  change r188.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r188,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 115 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 116 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow189 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 189 := by
  change r189.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r189,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 121 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 122 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow190 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 190 := by
  change r190.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r190,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 127 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 128 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 4).count) ≤ ((A.totals 0 4).tau)) := by
    rcases A.budgets 0 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow191 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 191 := by
  change r191.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r191,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 133 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 134 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow192 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 192 := by
  change r192.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r192,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 139 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 140 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow193 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 193 := by
  change r193.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r193,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 216 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 217 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 213 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 1).count) ≤ (((-2 : ℤ) * ((A.totals 1 1).planePole)) + ((A.totals 1 1).middle))) := by
    rcases A.budgets 1 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow194 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 194 := by
  change r194.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r194,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 222 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 223 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 219 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow195 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 195 := by
  change r195.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r195,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 228 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 229 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 225 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow196 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 196 := by
  change r196.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r196,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 207 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 212 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 209 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 208 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 0).count) ≤ (((A.totals 1 0).leading) + ((4 : ℤ) * ((A.totals 1 0).count)) + ((4 : ℤ) * ((A.totals 1 0).ROrder)) + ((-8 : ℤ) * ((A.totals 1 0).tau)))) := by
    rcases A.budgets 1 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow197 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 197 := by
  change r197.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r197,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 249 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 254 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 251 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 250 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 3).count) ≤ (((A.totals 1 3).leading) + ((4 : ℤ) * ((A.totals 1 3).count)) + ((4 : ℤ) * ((A.totals 1 3).ROrder)) + ((-8 : ℤ) * ((A.totals 1 3).tau)))) := by
    rcases A.budgets 1 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow198 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 198 := by
  change r198.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r198,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 255 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 260 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 257 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 256 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow199 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 199 := by
  change r199.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r199,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 261 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 266 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 263 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 262 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow200 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 200 := by
  change r200.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r200,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 267 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 268 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 4).count) ≤ ((A.totals 1 4).tau)) := by
    rcases A.budgets 1 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow201 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 201 := by
  change r201.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r201,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 273 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 274 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow202 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 202 := by
  change r202.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r202,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 279 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 280 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow203 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 203 := by
  change r203.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r203,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 288 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 289 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 285 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 5).count) ≤ (((-2 : ℤ) * ((A.totals 1 5).planePole)) + ((A.totals 1 5).middle))) := by
    rcases A.budgets 1 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow204 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 204 := by
  change r204.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r204,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 285 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 290 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 287 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 5).count) ≤ (((A.totals 1 5).leading) + ((4 : ℤ) * ((A.totals 1 5).ROrder)) + ((3 : ℤ) * ((A.totals 1 5).count)))) := by
    rcases A.budgets 1 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow205 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 205 := by
  change r205.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r205,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 294 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 295 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 291 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow206 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 206 := by
  change r206.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r206,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 291 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 296 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 293 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow207 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 207 := by
  change r207.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r207,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 300 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 301 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 297 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow208 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 208 := by
  change r208.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r208,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 297 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 302 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 299 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow210 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 210 := by
  change r210.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r210,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 412 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 413 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 409 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 414 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 411 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 410 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((-2 : ℤ) * ((A.totals 2 4).planePole)) + ((A.totals 2 4).middle)) = (((A.totals 2 4).leading) + ((4 : ℤ) * ((A.totals 2 4).count)) + ((4 : ℤ) * ((A.totals 2 4).ROrder)) + ((-8 : ℤ) * ((A.totals 2 4).tau)))) := by
    rcases A.budgets 2 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow211 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 211 := by
  change r211.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r211,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 418 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 419 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 415 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 420 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 417 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 416 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow212 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 212 := by
  change r212.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r212,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 424 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 425 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 421 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 426 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 423 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 422 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow213 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 213 := by
  change r213.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r213,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 270 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 271 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 267 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 272 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 269 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 268 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((-2 : ℤ) * ((A.totals 1 4).planePole)) + ((A.totals 1 4).middle)) = (((A.totals 1 4).leading) + ((4 : ℤ) * ((A.totals 1 4).count)) + ((4 : ℤ) * ((A.totals 1 4).ROrder)) + ((-8 : ℤ) * ((A.totals 1 4).tau)))) := by
    rcases A.budgets 1 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualNodeRowsPart4

-- merged module BetaKernelJ0ActualNodeRowsPart5
section Merged_BetaKernelJ0ActualNodeRowsPart5
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open SingleMarkedRowTable BetaKernel.Table
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

theorem nodeRow214 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 214 := by
  change r214.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r214,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 276 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 277 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 273 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 278 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 275 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 274 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow215 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 215 := by
  change r215.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r215,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 282 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 283 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 279 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 284 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 281 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 280 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow219 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 219 := by
  change r219.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r219,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 431 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 427 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 432 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 428 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((A.totals 2 5).planePole) + ((A.totals 2 5).ROrder) + ((A.totals 2 5).count)) = ((2 : ℤ) * ((A.totals 2 5).tau))) := by
    rcases A.budgets 2 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow220 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 220 := by
  change r220.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r220,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 437 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 433 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 438 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 434 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow221 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 221 := by
  change r221.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r221,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 443 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 439 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 444 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 440 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow222 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 222 := by
  change r222.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r222,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 449 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 445 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 450 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 446 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((A.totals 2 6).planePole) + ((A.totals 2 6).ROrder) + ((A.totals 2 6).count)) = ((2 : ℤ) * ((A.totals 2 6).tau))) := by
    rcases A.budgets 2 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow223 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 223 := by
  change r223.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r223,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 455 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 451 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 456 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 452 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow224 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 224 := by
  change r224.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r224,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 461 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 457 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 462 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 458 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow225 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 225 := by
  change r225.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r225,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 149 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 145 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 150 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 146 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((A.totals 0 5).planePole) + ((A.totals 0 5).ROrder) + ((A.totals 0 5).count)) = ((2 : ℤ) * ((A.totals 0 5).tau))) := by
    rcases A.budgets 0 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow226 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 226 := by
  change r226.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r226,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 155 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 151 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 156 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 152 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow227 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 227 := by
  change r227.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r227,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 161 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 157 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 162 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 158 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow228 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 228 := by
  change r228.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r228,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 167 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 163 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 168 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 164 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((A.totals 0 6).planePole) + ((A.totals 0 6).ROrder) + ((A.totals 0 6).count)) = ((2 : ℤ) * ((A.totals 0 6).tau))) := by
    rcases A.budgets 0 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow229 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 229 := by
  change r229.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r229,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 173 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 169 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 174 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 170 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow230 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 230 := by
  change r230.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r230,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 179 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 175 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 180 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 176 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow231 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 231 := by
  change r231.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r231,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 289 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 285 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 290 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 286 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((A.totals 1 5).planePole) + ((A.totals 1 5).ROrder) + ((A.totals 1 5).count)) = ((2 : ℤ) * ((A.totals 1 5).tau))) := by
    rcases A.budgets 1 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow232 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 232 := by
  change r232.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r232,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 295 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 291 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 296 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 292 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow233 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 233 := by
  change r233.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r233,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 301 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 297 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 302 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 298 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow234 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 234 := by
  change r234.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r234,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 307 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 303 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 308 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 304 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((A.totals 1 6).planePole) + ((A.totals 1 6).ROrder) + ((A.totals 1 6).count)) = ((2 : ℤ) * ((A.totals 1 6).tau))) := by
    rcases A.budgets 1 6 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (6 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow235 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 235 := by
  change r235.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r235,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 313 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 309 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 314 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 310 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow236 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 236 := by
  change r236.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r236,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 319 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 315 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 320 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 316 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow237 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 237 := by
  change r237.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r237,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 130 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 131 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 127 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 132 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 129 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 128 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : ((((A.totals 0 4).count) + ((-2 : ℤ) * ((A.totals 0 4).planePole)) + ((A.totals 0 4).middle)) = (((A.totals 0 4).leading) + ((4 : ℤ) * ((A.totals 0 4).count)) + ((4 : ℤ) * ((A.totals 0 4).ROrder)) + ((-8 : ℤ) * ((A.totals 0 4).tau)))) := by
    rcases A.budgets 0 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := congrArg (fun v : ℤ => (v:ℚ)) hNat
  push_cast at hRat
  linarith only [hRat]

theorem nodeRow238 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 238 := by
  change r238.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r238,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 136 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 137 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 133 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 138 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 135 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 134 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow239 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 239 := by
  change r239.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r239,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 142 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 143 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 139 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 144 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 141 (by decide)]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 140 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow325 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 325 := by
  change r325.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r325,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 394 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 3).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow326 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 326 := by
  change r326.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r326,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 400 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow327 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 327 := by
  change r327.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r327,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 406 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow328 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 328 := by
  change r328.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r328,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 412 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 4).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow329 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 329 := by
  change r329.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r329,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 418 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow330 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 330 := by
  change r330.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r330,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 424 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow331 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 331 := by
  change r331.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r331,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 430 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 5).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow332 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 332 := by
  change r332.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r332,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 436 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow333 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 333 := by
  change r333.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r333,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 442 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow334 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 334 := by
  change r334.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r334,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 352 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 0).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow335 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 335 := by
  change r335.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r335,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 70 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 0).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow336 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 336 := by
  change r336.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r336,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 112 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 3).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow337 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 337 := by
  change r337.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r337,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 118 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow338 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 338 := by
  change r338.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r338,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 124 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow339 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 339 := by
  change r339.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r339,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 130 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 4).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow340 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 340 := by
  change r340.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r340,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 136 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow341 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 341 := by
  change r341.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r341,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 142 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow342 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 342 := by
  change r342.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r342,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 210 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 0).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow343 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 343 := by
  change r343.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r343,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 252 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 3).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow344 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 344 := by
  change r344.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r344,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 258 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow345 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 345 := by
  change r345.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r345,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 264 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow346 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 346 := by
  change r346.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r346,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 270 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 4).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow347 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 347 := by
  change r347.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r347,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 276 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow348 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 348 := by
  change r348.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r348,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 282 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow349 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 349 := by
  change r349.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r349,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 288 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 5).middle) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow350 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 350 := by
  change r350.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r350,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 294 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow351 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 351 := by
  change r351.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r351,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 300 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow354 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 354 := by
  change r354.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r354,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 149 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 5).planePole) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 5 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (5 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow355 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 355 := by
  change r355.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r355,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 155 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow356 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 356 := by
  change r356.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r356,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 161 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow357 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 357 := by
  change r357.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r357,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 253 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 3).planePole) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow358 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 358 := by
  change r358.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r358,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 259 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow359 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 359 := by
  change r359.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r359,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 265 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow360 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 360 := by
  change r360.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r360,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 355 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 1).count) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow361 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 361 := by
  change r361.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r361,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 361 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow362 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 362 := by
  change r362.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r362,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 367 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow363 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 363 := by
  change r363.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r363,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 373 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 2).count) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow364 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 364 := by
  change r364.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r364,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 379 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow365 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 365 := by
  change r365.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r365,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 385 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow366 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 366 := by
  change r366.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r366,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 73 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 1).count) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow367 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 367 := by
  change r367.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r367,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 79 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow368 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 368 := by
  change r368.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r368,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 85 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow369 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 369 := by
  change r369.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r369,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 91 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 2).count) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow370 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 370 := by
  change r370.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r370,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 97 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow371 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 371 := by
  change r371.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r371,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 103 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow372 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 372 := by
  change r372.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r372,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 213 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 1).count) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow373 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 373 := by
  change r373.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r373,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 219 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow374 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 374 := by
  change r374.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r374,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 225 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow375 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 375 := by
  change r375.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r375,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 231 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 2).count) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 2 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (2 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualNodeRowsPart5

-- merged module BetaKernelJ0ActualNodeRows
section Merged_BetaKernelJ0ActualNodeRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open SingleMarkedRowTable BetaKernel.Table
open Polynomial B6407NativePlace B6407Table4Common B6407Table4K
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500

theorem nodeRow376 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 376 := by
  change r376.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r376,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 237 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow377 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 377 := by
  change r377.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r377,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 243 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow378 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 378 := by
  change r378.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r378,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 207 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 0).count) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow417 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 417 := by
  change r417.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r417,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 356 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 1).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow418 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 418 := by
  change r418.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r418,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 362 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow419 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 419 := by
  change r419.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r419,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 368 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow420 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 420 := by
  change r420.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r420,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 392 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 3).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow421 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 421 := by
  change r421.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r421,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 398 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow422 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 422 := by
  change r422.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r422,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 404 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow423 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 423 := by
  change r423.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r423,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 410 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 4).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow424 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 424 := by
  change r424.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r424,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 416 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow425 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 425 := by
  change r425.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r425,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 422 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow426 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 426 := by
  change r426.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r426,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 350 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 2 0).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 2 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow427 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 427 := by
  change r427.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r427,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 74 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 1).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow428 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 428 := by
  change r428.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r428,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 80 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow429 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 429 := by
  change r429.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r429,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 86 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow430 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 430 := by
  change r430.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r430,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 68 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 0).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow431 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 431 := by
  change r431.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r431,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 110 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 3).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow432 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 432 := by
  change r432.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r432,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 116 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow433 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 433 := by
  change r433.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r433,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 122 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow434 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 434 := by
  change r434.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r434,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 128 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 0 4).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 0 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow435 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 435 := by
  change r435.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r435,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 134 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow436 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 436 := by
  change r436.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r436,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 140 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow437 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 437 := by
  change r437.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r437,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 214 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 1).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 1 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (1 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow438 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 438 := by
  change r438.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r438,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 220 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow439 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 439 := by
  change r439.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r439,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 226 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow440 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 440 := by
  change r440.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r440,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 208 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 0).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 0 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow441 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 441 := by
  change r441.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r441,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 250 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 3).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 3 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (3 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow442 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 442 := by
  change r442.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r442,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 256 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow443 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 443 := by
  change r443.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r443,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 262 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow444 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 444 := by
  change r444.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r444,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 268 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
  have hNat : (((A.totals 1 4).tau) ≥ (0 : ℤ)) := by
    rcases A.budgets 1 4 with ⟨cnt,nnc,nnt,nna,nnh,nnm,det,geom,extra⟩
    norm_num [nodeDetAllowance] at det
    dsimp [NodeRootTotals.geometry] at geom
    norm_num [nodeContact,nodeShift] at geom
    have aux := extra (by decide : (4 : Fin 7) ≠ 0)
    norm_num [nodeContact,nodeShift,nodeWronskian] at aux
    rcases aux with ⟨plane,wr⟩
    rcases geom with ⟨g₁,g₂⟩
    first | obtain ⟨g₃,g₄⟩ := g₂; omega | omega
  have hRat := (Int.cast_le (R:=ℚ)).2 hNat
  push_cast at hRat
  first | linarith only [hNat] | linarith only [hRat]

theorem nodeRow445 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 445 := by
  change r445.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r445,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 274 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
theorem nodeRow446 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns as : Finset I}
    (kd : KerD45KData S) (roots : ExteriorRootAssignment data rs)
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns)
    (A : NodeRootAssignment data as) (other : ℕ → ℚ) :
    j0SingleMarked.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other)) 446 := by
  change r446.Holds (j0Coordinates kd roots exterior nodes (installNodeRoots A other))
  norm_num [r446,Row.Holds,Form.eval]
  try rw [j0Coordinates_nodeRoot kd roots exterior nodes A other 280 (by decide)]
  norm_num [installNodeRoots,nodeRootGroupValue,nodeRootStart,NodeRootTotals.coordinate]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelJ0ActualNodeRows
