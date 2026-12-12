import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleNative
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.ExteriorWitnessTable6411

open B6401Params B6407IntFarkas B6407Table4Common

set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

structure TableCommon (x : Fin 21→ℚ) : Prop where
  h12 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ)))
  h13 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ))
  h14 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ))
  h17 : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ)))
  h18 : (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1481707 : ℚ)))
  h19 : (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ))
  h20 : (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ)))
private def projection12 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩

private theorem row12 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s)
    (rem : EvenRemaining w) : (((0 : ℚ) + ((-(1 : ℚ)) * (w.point (0 : Fin 21))) + ((-(1 : ℚ)) * (w.point (1 : Fin 21))) + ((-(1 : ℚ)) * (w.point (2 : Fin 21))) + ((-(1 : ℚ)) * (w.point (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have check : checkPick (rows w.rGt w.r4g4 w.bCase) projection12 (2,0) = true := by
    rcases rem with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc] <;> decide +kernel
  have sat := checkPick_sound w.point _ w.upper w.equal _ _ check
  norm_num [projection12, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projection13 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩

private theorem row13 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s)
    (rem : EvenRemaining w) : (((0 : ℚ) + ((-(1 : ℚ)) * (w.point (0 : Fin 21))) + ((1 : ℚ) * (w.point (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have check : checkPick (rows w.rGt w.r4g4 w.bCase) projection13 (0,0) = true := by
    rcases rem with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc] <;> decide +kernel
  have sat := checkPick_sound w.point _ w.upper w.equal _ _ check
  norm_num [projection13, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projection14 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩

private theorem row14 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s)
    (rem : EvenRemaining w) : (((0 : ℚ) + ((-(1 : ℚ)) * (w.point (1 : Fin 21))) + ((1 : ℚ) * (w.point (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have check : checkPick (rows w.rGt w.r4g4 w.bCase) projection14 (0,1) = true := by
    rcases rem with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc] <;> decide +kernel
  have sat := checkPick_sound w.point _ w.upper w.equal _ _ check
  norm_num [projection14, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projection17 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩

private theorem row17 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s)
    (rem : EvenRemaining w) : (((0 : ℚ) + ((-(1048576 : ℚ)) * (w.point (10 : Fin 21))) + ((8388608 : ℚ) * (w.point (11 : Fin 21))) + ((1048576 : ℚ) * (w.point (17 : Fin 21))) + ((-(4194304 : ℚ)) * (w.point (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have check : checkPick (rows w.rGt w.r4g4 w.bCase) projection17 (0,14) = true := by
    rcases rem with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc] <;> decide +kernel
  have sat := checkPick_sound w.point _ w.upper w.equal _ _ check
  norm_num [projection17, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projection18 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1481707, 2097152⟩

private theorem row18 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s)
    (rem : EvenRemaining w) : (((0 : ℚ) + ((-(2097152 : ℚ)) * (w.point (5 : Fin 21))) + ((-(2097152 : ℚ)) * (w.point (6 : Fin 21))) + ((-(2097152 : ℚ)) * (w.point (7 : Fin 21))) + ((-(2097152 : ℚ)) * (w.point (8 : Fin 21)))) ≤ (-(1481707 : ℚ))) := by
  have check : checkPick (rows w.rGt w.r4g4 w.bCase) projection18 (0,4) = true := by
    rcases rem with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc] <;> decide +kernel
  have sat := checkPick_sound w.point _ w.upper w.equal _ _ check
  norm_num [projection18, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projection19 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩

private theorem row19 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s)
    (rem : EvenRemaining w) : (((0 : ℚ) + ((1 : ℚ) * (w.point (2 : Fin 21))) + ((3 : ℚ) * (w.point (3 : Fin 21))) + ((2 : ℚ) * (w.point (4 : Fin 21))) + ((-(1 : ℚ)) * (w.point (11 : Fin 21))) + ((1 : ℚ) * (w.point (14 : Fin 21))) + ((1 : ℚ) * (w.point (15 : Fin 21))) + ((1 : ℚ) * (w.point (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have check : checkPick (rows w.rGt w.r4g4 w.bCase) projection19 (1,1) = true := by
    rcases rem with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc] <;> decide +kernel
  have sat := checkPick_sound w.point _ w.upper w.equal _ _ check
  norm_num [projection19, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projection20 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩

private theorem row20 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s)
    (rem : EvenRemaining w) : (((0 : ℚ) + ((1048576 : ℚ) * (w.point (10 : Fin 21))) + ((-(524288 : ℚ)) * (w.point (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have check : checkPick (rows w.rGt w.r4g4 w.bCase) projection20 (0,17) = true := by
    rcases rem with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc] <;> decide +kernel
  have sat := checkPick_sound w.point _ w.upper w.equal _ _ check
  norm_num [projection20, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

theorem table6411 {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s) (rem : EvenRemaining w) :
    TableCommon w.point := ⟨row12 w rem,row13 w rem,row14 w rem,row17 w rem,row18 w rem,row19 w rem,row20 w rem⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.ExteriorWitnessTable6411
