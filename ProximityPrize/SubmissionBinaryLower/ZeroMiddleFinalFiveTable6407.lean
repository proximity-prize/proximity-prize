import ProximityPrize.SubmissionBinaryLower.ZeroMiddleFinalFiveArithmetic6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleNative
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open B6401Params B6407IntFarkas B6407Table4Common

set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

structure TableCommon (x : Fin 21→ℚ) : Prop where
  h12 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ)))
  h13 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ))
  h14 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ))
  h15 : (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ))
  h17 : (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ)))
  h18 : (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482028 : ℚ)))
  h19 : (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ))
  h20 : (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ)))
  h20b : (((524288 : ℚ) * (x (9 : Fin 21))) + ((-(524288 : ℚ)) * (x (10 : Fin 21))) + ((1048576 : ℚ) * (x (11 : Fin 21))) + ((-(262144 : ℚ)) * (x (20 : Fin 21))) ≤ (-(262129 : ℚ)))
  hBranch :
    (((-6291456 : ℚ) * (x (0 : Fin 21)) + (-4194304 : ℚ) * (x (1 : Fin 21)) + (-5242880 : ℚ) * (x (9 : Fin 21)) +
      (-2097152 : ℚ) * (x (11 : Fin 21)) + (-2097152 : ℚ) * (x (14 : Fin 21)) + (-6291456 : ℚ) * (x (15 : Fin 21)) ≤ (-3145713 : ℚ)) ∨
     (((1048576 : ℚ) * (x (0 : Fin 21)) + (1048576 : ℚ) * (x (1 : Fin 21)) + (3145728 : ℚ) * (x (2 : Fin 21)) +
       (7340032 : ℚ) * (x (3 : Fin 21)) + (4194304 : ℚ) * (x (4 : Fin 21)) + (5242880 : ℚ) * (x (9 : Fin 21)) +
       (-1048576 : ℚ) * (x (10 : Fin 21)) + (2097152 : ℚ) * (x (14 : Fin 21)) + (2097152 : ℚ) * (x (15 : Fin 21)) +
       (2097152 : ℚ) * (x (16 : Fin 21)) + (-1048576 : ℚ) * (x (17 : Fin 21)) ≤ (15 : ℚ)) ∧
      ((-1048576 : ℚ) * (x (0 : Fin 21)) + (1048576 : ℚ) * (x (1 : Fin 21)) + (3145728 : ℚ) * (x (2 : Fin 21)) +
       (-3145728 : ℚ) * (x (4 : Fin 21)) + (1048576 : ℚ) * (x (10 : Fin 21)) + (-5242880 : ℚ) * (x (14 : Fin 21)) +
       (-11534336 : ℚ) * (x (15 : Fin 21)) + (-7340032 : ℚ) * (x (16 : Fin 21)) + (-1048576 : ℚ) * (x (17 : Fin 21)) ≤ (15 : ℚ))))
private def projected2_12 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked2_12 : checkPick (rows false false 2) projected2_12 (2,0) = true := by decide +kernel
theorem native2_12 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_12
  norm_num [projected2_12, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_13 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
private theorem checked2_13 : checkPick (rows false false 2) projected2_13 (0,0) = true := by decide +kernel
theorem native2_13 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_13
  norm_num [projected2_13, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_14 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
private theorem checked2_14 : checkPick (rows false false 2) projected2_14 (0,1) = true := by decide +kernel
theorem native2_14 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_14
  norm_num [projected2_14, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_15 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked2_15 : checkPick (rows false false 2) projected2_15 (0,3) = true := by decide +kernel
theorem native2_15 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_15
  norm_num [projected2_15, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_16 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked2_16 : checkPick (rows false false 2) projected2_16 (0,33) = true := by decide +kernel
theorem native2_16 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_16
  norm_num [projected2_16, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_17 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked2_17 : checkPick (rows false false 2) projected2_17 (0,14) = true := by decide +kernel
theorem native2_17 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_17
  norm_num [projected2_17, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_18 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482028, 2097152⟩
private theorem checked2_18 : checkPick (rows false false 2) projected2_18 (0,4) = true := by decide +kernel
theorem native2_18 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482028 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_18
  norm_num [projected2_18, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_19 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked2_19 : checkPick (rows false false 2) projected2_19 (1,1) = true := by decide +kernel
theorem native2_19 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_19
  norm_num [projected2_19, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_20 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked2_20 : checkPick (rows false false 2) projected2_20 (0,17) = true := by decide +kernel
theorem native2_20 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_20
  norm_num [projected2_20, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_12 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked8_12 : checkPick (rows false true 2) projected8_12 (2,0) = true := by decide +kernel
theorem native8_12 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_12
  norm_num [projected8_12, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_13 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
private theorem checked8_13 : checkPick (rows false true 2) projected8_13 (0,0) = true := by decide +kernel
theorem native8_13 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_13
  norm_num [projected8_13, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_14 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
private theorem checked8_14 : checkPick (rows false true 2) projected8_14 (0,1) = true := by decide +kernel
theorem native8_14 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_14
  norm_num [projected8_14, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_15 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked8_15 : checkPick (rows false true 2) projected8_15 (0,3) = true := by decide +kernel
theorem native8_15 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_15
  norm_num [projected8_15, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_16 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked8_16 : checkPick (rows false true 2) projected8_16 (0,33) = true := by decide +kernel
theorem native8_16 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_16
  norm_num [projected8_16, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_17 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked8_17 : checkPick (rows false true 2) projected8_17 (0,14) = true := by decide +kernel
theorem native8_17 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_17
  norm_num [projected8_17, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_18 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482028, 2097152⟩
private theorem checked8_18 : checkPick (rows false true 2) projected8_18 (0,4) = true := by decide +kernel
theorem native8_18 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482028 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_18
  norm_num [projected8_18, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_19 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked8_19 : checkPick (rows false true 2) projected8_19 (1,1) = true := by decide +kernel
theorem native8_19 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_19
  norm_num [projected8_19, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected8_20 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked8_20 : checkPick (rows false true 2) projected8_20 (0,17) = true := by decide +kernel
theorem native8_20 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_20
  norm_num [projected8_20, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_12 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked14_12 : checkPick (rows true false 2) projected14_12 (2,0) = true := by decide +kernel
theorem native14_12 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_12
  norm_num [projected14_12, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_13 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
private theorem checked14_13 : checkPick (rows true false 2) projected14_13 (0,0) = true := by decide +kernel
theorem native14_13 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_13
  norm_num [projected14_13, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_14 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
private theorem checked14_14 : checkPick (rows true false 2) projected14_14 (0,1) = true := by decide +kernel
theorem native14_14 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_14
  norm_num [projected14_14, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_15 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked14_15 : checkPick (rows true false 2) projected14_15 (0,3) = true := by decide +kernel
theorem native14_15 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_15
  norm_num [projected14_15, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_16 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked14_16 : checkPick (rows true false 2) projected14_16 (0,32) = true := by decide +kernel
theorem native14_16 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_16
  norm_num [projected14_16, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_17 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked14_17 : checkPick (rows true false 2) projected14_17 (0,14) = true := by decide +kernel
theorem native14_17 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_17
  norm_num [projected14_17, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_18 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482028, 2097152⟩
private theorem checked14_18 : checkPick (rows true false 2) projected14_18 (0,4) = true := by decide +kernel
theorem native14_18 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482028 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_18
  norm_num [projected14_18, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_19 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked14_19 : checkPick (rows true false 2) projected14_19 (1,1) = true := by decide +kernel
theorem native14_19 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_19
  norm_num [projected14_19, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected14_20 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked14_20 : checkPick (rows true false 2) projected14_20 (0,17) = true := by decide +kernel
theorem native14_20 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_20
  norm_num [projected14_20, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_12 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked18_12 : checkPick (rows true true 0) projected18_12 (2,0) = true := by decide +kernel
theorem native18_12 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_12
  norm_num [projected18_12, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_13 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
private theorem checked18_13 : checkPick (rows true true 0) projected18_13 (0,0) = true := by decide +kernel
theorem native18_13 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_13
  norm_num [projected18_13, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_14 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
private theorem checked18_14 : checkPick (rows true true 0) projected18_14 (0,1) = true := by decide +kernel
theorem native18_14 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_14
  norm_num [projected18_14, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_15 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked18_15 : checkPick (rows true true 0) projected18_15 (0,3) = true := by decide +kernel
theorem native18_15 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_15
  norm_num [projected18_15, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_16 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked18_16 : checkPick (rows true true 0) projected18_16 (0,35) = true := by decide +kernel
theorem native18_16 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_16
  norm_num [projected18_16, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_17 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked18_17 : checkPick (rows true true 0) projected18_17 (0,14) = true := by decide +kernel
theorem native18_17 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_17
  norm_num [projected18_17, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_18 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482028, 2097152⟩
private theorem checked18_18 : checkPick (rows true true 0) projected18_18 (0,4) = true := by decide +kernel
theorem native18_18 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482028 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_18
  norm_num [projected18_18, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_19 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked18_19 : checkPick (rows true true 0) projected18_19 (1,1) = true := by decide +kernel
theorem native18_19 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_19
  norm_num [projected18_19, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_20 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked18_20 : checkPick (rows true true 0) projected18_20 (0,17) = true := by decide +kernel
theorem native18_20 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_20
  norm_num [projected18_20, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_12 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked20_12 : checkPick (rows true true 2) projected20_12 (2,0) = true := by decide +kernel
theorem native20_12 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_12
  norm_num [projected20_12, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_13 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
private theorem checked20_13 : checkPick (rows true true 2) projected20_13 (0,0) = true := by decide +kernel
theorem native20_13 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_13
  norm_num [projected20_13, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_14 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
private theorem checked20_14 : checkPick (rows true true 2) projected20_14 (0,1) = true := by decide +kernel
theorem native20_14 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_14
  norm_num [projected20_14, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_15 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked20_15 : checkPick (rows true true 2) projected20_15 (0,3) = true := by decide +kernel
theorem native20_15 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_15
  norm_num [projected20_15, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_16 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked20_16 : checkPick (rows true true 2) projected20_16 (0,32) = true := by decide +kernel
theorem native20_16 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_16
  norm_num [projected20_16, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_17 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked20_17 : checkPick (rows true true 2) projected20_17 (0,14) = true := by decide +kernel
theorem native20_17 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_17
  norm_num [projected20_17, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_18 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482028, 2097152⟩
private theorem checked20_18 : checkPick (rows true true 2) projected20_18 (0,4) = true := by decide +kernel
theorem native20_18 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482028 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_18
  norm_num [projected20_18, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_19 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked20_19 : checkPick (rows true true 2) projected20_19 (1,1) = true := by decide +kernel
theorem native20_19 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_19
  norm_num [projected20_19, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected20_20 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked20_20 : checkPick (rows true true 2) projected20_20 (0,17) = true := by decide +kernel
theorem native20_20 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_20
  norm_num [projected20_20, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_20b : SparseRow := ⟨[(9, 4194304), (10, -4194304), (11, 8388608), (20, -2097152)], -2097032, 8388608⟩
private theorem checked2_20b : checkPick (rows false false 2) projected2_20b (0, 18) = true := by decide +kernel
private theorem native2_20b (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    (((524288 : ℚ) * (x (9 : Fin 21))) + ((-(524288 : ℚ)) * (x (10 : Fin 21))) + ((1048576 : ℚ) * (x (11 : Fin 21))) + ((-(262144 : ℚ)) * (x (20 : Fin 21))) ≤ (-(262129 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_20b
  norm_num [projected2_20b, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected2_b2 : SparseRow := ⟨[(0, -50331648), (1, -33554432), (14, -16777216), (15, -50331648), (9, -41943040), (11, -16777216)], -25165704, 8388608⟩
private theorem checked2_b2 : checkPick (rows false false 2) projected2_b2 (0, 30) = true := by decide +kernel
private theorem native2_b2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 2).2.toList, RowSatEq x r) :
    ((-6291456 : ℚ) * (x (0 : Fin 21)) + (-4194304 : ℚ) * (x (1 : Fin 21)) + (-5242880 : ℚ) * (x (9 : Fin 21)) +
      (-2097152 : ℚ) * (x (11 : Fin 21)) + (-2097152 : ℚ) * (x (14 : Fin 21)) + (-6291456 : ℚ) * (x (15 : Fin 21)) ≤ (-3145713 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked2_b2
  norm_num [projected2_b2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem checked8_20b : checkPick (rows false true 2) projected2_20b (0, 18) = true := by decide +kernel
private theorem native8_20b (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    (((524288 : ℚ) * (x (9 : Fin 21))) + ((-(524288 : ℚ)) * (x (10 : Fin 21))) + ((1048576 : ℚ) * (x (11 : Fin 21))) + ((-(262144 : ℚ)) * (x (20 : Fin 21))) ≤ (-(262129 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_20b
  norm_num [projected2_20b, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem checked8_b2 : checkPick (rows false true 2) projected2_b2 (0, 30) = true := by decide +kernel
private theorem native8_b2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 2).2.toList, RowSatEq x r) :
    ((-6291456 : ℚ) * (x (0 : Fin 21)) + (-4194304 : ℚ) * (x (1 : Fin 21)) + (-5242880 : ℚ) * (x (9 : Fin 21)) +
      (-2097152 : ℚ) * (x (11 : Fin 21)) + (-2097152 : ℚ) * (x (14 : Fin 21)) + (-6291456 : ℚ) * (x (15 : Fin 21)) ≤ (-3145713 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked8_b2
  norm_num [projected2_b2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem checked14_20b : checkPick (rows true false 2) projected2_20b (0, 18) = true := by decide +kernel
private theorem native14_20b (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    (((524288 : ℚ) * (x (9 : Fin 21))) + ((-(524288 : ℚ)) * (x (10 : Fin 21))) + ((1048576 : ℚ) * (x (11 : Fin 21))) + ((-(262144 : ℚ)) * (x (20 : Fin 21))) ≤ (-(262129 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_20b
  norm_num [projected2_20b, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem checked14_b2 : checkPick (rows true false 2) projected2_b2 (0, 29) = true := by decide +kernel
private theorem native14_b2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 2).2.toList, RowSatEq x r) :
    ((-6291456 : ℚ) * (x (0 : Fin 21)) + (-4194304 : ℚ) * (x (1 : Fin 21)) + (-5242880 : ℚ) * (x (9 : Fin 21)) +
      (-2097152 : ℚ) * (x (11 : Fin 21)) + (-2097152 : ℚ) * (x (14 : Fin 21)) + (-6291456 : ℚ) * (x (15 : Fin 21)) ≤ (-3145713 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked14_b2
  norm_num [projected2_b2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem checked18_20b : checkPick (rows true true 0) projected2_20b (0, 18) = true := by decide +kernel
private theorem native18_20b (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    (((524288 : ℚ) * (x (9 : Fin 21))) + ((-(524288 : ℚ)) * (x (10 : Fin 21))) + ((1048576 : ℚ) * (x (11 : Fin 21))) + ((-(262144 : ℚ)) * (x (20 : Fin 21))) ≤ (-(262129 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_20b
  norm_num [projected2_20b, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_b0a : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem checked18_b0a : checkPick (rows true true 0) projected18_b0a (0, 31) = true := by decide +kernel
private theorem native18_b0a (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    ((1048576 : ℚ) * (x (0 : Fin 21)) + (1048576 : ℚ) * (x (1 : Fin 21)) + (3145728 : ℚ) * (x (2 : Fin 21)) +
      (7340032 : ℚ) * (x (3 : Fin 21)) + (4194304 : ℚ) * (x (4 : Fin 21)) + (5242880 : ℚ) * (x (9 : Fin 21)) +
      (-1048576 : ℚ) * (x (10 : Fin 21)) + (2097152 : ℚ) * (x (14 : Fin 21)) + (2097152 : ℚ) * (x (15 : Fin 21)) +
      (2097152 : ℚ) * (x (16 : Fin 21)) + (-1048576 : ℚ) * (x (17 : Fin 21)) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_b0a
  norm_num [projected18_b0a, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected18_b0b : SparseRow := ⟨[(10, 8388608), (17, -8388608), (1, 8388608), (2, 25165824), (4, -25165824), (0, -8388608), (14, -41943040), (15, -92274688), (16, -58720256)], 120, 8388608⟩
private theorem checked18_b0b : checkPick (rows true true 0) projected18_b0b (0, 34) = true := by decide +kernel
private theorem native18_b0b (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 0).2.toList, RowSatEq x r) :
    ((-1048576 : ℚ) * (x (0 : Fin 21)) + (1048576 : ℚ) * (x (1 : Fin 21)) + (3145728 : ℚ) * (x (2 : Fin 21)) +
      (-3145728 : ℚ) * (x (4 : Fin 21)) + (1048576 : ℚ) * (x (10 : Fin 21)) + (-5242880 : ℚ) * (x (14 : Fin 21)) +
      (-11534336 : ℚ) * (x (15 : Fin 21)) + (-7340032 : ℚ) * (x (16 : Fin 21)) + (-1048576 : ℚ) * (x (17 : Fin 21)) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked18_b0b
  norm_num [projected18_b0b, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem checked20_20b : checkPick (rows true true 2) projected2_20b (0, 18) = true := by decide +kernel
private theorem native20_20b (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    (((524288 : ℚ) * (x (9 : Fin 21))) + ((-(524288 : ℚ)) * (x (10 : Fin 21))) + ((1048576 : ℚ) * (x (11 : Fin 21))) + ((-(262144 : ℚ)) * (x (20 : Fin 21))) ≤ (-(262129 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_20b
  norm_num [projected2_20b, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem checked20_b2 : checkPick (rows true true 2) projected2_b2 (0, 29) = true := by decide +kernel
private theorem native20_b2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 2).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 2).2.toList, RowSatEq x r) :
    ((-6291456 : ℚ) * (x (0 : Fin 21)) + (-4194304 : ℚ) * (x (1 : Fin 21)) + (-5242880 : ℚ) * (x (9 : Fin 21)) +
      (-2097152 : ℚ) * (x (11 : Fin 21)) + (-2097152 : ℚ) * (x (14 : Fin 21)) + (-6291456 : ℚ) * (x (15 : Fin 21)) ≤ (-3145713 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked20_b2
  norm_num [projected2_b2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem assemble2 {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (ha : w.rGt=false) (hb : w.r4g4=false) (hc : w.bCase=2) : TableCommon w.point := by
  have upper := w.upper
  have equal := w.equal
  rw [ha,hb,hc] at upper equal
  exact ⟨native2_12 _ upper equal, native2_13 _ upper equal, native2_14 _ upper equal, native2_15 _ upper equal, native2_17 _ upper equal, native2_18 _ upper equal, native2_19 _ upper equal, native2_20 _ upper equal, native2_20b _ upper equal, Or.inl (native2_b2 _ upper equal)⟩

private theorem assemble8 {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (ha : w.rGt=false) (hb : w.r4g4=true) (hc : w.bCase=2) : TableCommon w.point := by
  have upper := w.upper
  have equal := w.equal
  rw [ha,hb,hc] at upper equal
  exact ⟨native8_12 _ upper equal, native8_13 _ upper equal, native8_14 _ upper equal, native8_15 _ upper equal, native8_17 _ upper equal, native8_18 _ upper equal, native8_19 _ upper equal, native8_20 _ upper equal, native8_20b _ upper equal, Or.inl (native8_b2 _ upper equal)⟩

private theorem assemble14 {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (ha : w.rGt=true) (hb : w.r4g4=false) (hc : w.bCase=2) : TableCommon w.point := by
  have upper := w.upper
  have equal := w.equal
  rw [ha,hb,hc] at upper equal
  exact ⟨native14_12 _ upper equal, native14_13 _ upper equal, native14_14 _ upper equal, native14_15 _ upper equal, native14_17 _ upper equal, native14_18 _ upper equal, native14_19 _ upper equal, native14_20 _ upper equal, native14_20b _ upper equal, Or.inl (native14_b2 _ upper equal)⟩

private theorem assemble18 {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (ha : w.rGt=true) (hb : w.r4g4=true) (hc : w.bCase=0) : TableCommon w.point := by
  have upper := w.upper
  have equal := w.equal
  rw [ha,hb,hc] at upper equal
  exact ⟨native18_12 _ upper equal, native18_13 _ upper equal, native18_14 _ upper equal, native18_15 _ upper equal, native18_17 _ upper equal, native18_18 _ upper equal, native18_19 _ upper equal, native18_20 _ upper equal, native18_20b _ upper equal, Or.inr ⟨native18_b0a _ upper equal, native18_b0b _ upper equal⟩⟩

private theorem assemble20 {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (ha : w.rGt=true) (hb : w.r4g4=true) (hc : w.bCase=2) : TableCommon w.point := by
  have upper := w.upper
  have equal := w.equal
  rw [ha,hb,hc] at upper equal
  exact ⟨native20_12 _ upper equal, native20_13 _ upper equal, native20_14 _ upper equal, native20_15 _ upper equal, native20_17 _ upper equal, native20_18 _ upper equal, native20_19 _ upper equal, native20_20 _ upper equal, native20_20b _ upper equal, Or.inl (native20_b2 _ upper equal)⟩

theorem table_common {D : KerD45Data} {S : KerD45Syzygy D} (w : Witness D S)
    (remaining : Remaining w) : TableCommon w.point := by
  rcases remaining with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact assemble2 w ha hb hc
  · exact assemble8 w ha hb hc
  · exact assemble14 w ha hb hc
  · exact assemble18 w ha hb hc
  · exact assemble20 w ha hb hc
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
