import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
import ProximityPrize.SubmissionBinaryLower.ExteriorShapes6412

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.OddExterior
open B6401Params B6407IntFarkas B6407Table4Common
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

structure Geometry (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) : Prop where
  h2 : (-(exceptional) ≤ 0)
  h3 : (-(n1)+e1 ≤ 0)
  h4 : (-5518542+wf+(-2)*(n3) ≤ 0)
  h5 : (5242874+-(wf)+t=0)
  h6 : (-42725+(6)*(n0)+(3)*(n1)+(-3)*(e1) ≤ 0)
  h7 : (-119039+(6)*(n3)+(2)*(exceptional)+e1 ≤ 0)
  h8 : (-41942+(3)*(tax)+(-2)*(n0)+(-2)*(n3)+(-2)*(e1)+-(t) ≤ 0)
  h22 : ((-2097152)*(x 0)+n0=0)
  h23 : ((-2097152)*(x 1)+n1=0)
  h24 : ((-2097152)*(x 3)+n3=0)
  h25 : ((-1048575)*(x 20)+wf=0)
  h33 : ((-2097152)*(x 14)+(-2097152)*(x 16)+(-2097152)*(x 18)+e1 ≤ 0)
  h89 : (-(rho) ≤ 0)
  h90 : (1048574+(2097152)*(x 6)+(6291456)*(x 7)+(10485760)*(x 8)+-(wf)+tax+-(n0)+-(n3)+-(exceptional)+-(e1)+-(rho) ≤ 0)
  nativeGap : wf + 2097152 * x 5 - 2097152 * x 6 - 6291456 * x 7 - 10485760 * x 8 ≤ 1069545

private def rawE0 : SparseRow := ⟨[(0, 8388608), (1, 8388608), (2, 8388608), (3, 8388608)], 8388608, 8388608⟩

private theorem boundE0 (x : Fin 21 → ℚ) (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1) * x 0 + (1) * x 1 + (1) * x 2 + (1) * x 3 = 1 := by
  have sat := eq rawE0 (show rawE0 ∈ (rows true true 3).2.toList by
    exact List.Mem.head _)
  norm_num [rawE0, RowSatEq, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawE1 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩

private theorem boundE1 (x : Fin 21 → ℚ) (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1) * x 2 + (3) * x 3 + (2) * x 4 + (1) * x 14 + (1) * x 15 + (1) * x 16 + (-1) * x 11 = 0 := by
  have sat := eq rawE1 (show rawE1 ∈ (rows true true 3).2.toList by
    iterate 1 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawE1, RowSatEq, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU0 : SparseRow := ⟨[(0, -8388608), (5, 8388608)], 0, 8388608⟩

private theorem boundU0 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (-1) * x 0 + (1) * x 5 ≤ 0 := by
  have sat := ub rawU0 (show rawU0 ∈ (rows true true 3).1.toList by
    exact List.Mem.head _)
  norm_num [rawU0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU1 : SparseRow := ⟨[(1, -8388608), (6, 8388608)], 0, 8388608⟩

private theorem boundU1 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (-1) * x 1 + (1) * x 6 ≤ 0 := by
  have sat := ub rawU1 (show rawU1 ∈ (rows true true 3).1.toList by
    iterate 1 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU14 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩

private theorem boundU14 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (8388608) * x 11 + (1048576) * x 17 + (-1048576) * x 10 + (-4194304) * x 20 ≤ -10485745 := by
  have sat := ub rawU14 (show rawU14 ∈ (rows true true 3).1.toList by
    iterate 14 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU14, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU17 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩

private theorem boundU17 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (1048576) * x 10 + (-524288) * x 20 ≤ -2621425 := by
  have sat := ub rawU17 (show rawU17 ∈ (rows true true 3).1.toList by
    iterate 17 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU17, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU26 : SparseRow := ⟨[(18, 16777216), (17, -8388608), (1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (16, -8388608)], 120, 8388608⟩

private theorem boundU26 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (2097152) * x 18 + (-1048576) * x 17 + (1048576) * x 1 + (3145728) * x 2 + (3145728) * x 3 + (-1048576) * x 14 + (-3145728) * x 15 + (-1048576) * x 16 ≤ 15 := by
  have sat := ub rawU26 (show rawU26 ∈ (rows true true 3).1.toList by
    iterate 26 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU26, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU29 : SparseRow := ⟨[(0, -50331648), (1, -33554432), (14, -16777216), (15, -50331648), (9, -41943040), (11, -16777216)], -25165704, 8388608⟩

private theorem boundU29 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (-6291456) * x 0 + (-4194304) * x 1 + (-2097152) * x 14 + (-6291456) * x 15 + (-5242880) * x 9 + (-2097152) * x 11 ≤ -3145713 := by
  have sat := ub rawU29 (show rawU29 ∈ (rows true true 3).1.toList by
    iterate 29 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU29, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU30 : SparseRow := ⟨[(9, 33554432), (0, -67108864), (1, -25165824), (14, -41943040), (15, -92274688), (16, -67108864), (10, -16777216), (17, -8388608), (2, 25165824), (3, 25165824)], 120, 8388608⟩

private theorem boundU30 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (4194304) * x 9 + (-8388608) * x 0 + (-3145728) * x 1 + (-5242880) * x 14 + (-11534336) * x 15 + (-8388608) * x 16 + (-2097152) * x 10 + (-1048576) * x 17 + (3145728) * x 2 + (3145728) * x 3 ≤ 15 := by
  have sat := ub rawU30 (show rawU30 ∈ (rows true true 3).1.toList by
    iterate 30 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU30, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU4 : SparseRow := ⟨[(5, -8388608), (6, -8388608), (7, -8388608), (8, -8388608)], -5926828, 8388608⟩

private theorem boundU4 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (-2097152) * x 5 + (-2097152) * x 6 + (-2097152) * x 7 + (-2097152) * x 8 ≤ -1481707 := by
  have sat := ub rawU4 (show rawU4 ∈ (rows true true 3).1.toList by
    iterate 4 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def rawU5 : SparseRow := ⟨[(20, -8388608)], -5242874, 1048575⟩

private theorem boundU5 (x : Fin 21 → ℚ) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r) :
    (-1048575) * x 20 ≤ -5242874 := by
  have sat := ub rawU5 (show rawU5 ∈ (rows true true 3).1.toList by
    iterate 5 apply List.Mem.tail
    exact List.Mem.head _)
  norm_num [rawU5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

theorem pay (x : Fin 21 → ℚ) (wf tax n0 n1 n3 exceptional e1 t s2e rho : ℚ) (g : Geometry x wf tax n0 n1 n3 exceptional e1 t s2e rho)
    (nonneg : ∀ i, 0 ≤ x i) (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    ExteriorShapes6412.NativeRows x wf tax n0 n1 n3 exceptional e1 t s2e rho := by
  constructor
  · linarith only [g.h90, g.h8, g.h7, g.h6, g.h5, g.h3, nonneg 5, nonneg 3, g.h2, g.nativeGap, g.h4, g.h22, g.h23, g.h24, g.h25]
  · linarith only [g.h90, g.h8, g.h7, g.h6, g.h5, g.h3, nonneg 5, nonneg 3, g.h2, g.nativeGap, g.h4, g.h22, g.h23, g.h24, g.h25]
  · linarith only [g.h89, g.h33, g.h8, g.h6, g.h5, nonneg 16, nonneg 14, nonneg 4, nonneg 3, nonneg 0, g.h2, boundE1 x eq, boundE0 x eq, boundU30 x ub, boundU29 x ub, boundU26 x ub, boundU17 x ub, boundU14 x ub, boundU5 x ub, g.h22, g.h23, g.h24, g.h25]
  · linarith only [g.h89, g.h33, g.h8, g.h7, g.h6, g.h5, nonneg 16, nonneg 14, nonneg 4, nonneg 3, nonneg 0, g.h2, boundE1 x eq, boundE0 x eq, boundU30 x ub, boundU29 x ub, boundU26 x ub, boundU17 x ub, boundU14 x ub, g.h22, g.h23, g.h24, g.h25]
  · linarith only [g.h90, g.h33, g.h8, g.h7, g.h6, g.h5, nonneg 16, nonneg 14, nonneg 8, nonneg 4, nonneg 3, nonneg 0, g.h2, boundE1 x eq, boundE0 x eq, boundU30 x ub, boundU29 x ub, boundU26 x ub, boundU17 x ub, boundU14 x ub, boundU4 x ub, boundU1 x ub, boundU0 x ub, g.h22, g.h23, g.h24, g.h25]
  · linarith only [g.h89, g.h33, g.h8, g.h7, g.h6, g.h5, nonneg 16, nonneg 14, nonneg 4, nonneg 3, nonneg 0, g.h2, boundE1 x eq, boundE0 x eq, boundU30 x ub, boundU29 x ub, boundU26 x ub, boundU17 x ub, boundU14 x ub, g.h22, g.h23, g.h24, g.h25]
  · linarith only [g.h89, g.h33, g.h8, g.h7, g.h6, g.h5, nonneg 16, nonneg 14, nonneg 4, nonneg 3, nonneg 0, g.h2, boundE1 x eq, boundE0 x eq, boundU30 x ub, boundU29 x ub, boundU26 x ub, boundU17 x ub, boundU14 x ub, g.h22, g.h23, g.h24, g.h25]
  · linarith only [g.h89, g.h33, g.h8, g.h7, g.h6, g.h5, nonneg 16, nonneg 14, nonneg 4, nonneg 3, nonneg 0, g.h2, boundE1 x eq, boundE0 x eq, boundU30 x ub, boundU29 x ub, boundU26 x ub, boundU17 x ub, boundU14 x ub, g.h22, g.h23, g.h24, g.h25]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.OddExterior
