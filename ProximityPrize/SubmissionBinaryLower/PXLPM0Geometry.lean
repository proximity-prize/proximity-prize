import ProximityPrize.SubmissionBinaryLower.PXLFullB
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM0Geom
open B6407IntFarkas B6401Params B6407Table4Common B6407Table4K BetaKernel.Table BetaKernel.Table.PXLFullB
set_option maxHeartbeats 3000000
set_option maxRecDepth 6100
def r0 : BetaKernel6410.Row := (⟨[(680, -1)], false⟩ : BetaKernel6410.Row)
private theorem use0 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 4) : (r0).Holds x := by
  have c4 : x 680 = p 4 := embed 4
  norm_num [r0, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c4] <;>
  linarith only [h0]
def r1 : BetaKernel6410.Row := (⟨[(704, -1)], false⟩ : BetaKernel6410.Row)
private theorem use1 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 28) : (r1).Holds x := by
  have c28 : x 704 = p 28 := embed 28
  norm_num [r1, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c28] <;>
  linarith only [h0]
def r2 : BetaKernel6410.Row := (⟨[(708, -1)], false⟩ : BetaKernel6410.Row)
private theorem use2 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 32) : (r2).Holds x := by
  have c32 : x 708 = p 32 := embed 32
  norm_num [r2, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c32] <;>
  linarith only [h0]
def r3 : BetaKernel6410.Row := (⟨[(709, -1)], false⟩ : BetaKernel6410.Row)
private theorem use3 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 33) : (r3).Holds x := by
  have c33 : x 709 = p 33 := embed 33
  norm_num [r3, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c33] <;>
  linarith only [h0]
def r4 : BetaKernel6410.Row := (⟨[(720, -1)], false⟩ : BetaKernel6410.Row)
private theorem use4 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 44) : (r4).Holds x := by
  have c44 : x 720 = p 44 := embed 44
  norm_num [r4, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c44] <;>
  linarith only [h0]
def r5 : BetaKernel6410.Row := (⟨[(0, 1), (676, -1), (677, -1), (678, -1), (679, -1)], false⟩ : BetaKernel6410.Row)
private theorem use5 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow0) : (r5).Holds x := by
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [bRow0, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r5, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3] <;>
  linarith only [h0]
def r6 : BetaKernel6410.Row := (⟨[(676, -1), (677, -1), (678, -1), (679, -1), (694, 1), (695, 1), (696, 1), (704, 1)], false⟩ : BetaKernel6410.Row)
private theorem use6 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow2) : (r6).Holds x := by
  have c28 : x 704 = p 28 := embed 28
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c18 : x 694 = p 18 := embed 18
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [bRow2, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r6, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c18, c19, c20, c28] <;>
  linarith only [h0]
def r7 : BetaKernel6410.Row := (⟨[(677, -1), (694, 1)], false⟩ : BetaKernel6410.Row)
private theorem use7 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow5) : (r7).Holds x := by
  have c18 : x 694 = p 18 := embed 18
  have c1 : x 677 = p 1 := embed 1
  norm_num [bRow5, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r7, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c18] <;>
  linarith only [h0]
def r8 : BetaKernel6410.Row := (⟨[(694, -1), (710, -1), (711, 1)], false⟩ : BetaKernel6410.Row)
private theorem use8 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow32) : (r8).Holds x := by
  have c35 : x 711 = p 35 := embed 35
  have c34 : x 710 = p 34 := embed 34
  have c18 : x 694 = p 18 := embed 18
  norm_num [bRow32, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r8, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c18, c34, c35] <;>
  linarith only [h0]
def r9 : BetaKernel6410.Row := (⟨[(0, 2621425), (687, 1048576), (724, -524288)], false⟩ : BetaKernel6410.Row)
private theorem use9 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow57) : (r9).Holds x := by
  have c48 : x 724 = p 48 := embed 48
  have c11 : x 687 = p 11 := embed 11
  norm_num [bRow57, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r9, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c11, c48] <;>
  linarith only [h0]
def r10 : BetaKernel6410.Row := (⟨[(686, 2), (688, -1), (689, -2), (695, 3), (696, 3), (710, -3), (711, 1), (712, 1)], false⟩ : BetaKernel6410.Row)
private theorem use10 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow58) : (r10).Holds x := by
  have c36 : x 712 = p 36 := embed 36
  have c35 : x 711 = p 35 := embed 35
  have c34 : x 710 = p 34 := embed 34
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c13 : x 689 = p 13 := embed 13
  have c12 : x 688 = p 12 := embed 12
  have c10 : x 686 = p 10 := embed 10
  norm_num [bRow58, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r10, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c10, c12, c13, c19, c20, c34, c35, c36] <;>
  linarith only [h0]
def r11 : BetaKernel6410.Row := (⟨[(0, -15), (677, 1048576), (678, 2097152), (679, 4194304), (680, 2097152), (689, -1048576), (692, -1048576), (694, -1048576), (695, -1048576), (696, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use11 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow73) : (r11).Holds x := by
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c18 : x 694 = p 18 := embed 18
  have c16 : x 692 = p 16 := embed 16
  have c13 : x 689 = p 13 := embed 13
  have c4 : x 680 = p 4 := embed 4
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  norm_num [bRow73, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r11, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c2, c3, c4, c13, c16, c18, c19, c20] <;>
  linarith only [h0]
def r12 : BetaKernel6410.Row := (⟨[(665, -1), (676, 2097152)], true⟩ : BetaKernel6410.Row)
def r13 : BetaKernel6410.Row := (⟨[(671, -1), (677, 2097152)], true⟩ : BetaKernel6410.Row)
def r14 : BetaKernel6410.Row := (⟨[(666, -1), (679, 2097152)], true⟩ : BetaKernel6410.Row)
def r15 : BetaKernel6410.Row := (⟨[(0, -5242874), (1, -1), (724, 1048575)], true⟩ : BetaKernel6410.Row)
def r16 : BetaKernel6410.Row := (⟨[(0, -15), (676, -2097152), (677, -2097152), (679, 2097152), (680, 6291456), (685, 2097152), (687, -2097152), (693, -4194304), (694, 2097152), (708, 4194304), (709, 5242880), (710, 4194304), (711, -2097152), (712, -1048576), (720, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use16 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge0) : (r16).Holds x := by
  have c44 : x 720 = p 44 := embed 44
  have c36 : x 712 = p 36 := embed 36
  have c35 : x 711 = p 35 := embed 35
  have c34 : x 710 = p 34 := embed 34
  have c33 : x 709 = p 33 := embed 33
  have c32 : x 708 = p 32 := embed 32
  have c18 : x 694 = p 18 := embed 18
  have c17 : x 693 = p 17 := embed 17
  have c11 : x 687 = p 11 := embed 11
  have c9 : x 685 = p 9 := embed 9
  have c4 : x 680 = p 4 := embed 4
  have c3 : x 679 = p 3 := embed 3
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [edge0, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r16, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c3, c4, c9, c11, c17, c18, c32, c33, c34, c35, c36, c44] <;>
  linarith only [h0]
def extra0 : Array BetaKernel6410.Row := #[r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16]
def r17 : BetaKernel6410.Row := (⟨[(679, -1)], false⟩ : BetaKernel6410.Row)
private theorem use17 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 3) : (r17).Holds x := by
  have c3 : x 679 = p 3 := embed 3
  norm_num [r17, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c3] <;>
  linarith only [h0]
def r18 : BetaKernel6410.Row := (⟨[(686, 2), (688, -1), (695, 1), (696, 1), (702, -1), (706, 1)], false⟩ : BetaKernel6410.Row)
private theorem use18 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow59) : (r18).Holds x := by
  have c30 : x 706 = p 30 := embed 30
  have c26 : x 702 = p 26 := embed 26
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c12 : x 688 = p 12 := embed 12
  have c10 : x 686 = p 10 := embed 10
  norm_num [bRow59, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r18, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c10, c12, c19, c20, c26, c30] <;>
  linarith only [h0]
def r19 : BetaKernel6410.Row := (⟨[(676, 1), (677, 1), (678, 1), (679, 1), (695, -1), (696, -1), (702, 1), (713, -1)], false⟩ : BetaKernel6410.Row)
private theorem use19 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow79) : (r19).Holds x := by
  have c37 : x 713 = p 37 := embed 37
  have c26 : x 702 = p 26 := embed 26
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [bRow79, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r19, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c19, c20, c26, c37] <;>
  linarith only [h0]
def r20 : BetaKernel6410.Row := (⟨[(685, 5), (687, -1), (692, 2), (693, -4), (706, -1), (713, 1)], true⟩ : BetaKernel6410.Row)
private theorem use20 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge4) (h1 : RowSatLe p edge5) : (r20).Holds x := by
  have c37 : x 713 = p 37 := embed 37
  have c30 : x 706 = p 30 := embed 30
  have c17 : x 693 = p 17 := embed 17
  have c16 : x 692 = p 16 := embed 16
  have c11 : x 687 = p 11 := embed 11
  have c9 : x 685 = p 9 := embed 9
  norm_num [edge4, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [edge5, RowSatLe, evalRow, BASE_DEN, N] at h1
  norm_num [r20, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c9, c11, c16, c17, c30, c37] <;>
  linarith only [h0, h1]
def extra1 : Array BetaKernel6410.Row := #[r17,r5,r9,r18,r19,r14,r15,r20]
def r21 : BetaKernel6410.Row := (⟨[(676, -1), (677, -1), (678, -1), (679, -1), (695, 1), (696, 1), (702, -1), (713, 1)], false⟩ : BetaKernel6410.Row)
private theorem use21 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow1) : (r21).Holds x := by
  have c37 : x 713 = p 37 := embed 37
  have c26 : x 702 = p 26 := embed 26
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [bRow1, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r21, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c19, c20, c26, c37] <;>
  linarith only [h0]
def r22 : BetaKernel6410.Row := (⟨[(701, -1), (702, 1)], false⟩ : BetaKernel6410.Row)
private theorem use22 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow42) : (r22).Holds x := by
  have c26 : x 702 = p 26 := embed 26
  have c25 : x 701 = p 25 := embed 25
  norm_num [bRow42, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r22, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c25, c26] <;>
  linarith only [h0]
def r23 : BetaKernel6410.Row := (⟨[(0, -28), (724, 5)], false⟩ : BetaKernel6410.Row)
private theorem use23 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow48) : (r23).Holds x := by
  have c48 : x 724 = p 48 := embed 48
  norm_num [bRow48, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r23, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c48] <;>
  linarith only [h0]
def r24 : BetaKernel6410.Row := (⟨[(678, 1), (679, 2), (680, 1), (686, -1), (695, -1), (696, -1), (701, 1)], false⟩ : BetaKernel6410.Row)
private theorem use24 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow69) : (r24).Holds x := by
  have c25 : x 701 = p 25 := embed 25
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c10 : x 686 = p 10 := embed 10
  have c4 : x 680 = p 4 := embed 4
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  norm_num [bRow69, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r24, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c2, c3, c4, c10, c19, c20, c25] <;>
  linarith only [h0]
def r25 : BetaKernel6410.Row := (⟨[(0, 1048561), (687, -1048576), (706, -1048576), (713, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use25 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge1) : (r25).Holds x := by
  have c37 : x 713 = p 37 := embed 37
  have c30 : x 706 = p 30 := embed 30
  have c11 : x 687 = p 11 := embed 11
  norm_num [edge1, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r25, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c11, c30, c37] <;>
  linarith only [h0]
def extra2 : Array BetaKernel6410.Row := #[r0,r5,r21,r22,r23,r9,r18,r24,r12,r13,r14,r15,r25]
def r26 : BetaKernel6410.Row := (⟨[(696, -1)], false⟩ : BetaKernel6410.Row)
private theorem use26 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 20) : (r26).Holds x := by
  have c20 : x 696 = p 20 := embed 20
  norm_num [r26, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c20] <;>
  linarith only [h0]
def r27 : BetaKernel6410.Row := (⟨[(702, -1)], false⟩ : BetaKernel6410.Row)
private theorem use27 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 26) : (r27).Holds x := by
  have c26 : x 702 = p 26 := embed 26
  norm_num [r27, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c26] <;>
  linarith only [h0]
def r28 : BetaKernel6410.Row := (⟨[(715, -1)], false⟩ : BetaKernel6410.Row)
private theorem use28 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 39) : (r28).Holds x := by
  have c39 : x 715 = p 39 := embed 39
  norm_num [r28, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c39] <;>
  linarith only [h0]
def r29 : BetaKernel6410.Row := (⟨[(678, -1), (695, 1)], false⟩ : BetaKernel6410.Row)
private theorem use29 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow9) : (r29).Holds x := by
  have c19 : x 695 = p 19 := embed 19
  have c2 : x 678 = p 2 := embed 2
  norm_num [bRow9, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r29, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c2, c19] <;>
  linarith only [h0]
def r30 : BetaKernel6410.Row := (⟨[(689, -1), (695, 1), (696, 1), (702, 1), (703, -1), (705, 1)], false⟩ : BetaKernel6410.Row)
private theorem use30 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow26) : (r30).Holds x := by
  have c29 : x 705 = p 29 := embed 29
  have c27 : x 703 = p 27 := embed 27
  have c26 : x 702 = p 26 := embed 26
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c13 : x 689 = p 13 := embed 13
  norm_num [bRow26, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r30, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c13, c19, c20, c26, c27, c29] <;>
  linarith only [h0]
def r31 : BetaKernel6410.Row := (⟨[(694, -1), (708, 1)], false⟩ : BetaKernel6410.Row)
private theorem use31 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow33) : (r31).Holds x := by
  have c32 : x 708 = p 32 := embed 32
  have c18 : x 694 = p 18 := embed 18
  norm_num [bRow33, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r31, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c18, c32] <;>
  linarith only [h0]
def r32 : BetaKernel6410.Row := (⟨[(0, -15), (685, 2621440), (686, 1048576), (687, -524288), (688, -524288), (692, 1048576), (693, -2097152)], false⟩ : BetaKernel6410.Row)
private theorem use32 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow62) : (r32).Holds x := by
  have c17 : x 693 = p 17 := embed 17
  have c16 : x 692 = p 16 := embed 16
  have c12 : x 688 = p 12 := embed 12
  have c11 : x 687 = p 11 := embed 11
  have c10 : x 686 = p 10 := embed 10
  have c9 : x 685 = p 9 := embed 9
  norm_num [bRow62, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r32, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c9, c10, c11, c12, c16, c17] <;>
  linarith only [h0]
def r33 : BetaKernel6410.Row := (⟨[(0, 4194289), (676, -4194304), (677, -4194304), (678, 4194304), (679, 4194304), (680, 4194304), (686, 2097152), (687, 1048576), (688, -1048576), (689, -2097152), (692, -4194304), (693, -4194304), (694, 4194304), (695, -4194304), (702, -4194304), (703, 4194304), (705, -4194304), (715, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use33 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge2) : (r33).Holds x := by
  have c39 : x 715 = p 39 := embed 39
  have c29 : x 705 = p 29 := embed 29
  have c27 : x 703 = p 27 := embed 27
  have c26 : x 702 = p 26 := embed 26
  have c19 : x 695 = p 19 := embed 19
  have c18 : x 694 = p 18 := embed 18
  have c17 : x 693 = p 17 := embed 17
  have c16 : x 692 = p 16 := embed 16
  have c13 : x 689 = p 13 := embed 13
  have c12 : x 688 = p 12 := embed 12
  have c11 : x 687 = p 11 := embed 11
  have c10 : x 686 = p 10 := embed 10
  have c4 : x 680 = p 4 := embed 4
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [edge2, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r33, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c10, c11, c12, c13, c16, c17, c18, c19, c26, c27, c29, c39] <;>
  linarith only [h0]
def r34 : BetaKernel6410.Row := (⟨[(0, -15), (677, 1048576), (692, -1048576), (703, 1048576), (705, -1048576), (708, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use34 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge3) : (r34).Holds x := by
  have c32 : x 708 = p 32 := embed 32
  have c29 : x 705 = p 29 := embed 29
  have c27 : x 703 = p 27 := embed 27
  have c16 : x 692 = p 16 := embed 16
  have c1 : x 677 = p 1 := embed 1
  norm_num [edge3, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r34, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c16, c27, c29, c32] <;>
  linarith only [h0]
def extra3 : Array BetaKernel6410.Row := #[r0,r26,r27,r28,r5,r29,r30,r31,r32,r11,r12,r13,r14,r15,r33,r34]
def r35 : BetaKernel6410.Row := (⟨[(707, -1)], false⟩ : BetaKernel6410.Row)
private theorem use35 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 31) : (r35).Holds x := by
  have c31 : x 707 = p 31 := embed 31
  norm_num [r35, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c31] <;>
  linarith only [h0]
def r36 : BetaKernel6410.Row := (⟨[(710, -1)], false⟩ : BetaKernel6410.Row)
private theorem use36 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : 0 ≤ p 34) : (r36).Holds x := by
  have c34 : x 710 = p 34 := embed 34
  norm_num [r36, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c34] <;>
  linarith only [h0]
def r37 : BetaKernel6410.Row := (⟨[(679, -1), (696, 1)], false⟩ : BetaKernel6410.Row)
private theorem use37 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow13) : (r37).Holds x := by
  have c20 : x 696 = p 20 := embed 20
  have c3 : x 679 = p 3 := embed 3
  norm_num [bRow13, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r37, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c3, c20] <;>
  linarith only [h0]
def r38 : BetaKernel6410.Row := (⟨[(0, -15), (692, -1048576), (703, 1048576)], false⟩ : BetaKernel6410.Row)
private theorem use38 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow28) : (r38).Holds x := by
  have c27 : x 703 = p 27 := embed 27
  have c16 : x 692 = p 16 := embed 16
  norm_num [bRow28, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r38, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c16, c27] <;>
  linarith only [h0]
def r39 : BetaKernel6410.Row := (⟨[(693, -1), (707, 1), (708, 1), (709, 1), (710, 1)], false⟩ : BetaKernel6410.Row)
private theorem use39 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p bRow31) : (r39).Holds x := by
  have c34 : x 710 = p 34 := embed 34
  have c33 : x 709 = p 33 := embed 33
  have c32 : x 708 = p 32 := embed 32
  have c31 : x 707 = p 31 := embed 31
  have c17 : x 693 = p 17 := embed 17
  norm_num [bRow31, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r39, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c17, c31, c32, c33, c34] <;>
  linarith only [h0]
def r40 : BetaKernel6410.Row := (⟨[(0, 3145713), (676, -4194304), (677, -4194304), (678, 4194304), (679, 4194304), (680, 4194304), (685, -5242880), (687, 2097152), (689, -2097152), (692, -6291456), (694, 4194304), (695, -4194304), (702, -4194304), (703, 4194304), (705, -4194304), (715, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use40 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge6) : (r40).Holds x := by
  have c39 : x 715 = p 39 := embed 39
  have c29 : x 705 = p 29 := embed 29
  have c27 : x 703 = p 27 := embed 27
  have c26 : x 702 = p 26 := embed 26
  have c19 : x 695 = p 19 := embed 19
  have c18 : x 694 = p 18 := embed 18
  have c16 : x 692 = p 16 := embed 16
  have c13 : x 689 = p 13 := embed 13
  have c11 : x 687 = p 11 := embed 11
  have c9 : x 685 = p 9 := embed 9
  have c4 : x 680 = p 4 := embed 4
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [edge6, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r40, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c9, c11, c13, c16, c18, c19, c26, c27, c29, c39] <;>
  linarith only [h0]
def r41 : BetaKernel6410.Row := (⟨[(0, -15), (677, 1048576), (678, 2097152), (679, 4194304), (680, 2097152), (689, -1048576), (692, -1048576), (695, -1048576), (696, -1048576), (708, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use41 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge7) : (r41).Holds x := by
  have c32 : x 708 = p 32 := embed 32
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c16 : x 692 = p 16 := embed 16
  have c13 : x 689 = p 13 := embed 13
  have c4 : x 680 = p 4 := embed 4
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  norm_num [edge7, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r41, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c2, c3, c4, c13, c16, c19, c20, c32] <;>
  linarith only [h0]
def r42 : BetaKernel6410.Row := (⟨[(0, -15), (676, -1048576), (677, -1048576), (678, 5767168), (679, 5767168), (680, 2097152), (687, 1048576), (692, -3145728), (693, -524288), (694, 1048576), (695, -5767168), (696, -3670016), (702, -2097152), (703, 5242880), (705, -5767168), (706, -1048576), (707, -2621440), (710, -2621440), (715, 5767168)], false⟩ : BetaKernel6410.Row)
private theorem use42 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = p i) (h0 : RowSatLe p edge8) : (r42).Holds x := by
  have c39 : x 715 = p 39 := embed 39
  have c34 : x 710 = p 34 := embed 34
  have c31 : x 707 = p 31 := embed 31
  have c30 : x 706 = p 30 := embed 30
  have c29 : x 705 = p 29 := embed 29
  have c27 : x 703 = p 27 := embed 27
  have c26 : x 702 = p 26 := embed 26
  have c20 : x 696 = p 20 := embed 20
  have c19 : x 695 = p 19 := embed 19
  have c18 : x 694 = p 18 := embed 18
  have c17 : x 693 = p 17 := embed 17
  have c16 : x 692 = p 16 := embed 16
  have c11 : x 687 = p 11 := embed 11
  have c4 : x 680 = p 4 := embed 4
  have c3 : x 679 = p 3 := embed 3
  have c2 : x 678 = p 2 := embed 2
  have c1 : x 677 = p 1 := embed 1
  have c0 : x 676 = p 0 := embed 0
  norm_num [edge8, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r42, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c11, c16, c17, c18, c19, c20, c26, c27, c29, c30, c31, c34, c39] <;>
  linarith only [h0]
def extra4 : Array BetaKernel6410.Row := #[r0,r27,r35,r3,r36,r28,r5,r29,r37,r30,r38,r39,r18,r32,r11,r12,r13,r14,r15,r40,r41,r42]
theorem impossible {D : KerD45Data} {S : KerD45Syzygy D} (kd : KerD45KData S) (w : Window D)
    (x : ℕ → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (676 + i.val) = pointB S kd i)
    (s12 : (r12).Holds x)
    (s13 : (r13).Holds x)
    (s14 : (r14).Holds x)
    (s15 : (r15).Holds x)
    (dead0 : BetaKernel6410.Satisfies extra0 x → False)
    (dead1 : BetaKernel6410.Satisfies extra1 x → False)
    (dead2 : BetaKernel6410.Satisfies extra2 x → False)
    (dead3 : BetaKernel6410.Satisfies extra3 x → False)
    (dead4 : BetaKernel6410.Satisfies extra4 x → False)
    : False := by
  obtain ⟨nn,common⟩ := realizeB_at S kd w
  obtain ⟨o,branch⟩ := PXLFullB.realize S kd w
  fin_cases o
  · apply dead1
    intro i hi
    change i < 8 at hi
    interval_cases i
    · exact use17 x _ one embed (nn 3)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use18 x _ one embed (common bRow59 (by simp [bRows]))
    · exact use19 x _ one embed (common bRow79 (by simp [bRows]))
    · exact s14
    · exact s15
    · exact use20 x _ one embed (branch edge4 (by simp [edges])) (branch edge5 (by simp [edges]))
  · apply dead4
    intro i hi
    change i < 22 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 4)
    · exact use27 x _ one embed (nn 26)
    · exact use35 x _ one embed (nn 31)
    · exact use3 x _ one embed (nn 33)
    · exact use36 x _ one embed (nn 34)
    · exact use28 x _ one embed (nn 39)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use29 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use37 x _ one embed (common bRow13 (by simp [bRows]))
    · exact use30 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use38 x _ one embed (common bRow28 (by simp [bRows]))
    · exact use39 x _ one embed (common bRow31 (by simp [bRows]))
    · exact use18 x _ one embed (common bRow59 (by simp [bRows]))
    · exact use32 x _ one embed (common bRow62 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact use40 x _ one embed (branch edge6 (by simp [edges]))
    · exact use41 x _ one embed (branch edge7 (by simp [edges]))
    · exact use42 x _ one embed (branch edge8 (by simp [edges]))
  · apply dead3
    intro i hi
    change i < 16 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 4)
    · exact use26 x _ one embed (nn 20)
    · exact use27 x _ one embed (nn 26)
    · exact use28 x _ one embed (nn 39)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use29 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use30 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use31 x _ one embed (common bRow33 (by simp [bRows]))
    · exact use32 x _ one embed (common bRow62 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact use33 x _ one embed (branch edge2 (by simp [edges]))
    · exact use34 x _ one embed (branch edge3 (by simp [edges]))
  · apply dead2
    intro i hi
    change i < 13 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 4)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use21 x _ one embed (common bRow1 (by simp [bRows]))
    · exact use22 x _ one embed (common bRow42 (by simp [bRows]))
    · exact use23 x _ one embed (common bRow48 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use18 x _ one embed (common bRow59 (by simp [bRows]))
    · exact use24 x _ one embed (common bRow69 (by simp [bRows]))
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact use25 x _ one embed (branch edge1 (by simp [edges]))
  · apply dead0
    intro i hi
    change i < 17 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 4)
    · exact use1 x _ one embed (nn 28)
    · exact use2 x _ one embed (nn 32)
    · exact use3 x _ one embed (nn 33)
    · exact use4 x _ one embed (nn 44)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use6 x _ one embed (common bRow2 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow32 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow58 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact use16 x _ one embed (branch edge0 (by simp [edges]))
  · apply dead0
    intro i hi
    change i < 17 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 4)
    · exact use1 x _ one embed (nn 28)
    · exact use2 x _ one embed (nn 32)
    · exact use3 x _ one embed (nn 33)
    · exact use4 x _ one embed (nn 44)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use6 x _ one embed (common bRow2 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow32 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow58 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact use16 x _ one embed (branch edge0 (by simp [edges]))
  · apply dead0
    intro i hi
    change i < 17 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 4)
    · exact use1 x _ one embed (nn 28)
    · exact use2 x _ one embed (nn 32)
    · exact use3 x _ one embed (nn 33)
    · exact use4 x _ one embed (nn 44)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use6 x _ one embed (common bRow2 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow32 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow58 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact use16 x _ one embed (branch edge0 (by simp [edges]))
end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM0Geom
