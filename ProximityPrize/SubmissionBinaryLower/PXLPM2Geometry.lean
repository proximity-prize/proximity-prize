import ProximityPrize.SubmissionBinaryLower.PXLFullB
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM2Geom
open B6407IntFarkas B6401Params B6407Table4Common B6407Table4K BetaKernel.Table BetaKernel.Table.PXLFullB
set_option maxHeartbeats 3000000
set_option maxRecDepth 6100
def r0 : BetaKernel6410.Row := (⟨[(728, -1)], false⟩ : BetaKernel6410.Row)
private theorem use0 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 1) : (r0).Holds x := by
  have c1 : x 728 = p 1 := embed 1
  norm_num [r0, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1] <;>
  linarith only [h0]
def r1 : BetaKernel6410.Row := (⟨[(731, -1)], false⟩ : BetaKernel6410.Row)
private theorem use1 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 4) : (r1).Holds x := by
  have c4 : x 731 = p 4 := embed 4
  norm_num [r1, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c4] <;>
  linarith only [h0]
def r2 : BetaKernel6410.Row := (⟨[(755, -1)], false⟩ : BetaKernel6410.Row)
private theorem use2 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 28) : (r2).Holds x := by
  have c28 : x 755 = p 28 := embed 28
  norm_num [r2, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c28] <;>
  linarith only [h0]
def r3 : BetaKernel6410.Row := (⟨[(759, -1)], false⟩ : BetaKernel6410.Row)
private theorem use3 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 32) : (r3).Holds x := by
  have c32 : x 759 = p 32 := embed 32
  norm_num [r3, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c32] <;>
  linarith only [h0]
def r4 : BetaKernel6410.Row := (⟨[(760, -1)], false⟩ : BetaKernel6410.Row)
private theorem use4 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 33) : (r4).Holds x := by
  have c33 : x 760 = p 33 := embed 33
  norm_num [r4, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c33] <;>
  linarith only [h0]
def r5 : BetaKernel6410.Row := (⟨[(771, -1)], false⟩ : BetaKernel6410.Row)
private theorem use5 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 44) : (r5).Holds x := by
  have c44 : x 771 = p 44 := embed 44
  norm_num [r5, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c44] <;>
  linarith only [h0]
def r6 : BetaKernel6410.Row := (⟨[(0, 1), (727, -1), (728, -1), (729, -1), (730, -1)], false⟩ : BetaKernel6410.Row)
private theorem use6 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow0) : (r6).Holds x := by
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [bRow0, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r6, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3] <;>
  linarith only [h0]
def r7 : BetaKernel6410.Row := (⟨[(727, -1), (728, -1), (729, -1), (730, -1), (745, 1), (746, 1), (747, 1), (755, 1)], false⟩ : BetaKernel6410.Row)
private theorem use7 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow2) : (r7).Holds x := by
  have c28 : x 755 = p 28 := embed 28
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c18 : x 745 = p 18 := embed 18
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [bRow2, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r7, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c18, c19, c20, c28] <;>
  linarith only [h0]
def r8 : BetaKernel6410.Row := (⟨[(728, -1), (745, 1)], false⟩ : BetaKernel6410.Row)
private theorem use8 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow5) : (r8).Holds x := by
  have c18 : x 745 = p 18 := embed 18
  have c1 : x 728 = p 1 := embed 1
  norm_num [bRow5, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r8, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c18] <;>
  linarith only [h0]
def r9 : BetaKernel6410.Row := (⟨[(745, -1), (761, -1), (762, 1)], false⟩ : BetaKernel6410.Row)
private theorem use9 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow32) : (r9).Holds x := by
  have c35 : x 762 = p 35 := embed 35
  have c34 : x 761 = p 34 := embed 34
  have c18 : x 745 = p 18 := embed 18
  norm_num [bRow32, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r9, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c18, c34, c35] <;>
  linarith only [h0]
def r10 : BetaKernel6410.Row := (⟨[(0, 2621425), (738, 1048576), (775, -524288)], false⟩ : BetaKernel6410.Row)
private theorem use10 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow57) : (r10).Holds x := by
  have c48 : x 775 = p 48 := embed 48
  have c11 : x 738 = p 11 := embed 11
  norm_num [bRow57, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r10, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c11, c48] <;>
  linarith only [h0]
def r11 : BetaKernel6410.Row := (⟨[(737, 2), (739, -1), (740, -2), (746, 3), (747, 3), (761, -3), (762, 1), (763, 1)], false⟩ : BetaKernel6410.Row)
private theorem use11 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow58) : (r11).Holds x := by
  have c36 : x 763 = p 36 := embed 36
  have c35 : x 762 = p 35 := embed 35
  have c34 : x 761 = p 34 := embed 34
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c13 : x 740 = p 13 := embed 13
  have c12 : x 739 = p 12 := embed 12
  have c10 : x 737 = p 10 := embed 10
  norm_num [bRow58, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r11, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c10, c12, c13, c19, c20, c34, c35, c36] <;>
  linarith only [h0]
def r12 : BetaKernel6410.Row := (⟨[(0, -15), (728, 1048576), (729, 2097152), (730, 4194304), (731, 2097152), (740, -1048576), (743, -1048576), (745, -1048576), (746, -1048576), (747, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use12 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow73) : (r12).Holds x := by
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c18 : x 745 = p 18 := embed 18
  have c16 : x 743 = p 16 := embed 16
  have c13 : x 740 = p 13 := embed 13
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  norm_num [bRow73, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r12, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c2, c3, c4, c13, c16, c18, c19, c20] <;>
  linarith only [h0]
def r13 : BetaKernel6410.Row := (⟨[(716, -1), (727, 2097152)], true⟩ : BetaKernel6410.Row)
def r14 : BetaKernel6410.Row := (⟨[(717, -1), (730, 2097152)], true⟩ : BetaKernel6410.Row)
def r15 : BetaKernel6410.Row := (⟨[(0, -5242874), (1, -1), (775, 1048575)], true⟩ : BetaKernel6410.Row)
def r16 : BetaKernel6410.Row := (⟨[(0, -15), (727, -2097152), (728, -2097152), (730, 2097152), (731, 6291456), (736, 2097152), (738, -2097152), (744, -4194304), (745, 2097152), (759, 4194304), (760, 5242880), (761, 4194304), (762, -2097152), (763, -1048576), (771, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use16 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge0) : (r16).Holds x := by
  have c44 : x 771 = p 44 := embed 44
  have c36 : x 763 = p 36 := embed 36
  have c35 : x 762 = p 35 := embed 35
  have c34 : x 761 = p 34 := embed 34
  have c33 : x 760 = p 33 := embed 33
  have c32 : x 759 = p 32 := embed 32
  have c18 : x 745 = p 18 := embed 18
  have c17 : x 744 = p 17 := embed 17
  have c11 : x 738 = p 11 := embed 11
  have c9 : x 736 = p 9 := embed 9
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [edge0, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r16, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c3, c4, c9, c11, c17, c18, c32, c33, c34, c35, c36, c44] <;>
  linarith only [h0]
def extra0 : Array BetaKernel6410.Row := #[r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16]
def r17 : BetaKernel6410.Row := (⟨[(727, -1), (728, -1), (729, -1), (730, -1), (746, 1), (747, 1), (753, -1), (764, 1)], false⟩ : BetaKernel6410.Row)
private theorem use17 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow1) : (r17).Holds x := by
  have c37 : x 764 = p 37 := embed 37
  have c26 : x 753 = p 26 := embed 26
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [bRow1, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r17, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c19, c20, c26, c37] <;>
  linarith only [h0]
def r18 : BetaKernel6410.Row := (⟨[(752, -1), (753, 1)], false⟩ : BetaKernel6410.Row)
private theorem use18 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow42) : (r18).Holds x := by
  have c26 : x 753 = p 26 := embed 26
  have c25 : x 752 = p 25 := embed 25
  norm_num [bRow42, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r18, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c25, c26] <;>
  linarith only [h0]
def r19 : BetaKernel6410.Row := (⟨[(0, -28), (775, 5)], false⟩ : BetaKernel6410.Row)
private theorem use19 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow48) : (r19).Holds x := by
  have c48 : x 775 = p 48 := embed 48
  norm_num [bRow48, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r19, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c48] <;>
  linarith only [h0]
def r20 : BetaKernel6410.Row := (⟨[(737, 2), (739, -1), (746, 1), (747, 1), (753, -1), (757, 1)], false⟩ : BetaKernel6410.Row)
private theorem use20 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow59) : (r20).Holds x := by
  have c30 : x 757 = p 30 := embed 30
  have c26 : x 753 = p 26 := embed 26
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c12 : x 739 = p 12 := embed 12
  have c10 : x 737 = p 10 := embed 10
  norm_num [bRow59, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r20, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c10, c12, c19, c20, c26, c30] <;>
  linarith only [h0]
def r21 : BetaKernel6410.Row := (⟨[(729, 1), (730, 2), (731, 1), (737, -1), (746, -1), (747, -1), (752, 1)], false⟩ : BetaKernel6410.Row)
private theorem use21 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow69) : (r21).Holds x := by
  have c25 : x 752 = p 25 := embed 25
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c10 : x 737 = p 10 := embed 10
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  norm_num [bRow69, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r21, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c2, c3, c4, c10, c19, c20, c25] <;>
  linarith only [h0]
def r22 : BetaKernel6410.Row := (⟨[(0, 1048561), (738, -1048576), (757, -1048576), (764, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use22 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge1) : (r22).Holds x := by
  have c37 : x 764 = p 37 := embed 37
  have c30 : x 757 = p 30 := embed 30
  have c11 : x 738 = p 11 := embed 11
  norm_num [edge1, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r22, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c11, c30, c37] <;>
  linarith only [h0]
def extra1 : Array BetaKernel6410.Row := #[r1,r6,r17,r18,r19,r10,r20,r21,r13,r14,r15,r22]
def r23 : BetaKernel6410.Row := (⟨[(747, -1)], false⟩ : BetaKernel6410.Row)
private theorem use23 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 20) : (r23).Holds x := by
  have c20 : x 747 = p 20 := embed 20
  norm_num [r23, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c20] <;>
  linarith only [h0]
def r24 : BetaKernel6410.Row := (⟨[(753, -1)], false⟩ : BetaKernel6410.Row)
private theorem use24 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 26) : (r24).Holds x := by
  have c26 : x 753 = p 26 := embed 26
  norm_num [r24, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c26] <;>
  linarith only [h0]
def r25 : BetaKernel6410.Row := (⟨[(766, -1)], false⟩ : BetaKernel6410.Row)
private theorem use25 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 39) : (r25).Holds x := by
  have c39 : x 766 = p 39 := embed 39
  norm_num [r25, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c39] <;>
  linarith only [h0]
def r26 : BetaKernel6410.Row := (⟨[(729, -1), (746, 1)], false⟩ : BetaKernel6410.Row)
private theorem use26 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow9) : (r26).Holds x := by
  have c19 : x 746 = p 19 := embed 19
  have c2 : x 729 = p 2 := embed 2
  norm_num [bRow9, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r26, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c2, c19] <;>
  linarith only [h0]
def r27 : BetaKernel6410.Row := (⟨[(740, -1), (746, 1), (747, 1), (753, 1), (754, -1), (756, 1)], false⟩ : BetaKernel6410.Row)
private theorem use27 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow26) : (r27).Holds x := by
  have c29 : x 756 = p 29 := embed 29
  have c27 : x 754 = p 27 := embed 27
  have c26 : x 753 = p 26 := embed 26
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c13 : x 740 = p 13 := embed 13
  norm_num [bRow26, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r27, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c13, c19, c20, c26, c27, c29] <;>
  linarith only [h0]
def r28 : BetaKernel6410.Row := (⟨[(745, -1), (759, 1)], false⟩ : BetaKernel6410.Row)
private theorem use28 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow33) : (r28).Holds x := by
  have c32 : x 759 = p 32 := embed 32
  have c18 : x 745 = p 18 := embed 18
  norm_num [bRow33, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r28, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c18, c32] <;>
  linarith only [h0]
def r29 : BetaKernel6410.Row := (⟨[(0, -15), (736, 2621440), (737, 1048576), (738, -524288), (739, -524288), (743, 1048576), (744, -2097152)], false⟩ : BetaKernel6410.Row)
private theorem use29 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow62) : (r29).Holds x := by
  have c17 : x 744 = p 17 := embed 17
  have c16 : x 743 = p 16 := embed 16
  have c12 : x 739 = p 12 := embed 12
  have c11 : x 738 = p 11 := embed 11
  have c10 : x 737 = p 10 := embed 10
  have c9 : x 736 = p 9 := embed 9
  norm_num [bRow62, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r29, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c9, c10, c11, c12, c16, c17] <;>
  linarith only [h0]
def r30 : BetaKernel6410.Row := (⟨[(0, 3145713), (727, -4194304), (728, -4194304), (729, 4194304), (730, 4194304), (731, 4194304), (736, -5242880), (738, 2097152), (740, -2097152), (743, -6291456), (745, 4194304), (746, -4194304), (753, -4194304), (754, 4194304), (756, -4194304), (766, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use30 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge6) : (r30).Holds x := by
  have c39 : x 766 = p 39 := embed 39
  have c29 : x 756 = p 29 := embed 29
  have c27 : x 754 = p 27 := embed 27
  have c26 : x 753 = p 26 := embed 26
  have c19 : x 746 = p 19 := embed 19
  have c18 : x 745 = p 18 := embed 18
  have c16 : x 743 = p 16 := embed 16
  have c13 : x 740 = p 13 := embed 13
  have c11 : x 738 = p 11 := embed 11
  have c9 : x 736 = p 9 := embed 9
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [edge6, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r30, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c9, c11, c13, c16, c18, c19, c26, c27, c29, c39] <;>
  linarith only [h0]
def r31 : BetaKernel6410.Row := (⟨[(0, -15), (728, 1048576), (743, -1048576), (754, 1048576), (756, -1048576), (759, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use31 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge3) : (r31).Holds x := by
  have c32 : x 759 = p 32 := embed 32
  have c29 : x 756 = p 29 := embed 29
  have c27 : x 754 = p 27 := embed 27
  have c16 : x 743 = p 16 := embed 16
  have c1 : x 728 = p 1 := embed 1
  norm_num [edge3, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r31, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c16, c27, c29, c32] <;>
  linarith only [h0]
def extra2 : Array BetaKernel6410.Row := #[r0,r1,r23,r24,r25,r6,r26,r27,r28,r29,r12,r13,r14,r15,r30,r31]
def r32 : BetaKernel6410.Row := (⟨[(0, 4194289), (727, -4194304), (728, -4194304), (729, 4194304), (730, 4194304), (731, 4194304), (737, 2097152), (738, 1048576), (739, -1048576), (740, -2097152), (743, -4194304), (744, -4194304), (745, 4194304), (746, -4194304), (753, -4194304), (754, 4194304), (756, -4194304), (766, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use32 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge2) : (r32).Holds x := by
  have c39 : x 766 = p 39 := embed 39
  have c29 : x 756 = p 29 := embed 29
  have c27 : x 754 = p 27 := embed 27
  have c26 : x 753 = p 26 := embed 26
  have c19 : x 746 = p 19 := embed 19
  have c18 : x 745 = p 18 := embed 18
  have c17 : x 744 = p 17 := embed 17
  have c16 : x 743 = p 16 := embed 16
  have c13 : x 740 = p 13 := embed 13
  have c12 : x 739 = p 12 := embed 12
  have c11 : x 738 = p 11 := embed 11
  have c10 : x 737 = p 10 := embed 10
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [edge2, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r32, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c10, c11, c12, c13, c16, c17, c18, c19, c26, c27, c29, c39] <;>
  linarith only [h0]
def extra3 : Array BetaKernel6410.Row := #[r0,r1,r23,r24,r25,r6,r26,r27,r28,r29,r12,r13,r14,r15,r32,r31]
def r33 : BetaKernel6410.Row := (⟨[(744, -1)], false⟩ : BetaKernel6410.Row)
private theorem use33 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 17) : (r33).Holds x := by
  have c17 : x 744 = p 17 := embed 17
  norm_num [r33, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c17] <;>
  linarith only [h0]
def r34 : BetaKernel6410.Row := (⟨[(756, -1)], false⟩ : BetaKernel6410.Row)
private theorem use34 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 29) : (r34).Holds x := by
  have c29 : x 756 = p 29 := embed 29
  norm_num [r34, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c29] <;>
  linarith only [h0]
def r35 : BetaKernel6410.Row := (⟨[(761, -1)], false⟩ : BetaKernel6410.Row)
private theorem use35 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 34) : (r35).Holds x := by
  have c34 : x 761 = p 34 := embed 34
  norm_num [r35, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c34] <;>
  linarith only [h0]
def r36 : BetaKernel6410.Row := (⟨[(764, -1)], false⟩ : BetaKernel6410.Row)
private theorem use36 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : 0 ≤ p 37) : (r36).Holds x := by
  have c37 : x 764 = p 37 := embed 37
  norm_num [r36, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c37] <;>
  linarith only [h0]
def r37 : BetaKernel6410.Row := (⟨[(744, -1), (758, 1), (759, 1), (760, 1), (761, 1)], false⟩ : BetaKernel6410.Row)
private theorem use37 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p bRow31) : (r37).Holds x := by
  have c34 : x 761 = p 34 := embed 34
  have c33 : x 760 = p 33 := embed 33
  have c32 : x 759 = p 32 := embed 32
  have c31 : x 758 = p 31 := embed 31
  have c17 : x 744 = p 17 := embed 17
  norm_num [bRow31, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r37, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c17, c31, c32, c33, c34] <;>
  linarith only [h0]
def r38 : BetaKernel6410.Row := (⟨[(736, 5), (738, -1), (743, 2), (744, -4), (757, -1), (764, 1)], true⟩ : BetaKernel6410.Row)
private theorem use38 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge4) (h1 : RowSatLe p edge5) : (r38).Holds x := by
  have c37 : x 764 = p 37 := embed 37
  have c30 : x 757 = p 30 := embed 30
  have c17 : x 744 = p 17 := embed 17
  have c16 : x 743 = p 16 := embed 16
  have c11 : x 738 = p 11 := embed 11
  have c9 : x 736 = p 9 := embed 9
  norm_num [edge4, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [edge5, RowSatLe, evalRow, BASE_DEN, N] at h1
  norm_num [r38, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c9, c11, c16, c17, c30, c37] <;>
  linarith only [h0, h1]
def r39 : BetaKernel6410.Row := (⟨[(0, -15), (728, 1048576), (729, 2097152), (730, 4194304), (731, 2097152), (740, -1048576), (743, -1048576), (746, -1048576), (747, -1048576), (759, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use39 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge7) : (r39).Holds x := by
  have c32 : x 759 = p 32 := embed 32
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c16 : x 743 = p 16 := embed 16
  have c13 : x 740 = p 13 := embed 13
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  norm_num [edge7, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r39, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c2, c3, c4, c13, c16, c19, c20, c32] <;>
  linarith only [h0]
def r40 : BetaKernel6410.Row := (⟨[(0, -15), (727, -1048576), (728, -1048576), (729, 5767168), (730, 5767168), (731, 2097152), (738, 1048576), (743, -3145728), (744, -524288), (745, 1048576), (746, -5767168), (747, -3670016), (753, -2097152), (754, 5242880), (756, -5767168), (757, -1048576), (758, -2621440), (761, -2621440), (766, 5767168)], false⟩ : BetaKernel6410.Row)
private theorem use40 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge8) : (r40).Holds x := by
  have c39 : x 766 = p 39 := embed 39
  have c34 : x 761 = p 34 := embed 34
  have c31 : x 758 = p 31 := embed 31
  have c30 : x 757 = p 30 := embed 30
  have c29 : x 756 = p 29 := embed 29
  have c27 : x 754 = p 27 := embed 27
  have c26 : x 753 = p 26 := embed 26
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c18 : x 745 = p 18 := embed 18
  have c17 : x 744 = p 17 := embed 17
  have c16 : x 743 = p 16 := embed 16
  have c11 : x 738 = p 11 := embed 11
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [edge8, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r40, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c11, c16, c17, c18, c19, c20, c26, c27, c29, c30, c31, c34, c39] <;>
  linarith only [h0]
def r41 : BetaKernel6410.Row := (⟨[(0, -15), (727, -1048576), (728, -1048576), (729, 4194304), (730, 4194304), (731, 5242880), (738, 1048576), (743, -4718592), (744, -1048576), (745, 1048576), (746, -4194304), (747, 1048576), (753, -3670016), (754, 6815744), (756, -5242880), (757, -1048576), (761, 2621440), (766, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use41 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = p i) (h0 : RowSatLe p edge9) : (r41).Holds x := by
  have c39 : x 766 = p 39 := embed 39
  have c34 : x 761 = p 34 := embed 34
  have c30 : x 757 = p 30 := embed 30
  have c29 : x 756 = p 29 := embed 29
  have c27 : x 754 = p 27 := embed 27
  have c26 : x 753 = p 26 := embed 26
  have c20 : x 747 = p 20 := embed 20
  have c19 : x 746 = p 19 := embed 19
  have c18 : x 745 = p 18 := embed 18
  have c17 : x 744 = p 17 := embed 17
  have c16 : x 743 = p 16 := embed 16
  have c11 : x 738 = p 11 := embed 11
  have c4 : x 731 = p 4 := embed 4
  have c3 : x 730 = p 3 := embed 3
  have c2 : x 729 = p 2 := embed 2
  have c1 : x 728 = p 1 := embed 1
  have c0 : x 727 = p 0 := embed 0
  norm_num [edge9, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r41, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c11, c16, c17, c18, c19, c20, c26, c27, c29, c30, c34, c39] <;>
  linarith only [h0]
def extra4 : Array BetaKernel6410.Row := #[r0,r1,r33,r24,r34,r4,r35,r36,r25,r6,r8,r26,r27,r37,r20,r12,r13,r14,r15,r38,r39,r40,r41]
theorem impossible {D : KerD45Data} {S : KerD45Syzygy D} (kd : KerD45KData S) (w : Window D)
    (x : ℕ → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (727 + i.val) = pointB S kd i)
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
  · apply dead4
    intro i hi
    change i < 23 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use33 x _ one embed (nn 17)
    · exact use24 x _ one embed (nn 26)
    · exact use34 x _ one embed (nn 29)
    · exact use4 x _ one embed (nn 33)
    · exact use35 x _ one embed (nn 34)
    · exact use36 x _ one embed (nn 37)
    · exact use25 x _ one embed (nn 39)
    · exact use6 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use26 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use27 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use37 x _ one embed (common bRow31 (by simp [bRows]))
    · exact use20 x _ one embed (common bRow59 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use38 x _ one embed (branch edge4 (by simp [edges])) (branch edge5 (by simp [edges]))
    · exact use39 x _ one embed (branch edge7 (by simp [edges]))
    · exact use40 x _ one embed (branch edge8 (by simp [edges]))
    · exact use41 x _ one embed (branch edge9 (by simp [edges]))
  · apply dead2
    intro i hi
    change i < 16 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use23 x _ one embed (nn 20)
    · exact use24 x _ one embed (nn 26)
    · exact use25 x _ one embed (nn 39)
    · exact use6 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use26 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use27 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use28 x _ one embed (common bRow33 (by simp [bRows]))
    · exact use29 x _ one embed (common bRow62 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use30 x _ one embed (branch edge6 (by simp [edges]))
    · exact use31 x _ one embed (branch edge3 (by simp [edges]))
  · apply dead3
    intro i hi
    change i < 16 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use23 x _ one embed (nn 20)
    · exact use24 x _ one embed (nn 26)
    · exact use25 x _ one embed (nn 39)
    · exact use6 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use26 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use27 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use28 x _ one embed (common bRow33 (by simp [bRows]))
    · exact use29 x _ one embed (common bRow62 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use32 x _ one embed (branch edge2 (by simp [edges]))
    · exact use31 x _ one embed (branch edge3 (by simp [edges]))
  · apply dead1
    intro i hi
    change i < 12 at hi
    interval_cases i
    · exact use1 x _ one embed (nn 4)
    · exact use6 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use17 x _ one embed (common bRow1 (by simp [bRows]))
    · exact use18 x _ one embed (common bRow42 (by simp [bRows]))
    · exact use19 x _ one embed (common bRow48 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use20 x _ one embed (common bRow59 (by simp [bRows]))
    · exact use21 x _ one embed (common bRow69 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use22 x _ one embed (branch edge1 (by simp [edges]))
  · apply dead0
    intro i hi
    change i < 17 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use2 x _ one embed (nn 28)
    · exact use3 x _ one embed (nn 32)
    · exact use4 x _ one embed (nn 33)
    · exact use5 x _ one embed (nn 44)
    · exact use6 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow2 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow32 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow58 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use16 x _ one embed (branch edge0 (by simp [edges]))
  · apply dead0
    intro i hi
    change i < 17 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use2 x _ one embed (nn 28)
    · exact use3 x _ one embed (nn 32)
    · exact use4 x _ one embed (nn 33)
    · exact use5 x _ one embed (nn 44)
    · exact use6 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow2 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow32 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow58 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use16 x _ one embed (branch edge0 (by simp [edges]))
  · apply dead0
    intro i hi
    change i < 17 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use2 x _ one embed (nn 28)
    · exact use3 x _ one embed (nn 32)
    · exact use4 x _ one embed (nn 33)
    · exact use5 x _ one embed (nn 44)
    · exact use6 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow2 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow32 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow58 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use16 x _ one embed (branch edge0 (by simp [edges]))
end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM2Geom
