import ProximityPrize.SubmissionBinaryLower.PXLFullB
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM3Geom
open B6407IntFarkas B6401Params B6407Table4Common B6407Table4K BetaKernel.Table BetaKernel.Table.PXLFullB
set_option maxHeartbeats 3000000
set_option maxRecDepth 6100
def r0 : BetaKernel6410.Row := (⟨[(864, -1)], false⟩ : BetaKernel6410.Row)
private theorem use0 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 1) : (r0).Holds x := by
  have c1 : x 864 = p 1 := embed 1
  norm_num [r0, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1] <;>
  linarith only [h0]
def r1 : BetaKernel6410.Row := (⟨[(867, -1)], false⟩ : BetaKernel6410.Row)
private theorem use1 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 4) : (r1).Holds x := by
  have c4 : x 867 = p 4 := embed 4
  norm_num [r1, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c4] <;>
  linarith only [h0]
def r2 : BetaKernel6410.Row := (⟨[(895, -1)], false⟩ : BetaKernel6410.Row)
private theorem use2 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 32) : (r2).Holds x := by
  have c32 : x 895 = p 32 := embed 32
  norm_num [r2, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c32] <;>
  linarith only [h0]
def r3 : BetaKernel6410.Row := (⟨[(896, -1)], false⟩ : BetaKernel6410.Row)
private theorem use3 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 33) : (r3).Holds x := by
  have c33 : x 896 = p 33 := embed 33
  norm_num [r3, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c33] <;>
  linarith only [h0]
def r4 : BetaKernel6410.Row := (⟨[(907, -1)], false⟩ : BetaKernel6410.Row)
private theorem use4 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 44) : (r4).Holds x := by
  have c44 : x 907 = p 44 := embed 44
  norm_num [r4, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c44] <;>
  linarith only [h0]
def r5 : BetaKernel6410.Row := (⟨[(0, 1), (863, -1), (864, -1), (865, -1), (866, -1)], false⟩ : BetaKernel6410.Row)
private theorem use5 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow0) : (r5).Holds x := by
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  have c0 : x 863 = p 0 := embed 0
  norm_num [bRow0, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r5, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3] <;>
  linarith only [h0]
def r6 : BetaKernel6410.Row := (⟨[(864, -1), (881, 1)], false⟩ : BetaKernel6410.Row)
private theorem use6 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow5) : (r6).Holds x := by
  have c18 : x 881 = p 18 := embed 18
  have c1 : x 864 = p 1 := embed 1
  norm_num [bRow5, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r6, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c18] <;>
  linarith only [h0]
def r7 : BetaKernel6410.Row := (⟨[(865, -1), (882, 1)], false⟩ : BetaKernel6410.Row)
private theorem use7 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow9) : (r7).Holds x := by
  have c19 : x 882 = p 19 := embed 19
  have c2 : x 865 = p 2 := embed 2
  norm_num [bRow9, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r7, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c2, c19] <;>
  linarith only [h0]
def r8 : BetaKernel6410.Row := (⟨[(866, -1), (883, 1)], false⟩ : BetaKernel6410.Row)
private theorem use8 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow13) : (r8).Holds x := by
  have c20 : x 883 = p 20 := embed 20
  have c3 : x 866 = p 3 := embed 3
  norm_num [bRow13, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r8, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c3, c20] <;>
  linarith only [h0]
def r9 : BetaKernel6410.Row := (⟨[(881, -1), (897, -1), (898, 1)], false⟩ : BetaKernel6410.Row)
private theorem use9 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow32) : (r9).Holds x := by
  have c35 : x 898 = p 35 := embed 35
  have c34 : x 897 = p 34 := embed 34
  have c18 : x 881 = p 18 := embed 18
  norm_num [bRow32, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r9, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c18, c34, c35] <;>
  linarith only [h0]
def r10 : BetaKernel6410.Row := (⟨[(0, 2621425), (874, 1048576), (911, -524288)], false⟩ : BetaKernel6410.Row)
private theorem use10 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow57) : (r10).Holds x := by
  have c48 : x 911 = p 48 := embed 48
  have c11 : x 874 = p 11 := embed 11
  norm_num [bRow57, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r10, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c11, c48] <;>
  linarith only [h0]
def r11 : BetaKernel6410.Row := (⟨[(873, 2), (875, -1), (876, -2), (882, 3), (883, 3), (897, -3), (898, 1), (899, 1)], false⟩ : BetaKernel6410.Row)
private theorem use11 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow58) : (r11).Holds x := by
  have c36 : x 899 = p 36 := embed 36
  have c35 : x 898 = p 35 := embed 35
  have c34 : x 897 = p 34 := embed 34
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c13 : x 876 = p 13 := embed 13
  have c12 : x 875 = p 12 := embed 12
  have c10 : x 873 = p 10 := embed 10
  norm_num [bRow58, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r11, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c10, c12, c13, c19, c20, c34, c35, c36] <;>
  linarith only [h0]
def r12 : BetaKernel6410.Row := (⟨[(0, -15), (864, 1048576), (865, 2097152), (866, 4194304), (867, 2097152), (876, -1048576), (879, -1048576), (881, -1048576), (882, -1048576), (883, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use12 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow73) : (r12).Holds x := by
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c18 : x 881 = p 18 := embed 18
  have c16 : x 879 = p 16 := embed 16
  have c13 : x 876 = p 13 := embed 13
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  norm_num [bRow73, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r12, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c2, c3, c4, c13, c16, c18, c19, c20] <;>
  linarith only [h0]
def r13 : BetaKernel6410.Row := (⟨[(852, -1), (863, 2097152)], true⟩ : BetaKernel6410.Row)
def r14 : BetaKernel6410.Row := (⟨[(853, -1), (866, 2097152)], true⟩ : BetaKernel6410.Row)
def r15 : BetaKernel6410.Row := (⟨[(0, -5242874), (1, -1), (911, 1048575)], true⟩ : BetaKernel6410.Row)
def r16 : BetaKernel6410.Row := (⟨[(0, -15), (863, -2097152), (864, -2097152), (866, 2097152), (867, 6291456), (872, 2097152), (874, -2097152), (880, -4194304), (881, 2097152), (895, 4194304), (896, 5242880), (897, 4194304), (898, -2097152), (899, -1048576), (907, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use16 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge0) : (r16).Holds x := by
  have c44 : x 907 = p 44 := embed 44
  have c36 : x 899 = p 36 := embed 36
  have c35 : x 898 = p 35 := embed 35
  have c34 : x 897 = p 34 := embed 34
  have c33 : x 896 = p 33 := embed 33
  have c32 : x 895 = p 32 := embed 32
  have c18 : x 881 = p 18 := embed 18
  have c17 : x 880 = p 17 := embed 17
  have c11 : x 874 = p 11 := embed 11
  have c9 : x 872 = p 9 := embed 9
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c1 : x 864 = p 1 := embed 1
  have c0 : x 863 = p 0 := embed 0
  norm_num [edge0, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r16, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c3, c4, c9, c11, c17, c18, c32, c33, c34, c35, c36, c44] <;>
  linarith only [h0]
def extra0 : Array BetaKernel6410.Row := #[r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16]
def r17 : BetaKernel6410.Row := (⟨[(863, -1)], false⟩ : BetaKernel6410.Row)
private theorem use17 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 0) : (r17).Holds x := by
  have c0 : x 863 = p 0 := embed 0
  norm_num [r17, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0] <;>
  linarith only [h0]
def r18 : BetaKernel6410.Row := (⟨[(866, -1)], false⟩ : BetaKernel6410.Row)
private theorem use18 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 3) : (r18).Holds x := by
  have c3 : x 866 = p 3 := embed 3
  norm_num [r18, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c3] <;>
  linarith only [h0]
def r19 : BetaKernel6410.Row := (⟨[(863, -1), (864, -1), (865, -1), (866, -1), (882, 1), (883, 1), (889, -1), (900, 1)], false⟩ : BetaKernel6410.Row)
private theorem use19 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow1) : (r19).Holds x := by
  have c37 : x 900 = p 37 := embed 37
  have c26 : x 889 = p 26 := embed 26
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  have c0 : x 863 = p 0 := embed 0
  norm_num [bRow1, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r19, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c19, c20, c26, c37] <;>
  linarith only [h0]
def r20 : BetaKernel6410.Row := (⟨[(888, -1), (889, 1)], false⟩ : BetaKernel6410.Row)
private theorem use20 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow42) : (r20).Holds x := by
  have c26 : x 889 = p 26 := embed 26
  have c25 : x 888 = p 25 := embed 25
  norm_num [bRow42, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r20, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c25, c26] <;>
  linarith only [h0]
def r21 : BetaKernel6410.Row := (⟨[(0, -28), (911, 5)], false⟩ : BetaKernel6410.Row)
private theorem use21 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow48) : (r21).Holds x := by
  have c48 : x 911 = p 48 := embed 48
  norm_num [bRow48, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r21, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c48] <;>
  linarith only [h0]
def r22 : BetaKernel6410.Row := (⟨[(0, 1572849), (875, 1048576), (911, -524288)], false⟩ : BetaKernel6410.Row)
private theorem use22 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow56) : (r22).Holds x := by
  have c48 : x 911 = p 48 := embed 48
  have c12 : x 875 = p 12 := embed 12
  norm_num [bRow56, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r22, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c12, c48] <;>
  linarith only [h0]
def r23 : BetaKernel6410.Row := (⟨[(873, 2), (875, -1), (882, 1), (883, 1), (889, -1), (893, 1)], false⟩ : BetaKernel6410.Row)
private theorem use23 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow59) : (r23).Holds x := by
  have c30 : x 893 = p 30 := embed 30
  have c26 : x 889 = p 26 := embed 26
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c12 : x 875 = p 12 := embed 12
  have c10 : x 873 = p 10 := embed 10
  norm_num [bRow59, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r23, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c10, c12, c19, c20, c26, c30] <;>
  linarith only [h0]
def r24 : BetaKernel6410.Row := (⟨[(865, 1), (866, 2), (867, 1), (873, -1), (882, -1), (883, -1), (888, 1)], false⟩ : BetaKernel6410.Row)
private theorem use24 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow69) : (r24).Holds x := by
  have c25 : x 888 = p 25 := embed 25
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c10 : x 873 = p 10 := embed 10
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  norm_num [bRow69, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r24, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c2, c3, c4, c10, c19, c20, c25] <;>
  linarith only [h0]
def r25 : BetaKernel6410.Row := (⟨[(0, 1048561), (874, -1048576), (893, -1048576), (900, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use25 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge1) : (r25).Holds x := by
  have c37 : x 900 = p 37 := embed 37
  have c30 : x 893 = p 30 := embed 30
  have c11 : x 874 = p 11 := embed 11
  norm_num [edge1, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r25, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c11, c30, c37] <;>
  linarith only [h0]
def extra1 : Array BetaKernel6410.Row := #[r17,r18,r1,r5,r19,r20,r21,r22,r10,r23,r24,r13,r14,r25]
def r26 : BetaKernel6410.Row := (⟨[(902, -1)], false⟩ : BetaKernel6410.Row)
private theorem use26 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 39) : (r26).Holds x := by
  have c39 : x 902 = p 39 := embed 39
  norm_num [r26, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c39] <;>
  linarith only [h0]
def r27 : BetaKernel6410.Row := (⟨[(876, -1), (882, 1), (883, 1), (889, 1), (890, -1), (892, 1)], false⟩ : BetaKernel6410.Row)
private theorem use27 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow26) : (r27).Holds x := by
  have c29 : x 892 = p 29 := embed 29
  have c27 : x 890 = p 27 := embed 27
  have c26 : x 889 = p 26 := embed 26
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c13 : x 876 = p 13 := embed 13
  norm_num [bRow26, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r27, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c13, c19, c20, c26, c27, c29] <;>
  linarith only [h0]
def r28 : BetaKernel6410.Row := (⟨[(0, -15), (872, 2621440), (873, 1048576), (874, -524288), (875, -524288), (879, 1048576), (880, -2097152)], false⟩ : BetaKernel6410.Row)
private theorem use28 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow62) : (r28).Holds x := by
  have c17 : x 880 = p 17 := embed 17
  have c16 : x 879 = p 16 := embed 16
  have c12 : x 875 = p 12 := embed 12
  have c11 : x 874 = p 11 := embed 11
  have c10 : x 873 = p 10 := embed 10
  have c9 : x 872 = p 9 := embed 9
  norm_num [bRow62, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r28, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c9, c10, c11, c12, c16, c17] <;>
  linarith only [h0]
def r29 : BetaKernel6410.Row := (⟨[(0, 4194289), (863, -4194304), (864, -4194304), (865, 4194304), (866, 4194304), (867, 4194304), (873, 2097152), (874, 1048576), (875, -1048576), (876, -2097152), (879, -4194304), (880, -4194304), (881, 4194304), (882, -4194304), (889, -4194304), (890, 4194304), (892, -4194304), (902, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use29 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge2) : (r29).Holds x := by
  have c39 : x 902 = p 39 := embed 39
  have c29 : x 892 = p 29 := embed 29
  have c27 : x 890 = p 27 := embed 27
  have c26 : x 889 = p 26 := embed 26
  have c19 : x 882 = p 19 := embed 19
  have c18 : x 881 = p 18 := embed 18
  have c17 : x 880 = p 17 := embed 17
  have c16 : x 879 = p 16 := embed 16
  have c13 : x 876 = p 13 := embed 13
  have c12 : x 875 = p 12 := embed 12
  have c11 : x 874 = p 11 := embed 11
  have c10 : x 873 = p 10 := embed 10
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  have c0 : x 863 = p 0 := embed 0
  norm_num [edge2, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r29, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c10, c11, c12, c13, c16, c17, c18, c19, c26, c27, c29, c39] <;>
  linarith only [h0]
def extra2 : Array BetaKernel6410.Row := #[r17,r0,r1,r26,r5,r7,r27,r28,r12,r13,r14,r15,r29]
def r30 : BetaKernel6410.Row := (⟨[(0, 3145713), (863, -4194304), (864, -4194304), (865, 4194304), (866, 4194304), (867, 4194304), (872, -5242880), (874, 2097152), (876, -2097152), (879, -6291456), (881, 4194304), (882, -4194304), (889, -4194304), (890, 4194304), (892, -4194304), (902, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use30 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge6) : (r30).Holds x := by
  have c39 : x 902 = p 39 := embed 39
  have c29 : x 892 = p 29 := embed 29
  have c27 : x 890 = p 27 := embed 27
  have c26 : x 889 = p 26 := embed 26
  have c19 : x 882 = p 19 := embed 19
  have c18 : x 881 = p 18 := embed 18
  have c16 : x 879 = p 16 := embed 16
  have c13 : x 876 = p 13 := embed 13
  have c11 : x 874 = p 11 := embed 11
  have c9 : x 872 = p 9 := embed 9
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  have c0 : x 863 = p 0 := embed 0
  norm_num [edge6, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r30, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c9, c11, c13, c16, c18, c19, c26, c27, c29, c39] <;>
  linarith only [h0]
def extra3 : Array BetaKernel6410.Row := #[r17,r0,r1,r26,r5,r7,r27,r12,r13,r14,r15,r30]
def r31 : BetaKernel6410.Row := (⟨[(880, -1)], false⟩ : BetaKernel6410.Row)
private theorem use31 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 17) : (r31).Holds x := by
  have c17 : x 880 = p 17 := embed 17
  norm_num [r31, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c17] <;>
  linarith only [h0]
def r32 : BetaKernel6410.Row := (⟨[(889, -1)], false⟩ : BetaKernel6410.Row)
private theorem use32 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 26) : (r32).Holds x := by
  have c26 : x 889 = p 26 := embed 26
  norm_num [r32, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c26] <;>
  linarith only [h0]
def r33 : BetaKernel6410.Row := (⟨[(897, -1)], false⟩ : BetaKernel6410.Row)
private theorem use33 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 34) : (r33).Holds x := by
  have c34 : x 897 = p 34 := embed 34
  norm_num [r33, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c34] <;>
  linarith only [h0]
def r34 : BetaKernel6410.Row := (⟨[(900, -1)], false⟩ : BetaKernel6410.Row)
private theorem use34 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : 0 ≤ p 37) : (r34).Holds x := by
  have c37 : x 900 = p 37 := embed 37
  norm_num [r34, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c37] <;>
  linarith only [h0]
def r35 : BetaKernel6410.Row := (⟨[(880, -1), (894, 1), (895, 1), (896, 1), (897, 1)], false⟩ : BetaKernel6410.Row)
private theorem use35 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p bRow31) : (r35).Holds x := by
  have c34 : x 897 = p 34 := embed 34
  have c33 : x 896 = p 33 := embed 33
  have c32 : x 895 = p 32 := embed 32
  have c31 : x 894 = p 31 := embed 31
  have c17 : x 880 = p 17 := embed 17
  norm_num [bRow31, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r35, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c17, c31, c32, c33, c34] <;>
  linarith only [h0]
def r36 : BetaKernel6410.Row := (⟨[(872, 5), (874, -1), (879, 2), (880, -4), (893, -1), (900, 1)], true⟩ : BetaKernel6410.Row)
private theorem use36 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge4) (h1 : RowSatLe p edge5) : (r36).Holds x := by
  have c37 : x 900 = p 37 := embed 37
  have c30 : x 893 = p 30 := embed 30
  have c17 : x 880 = p 17 := embed 17
  have c16 : x 879 = p 16 := embed 16
  have c11 : x 874 = p 11 := embed 11
  have c9 : x 872 = p 9 := embed 9
  norm_num [edge4, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [edge5, RowSatLe, evalRow, BASE_DEN, N] at h1
  norm_num [r36, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c9, c11, c16, c17, c30, c37] <;>
  linarith only [h0, h1]
def r37 : BetaKernel6410.Row := (⟨[(0, -15), (864, 1048576), (865, 2097152), (866, 4194304), (867, 2097152), (876, -1048576), (879, -1048576), (882, -1048576), (883, -1048576), (895, -1048576)], false⟩ : BetaKernel6410.Row)
private theorem use37 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge7) : (r37).Holds x := by
  have c32 : x 895 = p 32 := embed 32
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c16 : x 879 = p 16 := embed 16
  have c13 : x 876 = p 13 := embed 13
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  norm_num [edge7, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r37, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c1, c2, c3, c4, c13, c16, c19, c20, c32] <;>
  linarith only [h0]
def r38 : BetaKernel6410.Row := (⟨[(0, -15), (863, -1048576), (864, -1048576), (865, 5767168), (866, 5767168), (867, 2097152), (874, 1048576), (879, -3145728), (880, -524288), (881, 1048576), (882, -5767168), (883, -3670016), (889, -2097152), (890, 5242880), (892, -5767168), (893, -1048576), (894, -2621440), (897, -2621440), (902, 5767168)], false⟩ : BetaKernel6410.Row)
private theorem use38 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge8) : (r38).Holds x := by
  have c39 : x 902 = p 39 := embed 39
  have c34 : x 897 = p 34 := embed 34
  have c31 : x 894 = p 31 := embed 31
  have c30 : x 893 = p 30 := embed 30
  have c29 : x 892 = p 29 := embed 29
  have c27 : x 890 = p 27 := embed 27
  have c26 : x 889 = p 26 := embed 26
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c18 : x 881 = p 18 := embed 18
  have c17 : x 880 = p 17 := embed 17
  have c16 : x 879 = p 16 := embed 16
  have c11 : x 874 = p 11 := embed 11
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  have c0 : x 863 = p 0 := embed 0
  norm_num [edge8, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r38, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c11, c16, c17, c18, c19, c20, c26, c27, c29, c30, c31, c34, c39] <;>
  linarith only [h0]
def r39 : BetaKernel6410.Row := (⟨[(0, -15), (863, -1048576), (864, -1048576), (865, 4194304), (866, 4194304), (867, 5242880), (874, 1048576), (879, -4718592), (880, -1048576), (881, 1048576), (882, -4194304), (883, 1048576), (889, -3670016), (890, 6815744), (892, -5242880), (893, -1048576), (897, 2621440), (902, 4194304)], false⟩ : BetaKernel6410.Row)
private theorem use39 (x : ℕ → ℚ) (p : Fin 49 → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = p i) (h0 : RowSatLe p edge9) : (r39).Holds x := by
  have c39 : x 902 = p 39 := embed 39
  have c34 : x 897 = p 34 := embed 34
  have c30 : x 893 = p 30 := embed 30
  have c29 : x 892 = p 29 := embed 29
  have c27 : x 890 = p 27 := embed 27
  have c26 : x 889 = p 26 := embed 26
  have c20 : x 883 = p 20 := embed 20
  have c19 : x 882 = p 19 := embed 19
  have c18 : x 881 = p 18 := embed 18
  have c17 : x 880 = p 17 := embed 17
  have c16 : x 879 = p 16 := embed 16
  have c11 : x 874 = p 11 := embed 11
  have c4 : x 867 = p 4 := embed 4
  have c3 : x 866 = p 3 := embed 3
  have c2 : x 865 = p 2 := embed 2
  have c1 : x 864 = p 1 := embed 1
  have c0 : x 863 = p 0 := embed 0
  norm_num [edge9, RowSatLe, evalRow, BASE_DEN, N] at h0
  norm_num [r39, BetaKernel6410.Row.Holds, BetaKernel6410.eval, one, c0, c1, c2, c3, c4, c11, c16, c17, c18, c19, c20, c26, c27, c29, c30, c34, c39] <;>
  linarith only [h0]
def extra4 : Array BetaKernel6410.Row := #[r17,r0,r1,r31,r32,r3,r33,r34,r26,r5,r19,r6,r7,r27,r35,r23,r12,r13,r14,r15,r36,r37,r38,r39]
theorem impossible {D : KerD45Data} {S : KerD45Syzygy D} (kd : KerD45KData S) (w : Window D)
    (x : ℕ → ℚ) (one : x 0 = 1) (embed : ∀ i : Fin 49, x (863 + i.val) = pointB S kd i)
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
    change i < 24 at hi
    interval_cases i
    · exact use17 x _ one embed (nn 0)
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use31 x _ one embed (nn 17)
    · exact use32 x _ one embed (nn 26)
    · exact use3 x _ one embed (nn 33)
    · exact use33 x _ one embed (nn 34)
    · exact use34 x _ one embed (nn 37)
    · exact use26 x _ one embed (nn 39)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use19 x _ one embed (common bRow1 (by simp [bRows]))
    · exact use6 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use27 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use35 x _ one embed (common bRow31 (by simp [bRows]))
    · exact use23 x _ one embed (common bRow59 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use36 x _ one embed (branch edge4 (by simp [edges])) (branch edge5 (by simp [edges]))
    · exact use37 x _ one embed (branch edge7 (by simp [edges]))
    · exact use38 x _ one embed (branch edge8 (by simp [edges]))
    · exact use39 x _ one embed (branch edge9 (by simp [edges]))
  · apply dead3
    intro i hi
    change i < 12 at hi
    interval_cases i
    · exact use17 x _ one embed (nn 0)
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use26 x _ one embed (nn 39)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use27 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use30 x _ one embed (branch edge6 (by simp [edges]))
  · apply dead2
    intro i hi
    change i < 13 at hi
    interval_cases i
    · exact use17 x _ one embed (nn 0)
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use26 x _ one embed (nn 39)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use27 x _ one embed (common bRow26 (by simp [bRows]))
    · exact use28 x _ one embed (common bRow62 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use29 x _ one embed (branch edge2 (by simp [edges]))
  · apply dead1
    intro i hi
    change i < 14 at hi
    interval_cases i
    · exact use17 x _ one embed (nn 0)
    · exact use18 x _ one embed (nn 3)
    · exact use1 x _ one embed (nn 4)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use19 x _ one embed (common bRow1 (by simp [bRows]))
    · exact use20 x _ one embed (common bRow42 (by simp [bRows]))
    · exact use21 x _ one embed (common bRow48 (by simp [bRows]))
    · exact use22 x _ one embed (common bRow56 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use23 x _ one embed (common bRow59 (by simp [bRows]))
    · exact use24 x _ one embed (common bRow69 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact use25 x _ one embed (branch edge1 (by simp [edges]))
  · apply dead0
    intro i hi
    change i < 17 at hi
    interval_cases i
    · exact use0 x _ one embed (nn 1)
    · exact use1 x _ one embed (nn 4)
    · exact use2 x _ one embed (nn 32)
    · exact use3 x _ one embed (nn 33)
    · exact use4 x _ one embed (nn 44)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use6 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow13 (by simp [bRows]))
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
    · exact use2 x _ one embed (nn 32)
    · exact use3 x _ one embed (nn 33)
    · exact use4 x _ one embed (nn 44)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use6 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow13 (by simp [bRows]))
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
    · exact use2 x _ one embed (nn 32)
    · exact use3 x _ one embed (nn 33)
    · exact use4 x _ one embed (nn 44)
    · exact use5 x _ one embed (common bRow0 (by simp [bRows]))
    · exact use6 x _ one embed (common bRow5 (by simp [bRows]))
    · exact use7 x _ one embed (common bRow9 (by simp [bRows]))
    · exact use8 x _ one embed (common bRow13 (by simp [bRows]))
    · exact use9 x _ one embed (common bRow32 (by simp [bRows]))
    · exact use10 x _ one embed (common bRow57 (by simp [bRows]))
    · exact use11 x _ one embed (common bRow58 (by simp [bRows]))
    · exact use12 x _ one embed (common bRow73 (by simp [bRows]))
    · exact s13
    · exact s14
    · exact s15
    · exact use16 x _ one embed (branch edge0 (by simp [edges]))
end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM3Geom
