import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Wide656
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
open scoped Classical BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem semanticWide657 (x : ℕ→ℚ) (one : x 0=1) (h : ((x 674) ≤ ((x 8) + (x 151) + (x 152) + (x 154) + (x 155) + (x 157) + (x 158) + (x 164) + (x 170) + (x 176) + (x 182) + (x 188) + (x 194) + (x 200) + (x 206) + (x 212) + (x 218) + (x 224) + (x 230) + (x 236) + (x 242) + (x 248) + (x 254) + (x 260) + (x 266) + (x 272) + (x 278)))) :
    positiveBeta1.Holds x 657 := by
  change r657.Holds x
  norm_num [r657,Row.Holds,Form.eval,one]
  linarith only [h]

theorem packedWide657 {v : Fin 4} (P : PackedInput v) (hm : v=1) (table : Fin 49→ℚ)
    (budget : P.scalar 674≤P.scalar 8+(packedEligibleHigh P:ℚ)) : positiveBeta1.Holds (packedPoint P hm table) 657 := by
  subst v
  apply semanticWide657 (packedPoint P rfl table) (Table.overlay_zero Table.positiveBeta1.tableSlot table (packedBase P rfl))
  change ((packedPoint P rfl table 674) ≤ ((packedPoint P rfl table 8) + (packedPoint P rfl table 151) + (packedPoint P rfl table 152) + (packedPoint P rfl table 154) + (packedPoint P rfl table 155) + (packedPoint P rfl table 157) + (packedPoint P rfl table 158) + (packedPoint P rfl table 164) + (packedPoint P rfl table 170) + (packedPoint P rfl table 176) + (packedPoint P rfl table 182) + (packedPoint P rfl table 188) + (packedPoint P rfl table 194) + (packedPoint P rfl table 200) + (packedPoint P rfl table 206) + (packedPoint P rfl table 212) + (packedPoint P rfl table 218) + (packedPoint P rfl table 224) + (packedPoint P rfl table 230) + (packedPoint P rfl table 236) + (packedPoint P rfl table 242) + (packedPoint P rfl table 248) + (packedPoint P rfl table 254) + (packedPoint P rfl table 260) + (packedPoint P rfl table 266) + (packedPoint P rfl table 272) + (packedPoint P rfl table 278)))
  have at151 : packedPoint P rfl table 151=(P.nodeColumn .H ⟨18,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=151 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (151:ℕ)≠0),dite_eq_right none]
    rfl
  have at152 : packedPoint P rfl table 152=(P.nodeColumn .H ⟨19,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=152 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (152:ℕ)≠0),dite_eq_right none]
    rfl
  have at154 : packedPoint P rfl table 154=(P.nodeColumn .H ⟨21,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=154 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (154:ℕ)≠0),dite_eq_right none]
    rfl
  have at155 : packedPoint P rfl table 155=(P.nodeColumn .H ⟨22,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=155 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (155:ℕ)≠0),dite_eq_right none]
    rfl
  have at157 : packedPoint P rfl table 157=(P.nodeColumn .H ⟨24,by decide +kernel⟩ : ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=157 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (157:ℕ)≠0),dite_eq_right none]
    rfl
  have at8 : packedPoint P rfl table 8=P.scalar 8 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=8 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (8:ℕ)≠0),dite_eq_right none]
    rfl
  have at188 : packedPoint P rfl table 188=((P.originalBucket .largeOrder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=188 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (188:ℕ)≠0),dite_eq_right none]
    rfl
  have at182 : packedPoint P rfl table 182=((P.originalBucket .highPole 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=182 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (182:ℕ)≠0),dite_eq_right none]
    rfl
  have at176 : packedPoint P rfl table 176=((P.originalBucket .remainder 0 1).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=176 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (176:ℕ)≠0),dite_eq_right none]
    rfl
  have at206 : packedPoint P rfl table 206=((P.originalBucket .largeOrder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=206 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (206:ℕ)≠0),dite_eq_right none]
    rfl
  have at200 : packedPoint P rfl table 200=((P.originalBucket .highPole 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=200 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (200:ℕ)≠0),dite_eq_right none]
    rfl
  have at194 : packedPoint P rfl table 194=((P.originalBucket .remainder 0 2).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=194 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (194:ℕ)≠0),dite_eq_right none]
    rfl
  have at170 : packedPoint P rfl table 170=((P.originalBucket .largeOrder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=170 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (170:ℕ)≠0),dite_eq_right none]
    rfl
  have at164 : packedPoint P rfl table 164=((P.originalBucket .highPole 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=164 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (164:ℕ)≠0),dite_eq_right none]
    rfl
  have at158 : packedPoint P rfl table 158=((P.originalBucket .remainder 0 0).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=158 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (158:ℕ)≠0),dite_eq_right none]
    rfl
  have at224 : packedPoint P rfl table 224=((P.originalBucket .largeOrder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=224 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (224:ℕ)≠0),dite_eq_right none]
    rfl
  have at218 : packedPoint P rfl table 218=((P.originalBucket .highPole 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=218 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (218:ℕ)≠0),dite_eq_right none]
    rfl
  have at212 : packedPoint P rfl table 212=((P.originalBucket .remainder 0 3).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=212 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (212:ℕ)≠0),dite_eq_right none]
    rfl
  have at242 : packedPoint P rfl table 242=((P.originalBucket .largeOrder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=242 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (242:ℕ)≠0),dite_eq_right none]
    rfl
  have at236 : packedPoint P rfl table 236=((P.originalBucket .highPole 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=236 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (236:ℕ)≠0),dite_eq_right none]
    rfl
  have at230 : packedPoint P rfl table 230=((P.originalBucket .remainder 0 4).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=230 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (230:ℕ)≠0),dite_eq_right none]
    rfl
  have at260 : packedPoint P rfl table 260=((P.originalBucket .largeOrder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=260 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (260:ℕ)≠0),dite_eq_right none]
    rfl
  have at254 : packedPoint P rfl table 254=((P.originalBucket .highPole 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=254 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (254:ℕ)≠0),dite_eq_right none]
    rfl
  have at248 : packedPoint P rfl table 248=((P.originalBucket .remainder 0 5).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=248 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (248:ℕ)≠0),dite_eq_right none]
    rfl
  have at278 : packedPoint P rfl table 278=((P.originalBucket .largeOrder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=278 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (278:ℕ)≠0),dite_eq_right none]
    rfl
  have at272 : packedPoint P rfl table 272=((P.originalBucket .highPole 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=272 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (272:ℕ)≠0),dite_eq_right none]
    rfl
  have at266 : packedPoint P rfl table 266=((P.originalBucket .remainder 0 6).count:ℚ) := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=266 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (266:ℕ)≠0),dite_eq_right none]
    rfl
  have at674 : packedPoint P rfl table 674=P.scalar 674 := by
    have none : ¬∃ k,Table.positiveBeta1.tableSlot k=674 := by
      rintro ⟨k,eq⟩; unfold Table.positiveBeta1.tableSlot at eq; omega
    simp only [packedPoint,Table.overlay,ite_eq_right (by decide : (674:ℕ)≠0),dite_eq_right none]
    rfl
  simp only [at151,at152,at154,at155,at157,at8,at188,at182,at176,at206,at200,at194,at170,at164,at158,at224,at218,at212,at242,at236,at230,at260,at254,at248,at278,at272,at266,at674]
  simp only [packedExcess,packedOriginalCost,packedOriginalCount,packedExteriorFold,packedOriginalFold,
    packedPoleLeading,packedPoleR,packedPoleEven,packedEligibleHigh] at budget
  try simp only [Fin.sum_univ_three,
    show nodeKindOfIndex (0 : Fin 3) = .H by rfl,
    show nodeKindOfIndex (1 : Fin 3) = .T by rfl,
    show nodeKindOfIndex (2 : Fin 3) = .B by rfl,
    Fin.val_zero,Fin.val_one,Fin.val_two] at budget
  try rw [sum_nodePalette] at budget
  try simp only [sumOrdinalExt] at budget
  try simp only [sumOrdinalH] at budget
  try simp only [sumOrdinalT] at budget
  try simp only [sumOrdinalB] at budget
  try simp only [sum_fin3,sum_fin7,sum_fin32,sum_fin66,finiteSum25,finiteSum27,finiteSum29,finiteSum30] at budget
  try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at budget
  try rw [asNumeral66_65] at budget
  try rw [asNumeral66_64] at budget
  try rw [asNumeral66_63] at budget
  try rw [asNumeral66_62] at budget
  try rw [asNumeral66_61] at budget
  try rw [asNumeral66_60] at budget
  try rw [asNumeral66_59] at budget
  try rw [asNumeral66_58] at budget
  try rw [asNumeral66_57] at budget
  try rw [asNumeral66_56] at budget
  try rw [asNumeral66_55] at budget
  try rw [asNumeral66_54] at budget
  try rw [asNumeral66_53] at budget
  try rw [asNumeral66_52] at budget
  try rw [asNumeral66_51] at budget
  try rw [asNumeral66_50] at budget
  try rw [asNumeral66_49] at budget
  try rw [asNumeral66_48] at budget
  try rw [asNumeral66_47] at budget
  try rw [asNumeral66_46] at budget
  try rw [asNumeral66_45] at budget
  try rw [asNumeral66_44] at budget
  try rw [asNumeral66_43] at budget
  try rw [asNumeral66_42] at budget
  try rw [asNumeral66_41] at budget
  try rw [asNumeral66_40] at budget
  try rw [asNumeral66_39] at budget
  try rw [asNumeral66_38] at budget
  try rw [asNumeral66_37] at budget
  try rw [asNumeral66_36] at budget
  try rw [asNumeral66_35] at budget
  try rw [asNumeral66_34] at budget
  try rw [asNumeral66_33] at budget
  try rw [asNumeral66_32] at budget
  try rw [asNumeral32_31] at budget
  try rw [asNumeral66_31] at budget
  try rw [asNumeral32_30] at budget
  try rw [asNumeral66_30] at budget
  try rw [asNumeral30_29] at budget
  try rw [asNumeral32_29] at budget
  try rw [asNumeral66_29] at budget
  try rw [asNumeral29_28] at budget
  try rw [asNumeral30_28] at budget
  try rw [asNumeral32_28] at budget
  try rw [asNumeral66_28] at budget
  try rw [asNumeral29_27] at budget
  try rw [asNumeral30_27] at budget
  try rw [asNumeral32_27] at budget
  try rw [asNumeral66_27] at budget
  try rw [asNumeral27_26] at budget
  try rw [asNumeral29_26] at budget
  try rw [asNumeral30_26] at budget
  try rw [asNumeral32_26] at budget
  try rw [asNumeral66_26] at budget
  try rw [asNumeral27_25] at budget
  try rw [asNumeral29_25] at budget
  try rw [asNumeral30_25] at budget
  try rw [asNumeral32_25] at budget
  try rw [asNumeral66_25] at budget
  try rw [asNumeral25_24] at budget
  try rw [asNumeral27_24] at budget
  try rw [asNumeral29_24] at budget
  try rw [asNumeral30_24] at budget
  try rw [asNumeral32_24] at budget
  try rw [asNumeral66_24] at budget
  try rw [asNumeral25_23] at budget
  try rw [asNumeral27_23] at budget
  try rw [asNumeral29_23] at budget
  try rw [asNumeral30_23] at budget
  try rw [asNumeral32_23] at budget
  try rw [asNumeral66_23] at budget
  try rw [asNumeral25_22] at budget
  try rw [asNumeral27_22] at budget
  try rw [asNumeral29_22] at budget
  try rw [asNumeral30_22] at budget
  try rw [asNumeral32_22] at budget
  try rw [asNumeral66_22] at budget
  try rw [asNumeral25_21] at budget
  try rw [asNumeral27_21] at budget
  try rw [asNumeral29_21] at budget
  try rw [asNumeral30_21] at budget
  try rw [asNumeral32_21] at budget
  try rw [asNumeral66_21] at budget
  try rw [asNumeral25_20] at budget
  try rw [asNumeral27_20] at budget
  try rw [asNumeral29_20] at budget
  try rw [asNumeral30_20] at budget
  try rw [asNumeral32_20] at budget
  try rw [asNumeral66_20] at budget
  try rw [asNumeral25_19] at budget
  try rw [asNumeral27_19] at budget
  try rw [asNumeral29_19] at budget
  try rw [asNumeral30_19] at budget
  try rw [asNumeral32_19] at budget
  try rw [asNumeral66_19] at budget
  try rw [asNumeral25_18] at budget
  try rw [asNumeral27_18] at budget
  try rw [asNumeral29_18] at budget
  try rw [asNumeral30_18] at budget
  try rw [asNumeral32_18] at budget
  try rw [asNumeral66_18] at budget
  try rw [asNumeral25_17] at budget
  try rw [asNumeral27_17] at budget
  try rw [asNumeral29_17] at budget
  try rw [asNumeral30_17] at budget
  try rw [asNumeral32_17] at budget
  try rw [asNumeral66_17] at budget
  try rw [asNumeral25_16] at budget
  try rw [asNumeral27_16] at budget
  try rw [asNumeral29_16] at budget
  try rw [asNumeral30_16] at budget
  try rw [asNumeral32_16] at budget
  try rw [asNumeral66_16] at budget
  try rw [asNumeral25_15] at budget
  try rw [asNumeral27_15] at budget
  try rw [asNumeral29_15] at budget
  try rw [asNumeral30_15] at budget
  try rw [asNumeral32_15] at budget
  try rw [asNumeral66_15] at budget
  try rw [asNumeral25_14] at budget
  try rw [asNumeral27_14] at budget
  try rw [asNumeral29_14] at budget
  try rw [asNumeral30_14] at budget
  try rw [asNumeral32_14] at budget
  try rw [asNumeral66_14] at budget
  try rw [asNumeral25_13] at budget
  try rw [asNumeral27_13] at budget
  try rw [asNumeral29_13] at budget
  try rw [asNumeral30_13] at budget
  try rw [asNumeral32_13] at budget
  try rw [asNumeral66_13] at budget
  try rw [asNumeral25_12] at budget
  try rw [asNumeral27_12] at budget
  try rw [asNumeral29_12] at budget
  try rw [asNumeral30_12] at budget
  try rw [asNumeral32_12] at budget
  try rw [asNumeral66_12] at budget
  try rw [asNumeral25_11] at budget
  try rw [asNumeral27_11] at budget
  try rw [asNumeral29_11] at budget
  try rw [asNumeral30_11] at budget
  try rw [asNumeral32_11] at budget
  try rw [asNumeral66_11] at budget
  try rw [asNumeral25_10] at budget
  try rw [asNumeral27_10] at budget
  try rw [asNumeral29_10] at budget
  try rw [asNumeral30_10] at budget
  try rw [asNumeral32_10] at budget
  try rw [asNumeral66_10] at budget
  try rw [asNumeral25_9] at budget
  try rw [asNumeral27_9] at budget
  try rw [asNumeral29_9] at budget
  try rw [asNumeral30_9] at budget
  try rw [asNumeral32_9] at budget
  try rw [asNumeral66_9] at budget
  try rw [asNumeral25_8] at budget
  try rw [asNumeral27_8] at budget
  try rw [asNumeral29_8] at budget
  try rw [asNumeral30_8] at budget
  try rw [asNumeral32_8] at budget
  try rw [asNumeral66_8] at budget
  try rw [asNumeral25_7] at budget
  try rw [asNumeral27_7] at budget
  try rw [asNumeral29_7] at budget
  try rw [asNumeral30_7] at budget
  try rw [asNumeral32_7] at budget
  try rw [asNumeral66_7] at budget
  try rw [asNumeral7_6] at budget
  try rw [asNumeral25_6] at budget
  try rw [asNumeral27_6] at budget
  try rw [asNumeral29_6] at budget
  try rw [asNumeral30_6] at budget
  try rw [asNumeral32_6] at budget
  try rw [asNumeral66_6] at budget
  try rw [asNumeral7_5] at budget
  try rw [asNumeral25_5] at budget
  try rw [asNumeral27_5] at budget
  try rw [asNumeral29_5] at budget
  try rw [asNumeral30_5] at budget
  try rw [asNumeral32_5] at budget
  try rw [asNumeral66_5] at budget
  try rw [asNumeral7_4] at budget
  try rw [asNumeral25_4] at budget
  try rw [asNumeral27_4] at budget
  try rw [asNumeral29_4] at budget
  try rw [asNumeral30_4] at budget
  try rw [asNumeral32_4] at budget
  try rw [asNumeral66_4] at budget
  try rw [asNumeral7_3] at budget
  try rw [asNumeral25_3] at budget
  try rw [asNumeral27_3] at budget
  try rw [asNumeral29_3] at budget
  try rw [asNumeral30_3] at budget
  try rw [asNumeral32_3] at budget
  try rw [asNumeral66_3] at budget
  try rw [asNumeral3_2] at budget
  try rw [asNumeral7_2] at budget
  try rw [asNumeral25_2] at budget
  try rw [asNumeral27_2] at budget
  try rw [asNumeral29_2] at budget
  try rw [asNumeral30_2] at budget
  try rw [asNumeral32_2] at budget
  try rw [asNumeral66_2] at budget
  try rw [asNumeral3_1] at budget
  try rw [asNumeral7_1] at budget
  try rw [asNumeral25_1] at budget
  try rw [asNumeral27_1] at budget
  try rw [asNumeral29_1] at budget
  try rw [asNumeral30_1] at budget
  try rw [asNumeral32_1] at budget
  try rw [asNumeral66_1] at budget
  try simp only [knownExt0leading,knownExt0middle,knownExt0order,knownExt1leading,knownExt1middle,knownExt1order,knownExt2leading,knownExt2middle,knownExt2order,knownExt3leading,knownExt3middle,knownExt3order,knownExt4leading,knownExt4middle,knownExt4order,knownExt5leading,knownExt5middle,knownExt5order,knownExt6leading,knownExt6middle,knownExt6order,knownExt7leading,knownExt7middle,knownExt7order,knownExt8leading,knownExt8middle,knownExt8order,knownExt9leading,knownExt9middle,knownExt9order,knownExt10leading,knownExt10middle,knownExt10order,knownExt11leading,knownExt11middle,knownExt11order,knownExt12leading,knownExt12middle,knownExt12order,knownExt13leading,knownExt13middle,knownExt13order,knownExt14leading,knownExt14middle,knownExt14order,knownExt15leading,knownExt15middle,knownExt15order,knownExt16leading,knownExt16middle,knownExt16order,knownExt17leading,knownExt17middle,knownExt17order,knownExt18leading,knownExt18middle,knownExt18order,knownExt19leading,knownExt19middle,knownExt19order,knownExt20leading,knownExt20middle,knownExt20order,knownExt21leading,knownExt21middle,knownExt21order,knownExt22leading,knownExt22middle,knownExt22order,knownExt23leading,knownExt23middle,knownExt23order,knownExt24leading,knownExt24middle,knownExt24order,knownExt25leading,knownExt25middle,knownExt25order,knownExt26leading,knownExt26middle,knownExt26order,knownExt27leading,knownExt27middle,knownExt27order,knownExt28leading,knownExt28middle,knownExt28order,knownH0leading,knownH0middle,knownH0order,knownH1leading,knownH1middle,knownH1order,knownH2leading,knownH2middle,knownH2order,knownH3leading,knownH3middle,knownH3order,knownH4leading,knownH4middle,knownH4order,knownH5leading,knownH5middle,knownH5order,knownH6leading,knownH6middle,knownH6order,knownH7leading,knownH7middle,knownH7order,knownH8leading,knownH8middle,knownH8order,knownH9leading,knownH9middle,knownH9order,knownH10leading,knownH10middle,knownH10order,knownH11leading,knownH11middle,knownH11order,knownH12leading,knownH12middle,knownH12order,knownH13leading,knownH13middle,knownH13order,knownH14leading,knownH14middle,knownH14order,knownH15leading,knownH15middle,knownH15order,knownH16leading,knownH16middle,knownH16order,knownH17leading,knownH17middle,knownH17order,knownH18leading,knownH18middle,knownH18order,knownH19leading,knownH19middle,knownH19order,knownH20leading,knownH20middle,knownH20order,knownH21leading,knownH21middle,knownH21order,knownH22leading,knownH22middle,knownH22order,knownH23leading,knownH23middle,knownH23order,knownH24leading,knownH24middle,knownH24order,knownT0leading,knownT0middle,knownT0order,knownT1leading,knownT1middle,knownT1order,knownT2leading,knownT2middle,knownT2order,knownT3leading,knownT3middle,knownT3order,knownT4leading,knownT4middle,knownT4order,knownT5leading,knownT5middle,knownT5order,knownT6leading,knownT6middle,knownT6order,knownT7leading,knownT7middle,knownT7order,knownT8leading,knownT8middle,knownT8order,knownT9leading,knownT9middle,knownT9order,knownT10leading,knownT10middle,knownT10order,knownT11leading,knownT11middle,knownT11order,knownT12leading,knownT12middle,knownT12order,knownT13leading,knownT13middle,knownT13order,knownT14leading,knownT14middle,knownT14order,knownT15leading,knownT15middle,knownT15order,knownT16leading,knownT16middle,knownT16order,knownT17leading,knownT17middle,knownT17order,knownT18leading,knownT18middle,knownT18order,knownT19leading,knownT19middle,knownT19order,knownT20leading,knownT20middle,knownT20order,knownT21leading,knownT21middle,knownT21order,knownT22leading,knownT22middle,knownT22order,knownT23leading,knownT23middle,knownT23order,knownT24leading,knownT24middle,knownT24order,knownT25leading,knownT25middle,knownT25order,knownT26leading,knownT26middle,knownT26order,knownT27leading,knownT27middle,knownT27order,knownT28leading,knownT28middle,knownT28order,knownT29leading,knownT29middle,knownT29order,knownB0leading,knownB0middle,knownB0order,knownB1leading,knownB1middle,knownB1order,knownB2leading,knownB2middle,knownB2order,knownB3leading,knownB3middle,knownB3order,knownB4leading,knownB4middle,knownB4order,knownB5leading,knownB5middle,knownB5order,knownB6leading,knownB6middle,knownB6order,knownB7leading,knownB7middle,knownB7order,knownB8leading,knownB8middle,knownB8order,knownB9leading,knownB9middle,knownB9order,knownB10leading,knownB10middle,knownB10order,knownB11leading,knownB11middle,knownB11order,knownB12leading,knownB12middle,knownB12order,knownB13leading,knownB13middle,knownB13order,knownB14leading,knownB14middle,knownB14order,knownB15leading,knownB15middle,knownB15order,knownB16leading,knownB16middle,knownB16order,knownB17leading,knownB17middle,knownB17order,knownB18leading,knownB18middle,knownB18order,knownB19leading,knownB19middle,knownB19order,knownB20leading,knownB20middle,knownB20order,knownB21leading,knownB21middle,knownB21order,knownB22leading,knownB22middle,knownB22order,knownB23leading,knownB23middle,knownB23order,knownB24leading,knownB24middle,knownB24order,knownB25leading,knownB25middle,knownB25order,knownB26leading,knownB26middle,knownB26order] at budget
  try simp only [ordinalExt,ordinalH,ordinalT,ordinalB] at budget
  norm_num [AggregateWeights.measure,nodeShift,PositiveLedger.evenOrder,positiveRootBucketAt] at budget
  push_cast at budget
  linarith only [budget]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
