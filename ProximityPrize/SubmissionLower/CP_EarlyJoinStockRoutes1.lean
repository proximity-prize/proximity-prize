import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes0
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows0_e454991c8555949c

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatch2Band0
section Z6969Source1103
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed2.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (1 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice2.counted _ (by decide : 22 ≤ 22)
end Research6969.EarlyJoinHighDispatch2Band0
end Z6969Source1103

-- Source: Research6969.EarlyJoinHighDispatch2Band1
section Z6969Source1106
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band1
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_1025:Done (1:Fin 18) ⟨23,24,9,1,1025,none⟩:=entire EarlyJoinWholeRows.cell185 EarlyJoinWholeRows.checked185
private theorem tail1_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 1025:=leaf1_1025
private theorem leaf1_257:Done (1:Fin 18) ⟨23,24,9,1,257,some 1024⟩:=entire EarlyJoinWholeRows.cell184 EarlyJoinWholeRows.checked184
private theorem tail1_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 257:=join (leaf1_257) (tail1_1025 needed)
private theorem leaf1_97:Done (1:Fin 18) ⟨23,24,9,1,97,some 256⟩:=entire EarlyJoinWholeRows.cell183 EarlyJoinWholeRows.checked183
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 97:=join (leaf1_97) (tail1_257 needed)
private theorem leaf1_0:Done (1:Fin 18) ⟨23,24,9,1,0,some 96⟩:=entire EarlyJoinWholeRows.cell182 EarlyJoinWholeRows.checked182
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_97 needed)
private theorem leaf2_1025:Done (1:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell191 EarlyJoinWholeRows.checked191
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (1:Fin 18) ⟨23,24,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell190 EarlyJoinWholeRows.checked190
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_129:Done (1:Fin 18) ⟨23,24,9,2,129,some 256⟩:=entire EarlyJoinWholeRows.cell189 EarlyJoinWholeRows.checked189
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_49:Done (1:Fin 18) ⟨23,24,9,2,49,some 128⟩:=entire EarlyJoinWholeRows.cell188 EarlyJoinWholeRows.checked188
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 49:=join (leaf2_49) (tail2_129 needed)
private theorem leaf2_33:Done (1:Fin 18) ⟨23,24,9,2,33,some 48⟩:=entire EarlyJoinWholeRows.cell187 EarlyJoinWholeRows.checked187
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,29,some 32⟩:=needed ⟨6,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨5,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,21,some 24⟩:=needed ⟨4,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨3,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨2,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨1,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨0,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (1:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell186 EarlyJoinWholeRows.checked186
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (1:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinWholeRows.cell198 EarlyJoinWholeRows.checked198
private theorem tail3_4097 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (1:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (1:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power19 (by decide) (by decide) (by decide)
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513:Done (1:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=entire EarlyJoinWholeRows.cell197 EarlyJoinWholeRows.checked197
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_129:Done (1:Fin 18) ⟨23,24,9,3,129,some 512⟩:=entire EarlyJoinWholeRows.cell196 EarlyJoinWholeRows.checked196
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_49:Done (1:Fin 18) ⟨23,24,9,3,49,some 128⟩:=entire EarlyJoinWholeRows.cell195 EarlyJoinWholeRows.checked195
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_25:Done (1:Fin 18) ⟨23,24,9,3,25,some 48⟩:=entire EarlyJoinWholeRows.cell194 EarlyJoinWholeRows.checked194
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 25:=join (leaf3_25) (tail3_49 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,21,some 24⟩:=needed ⟨14,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,17,some 20⟩:=needed ⟨13,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,16,some 16⟩:=needed ⟨12,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,15,some 15⟩:=needed ⟨11,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,14,some 14⟩:=needed ⟨10,by decide⟩
private theorem tail3_14 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,13,some 13⟩:=needed ⟨9,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨8,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,4,some 8⟩:=needed ⟨7,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (1:Fin 18) ⟨23,24,9,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell193 EarlyJoinWholeRows.checked193
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (1:Fin 18) ⟨23,24,9,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell192 EarlyJoinWholeRows.checked192
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_32769:Done (1:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (1:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (1:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (1:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (1:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (1:Fin 18) ⟨23,24,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell203 EarlyJoinWholeRows.checked203
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_97:Done (1:Fin 18) ⟨23,24,9,4,97,some 512⟩:=entire EarlyJoinWholeRows.cell202 EarlyJoinWholeRows.checked202
private theorem tail4_97 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 97:=join (leaf4_97) (tail4_513 needed)
private theorem leaf4_21:Done (1:Fin 18) ⟨23,24,9,4,21,some 96⟩:=entire EarlyJoinWholeRows.cell201 EarlyJoinWholeRows.checked201
private theorem tail4_21 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 21:=join (leaf4_21) (tail4_97 needed)
private theorem leaf4_2:Done (1:Fin 18) ⟨23,24,9,4,2,some 20⟩:=entire EarlyJoinWholeRows.cell200 EarlyJoinWholeRows.checked200
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_21 needed)
private theorem leaf4_0:Done (1:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell199 EarlyJoinWholeRows.checked199
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (1:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (1:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (1:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (1:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (1:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (1:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell207 EarlyJoinWholeRows.checked207
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (1:Fin 18) ⟨23,24,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell206 EarlyJoinWholeRows.checked206
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (1:Fin 18) ⟨23,24,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell205 EarlyJoinWholeRows.checked205
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (1:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell204 EarlyJoinWholeRows.checked204
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (1:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (1:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (1:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (1:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (1:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_513:Done (1:Fin 18) ⟨23,24,9,6,513,some 1024⟩:=entire EarlyJoinWholeRows.cell211 EarlyJoinWholeRows.checked211
private theorem tail6_513 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 513:=join (leaf6_513) (tail6_1025 needed)
private theorem leaf6_257:Done (1:Fin 18) ⟨23,24,9,6,257,some 512⟩:=entire EarlyJoinWholeRows.cell210 EarlyJoinWholeRows.checked210
private theorem tail6_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 257:=join (leaf6_257) (tail6_513 needed)
private theorem leaf6_2:Done (1:Fin 18) ⟨23,24,9,6,2,some 256⟩:=entire EarlyJoinWholeRows.cell209 EarlyJoinWholeRows.checked209
private theorem tail6_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 2:=join (leaf6_2) (tail6_257 needed)
private theorem leaf6_0:Done (1:Fin 18) ⟨23,24,9,6,0,some 1⟩:=entire EarlyJoinWholeRows.cell208 EarlyJoinWholeRows.checked208
private theorem tail6_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (1:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinHighDispatch2Band1
end Z6969Source1106

-- Source: Research6969.EarlyJoinHighDispatch2Band2
section Z6969Source1108
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_257:Done (1:Fin 18) ⟨25,27,9,1,257,none⟩:=entire EarlyJoinWholeRows.cell215 EarlyJoinWholeRows.checked215
private theorem tail1_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 257:=leaf1_257
private theorem leaf1_129:Done (1:Fin 18) ⟨25,27,9,1,129,some 256⟩:=entire EarlyJoinWholeRows.cell214 EarlyJoinWholeRows.checked214
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_257 needed)
private theorem leaf1_97:Done (1:Fin 18) ⟨25,27,9,1,97,some 128⟩:=entire EarlyJoinWholeRows.cell213 EarlyJoinWholeRows.checked213
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_0:Done (1:Fin 18) ⟨25,27,9,1,0,some 96⟩:=entire EarlyJoinWholeRows.cell212 EarlyJoinWholeRows.checked212
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_97 needed)
private theorem leaf2_1025:Done (1:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell221 EarlyJoinWholeRows.checked221
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (1:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell220 EarlyJoinWholeRows.checked220
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_129:Done (1:Fin 18) ⟨25,27,9,2,129,some 256⟩:=entire EarlyJoinWholeRows.cell219 EarlyJoinWholeRows.checked219
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_65:Done (1:Fin 18) ⟨25,27,9,2,65,some 128⟩:=entire EarlyJoinWholeRows.cell218 EarlyJoinWholeRows.checked218
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_129 needed)
private theorem leaf2_41:Done (1:Fin 18) ⟨25,27,9,2,41,some 64⟩:=entire EarlyJoinWholeRows.cell217 EarlyJoinWholeRows.checked217
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 41:=join (leaf2_41) (tail2_65 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,33,some 40⟩:=needed ⟨22,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,29,some 32⟩:=needed ⟨21,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨20,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨19,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨18,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨17,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨16,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨15,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (1:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell216 EarlyJoinWholeRows.checked216
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (1:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell229 EarlyJoinWholeRows.checked229
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (1:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=entire EarlyJoinWholeRows.cell228 EarlyJoinWholeRows.checked228
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (1:Fin 18) ⟨25,27,9,3,257,some 512⟩:=entire EarlyJoinWholeRows.cell227 EarlyJoinWholeRows.checked227
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (1:Fin 18) ⟨25,27,9,3,129,some 256⟩:=entire EarlyJoinWholeRows.cell226 EarlyJoinWholeRows.checked226
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_49:Done (1:Fin 18) ⟨25,27,9,3,49,some 128⟩:=entire EarlyJoinWholeRows.cell225 EarlyJoinWholeRows.checked225
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_29:Done (1:Fin 18) ⟨25,27,9,3,29,some 48⟩:=entire EarlyJoinWholeRows.cell224 EarlyJoinWholeRows.checked224
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 29:=join (leaf3_29) (tail3_49 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,25,some 28⟩:=needed ⟨34,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨33,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,20,some 20⟩:=needed ⟨32,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,19,some 19⟩:=needed ⟨31,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨30,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨29,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,16,some 16⟩:=needed ⟨28,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,15,some 15⟩:=needed ⟨27,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,14,some 14⟩:=needed ⟨26,by decide⟩
private theorem tail3_14 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,13,some 13⟩:=needed ⟨25,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨24,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,4,some 8⟩:=needed ⟨23,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (1:Fin 18) ⟨25,27,9,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell223 EarlyJoinWholeRows.checked223
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (1:Fin 18) ⟨25,27,9,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell222 EarlyJoinWholeRows.checked222
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_2049:Done (1:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell237 EarlyJoinWholeRows.checked237
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (1:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (1:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell236 EarlyJoinWholeRows.checked236
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (1:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell235 EarlyJoinWholeRows.checked235
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_129:Done (1:Fin 18) ⟨25,27,9,4,129,some 256⟩:=entire EarlyJoinWholeRows.cell234 EarlyJoinWholeRows.checked234
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_41:Done (1:Fin 18) ⟨25,27,9,4,41,some 128⟩:=entire EarlyJoinWholeRows.cell233 EarlyJoinWholeRows.checked233
private theorem tail4_41 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 41:=join (leaf4_41) (tail4_129 needed)
private theorem leaf4_13:Done (1:Fin 18) ⟨25,27,9,4,13,some 40⟩:=entire EarlyJoinWholeRows.cell232 EarlyJoinWholeRows.checked232
private theorem tail4_13 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_41 needed)
private theorem leaf4_2:Done (1:Fin 18) ⟨25,27,9,4,2,some 12⟩:=entire EarlyJoinWholeRows.cell231 EarlyJoinWholeRows.checked231
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_13 needed)
private theorem leaf4_0:Done (1:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell230 EarlyJoinWholeRows.checked230
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (1:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell242 EarlyJoinWholeRows.checked242
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (1:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (1:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (1:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power39 (by decide) (by decide) (by decide)
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_257:Done (1:Fin 18) ⟨25,27,9,5,257,some 512⟩:=entire EarlyJoinWholeRows.cell241 EarlyJoinWholeRows.checked241
private theorem tail5_257 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 257:=join (leaf5_257) (tail5_513 needed)
private theorem leaf5_65:Done (1:Fin 18) ⟨25,27,9,5,65,some 256⟩:=entire EarlyJoinWholeRows.cell240 EarlyJoinWholeRows.checked240
private theorem tail5_65 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 65:=join (leaf5_65) (tail5_257 needed)
private theorem leaf5_2:Done (1:Fin 18) ⟨25,27,9,5,2,some 64⟩:=entire EarlyJoinWholeRows.cell239 EarlyJoinWholeRows.checked239
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_65 needed)
private theorem leaf5_0:Done (1:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell238 EarlyJoinWholeRows.checked238
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (1:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch2Band2
end Z6969Source1108

-- Source: Research6969.EarlyJoinHighDispatch2Band3
section Z6969Source1110
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (1:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell243 checked243) <|
      join (entire cell244 checked244) <|
      join (entire cell245 checked245) <|
      entire cell246 checked246
  · exact
      join (entire cell247 checked247) <|
      join (needed ⟨35,by decide⟩) <|
      join (needed ⟨36,by decide⟩) <|
      join (needed ⟨37,by decide⟩) <|
      join (needed ⟨38,by decide⟩) <|
      join (needed ⟨39,by decide⟩) <|
      join (needed ⟨40,by decide⟩) <|
      join (needed ⟨41,by decide⟩) <|
      join (needed ⟨42,by decide⟩) <|
      join (entire cell248 checked248) <|
      join (entire cell249 checked249) <|
      join (entire cell250 checked250) <|
      join (entire cell251 checked251) <|
      entire cell252 checked252
  · exact
      join (entire cell253 checked253) <|
      join (entire cell254 checked254) <|
      join (needed ⟨43,by decide⟩) <|
      join (needed ⟨44,by decide⟩) <|
      join (needed ⟨45,by decide⟩) <|
      join (needed ⟨46,by decide⟩) <|
      join (needed ⟨47,by decide⟩) <|
      join (needed ⟨48,by decide⟩) <|
      join (needed ⟨49,by decide⟩) <|
      join (needed ⟨50,by decide⟩) <|
      join (needed ⟨51,by decide⟩) <|
      join (needed ⟨52,by decide⟩) <|
      join (needed ⟨53,by decide⟩) <|
      join (needed ⟨54,by decide⟩) <|
      join (needed ⟨55,by decide⟩) <|
      join (needed ⟨56,by decide⟩) <|
      join (needed ⟨57,by decide⟩) <|
      join (needed ⟨58,by decide⟩) <|
      join (entire cell255 checked255) <|
      join (entire cell256 checked256) <|
      join (entire cell257 checked257) <|
      join (entire cell258 checked258) <|
      join (entire cell259 checked259) <|
      entire cell260 checked260
  · exact
      join (entire cell261 checked261) <|
      join (entire cell262 checked262) <|
      join (entire cell263 checked263) <|
      join (entire cell264 checked264) <|
      join (entire cell265 checked265) <|
      join (entire cell266 checked266) <|
      join (entire cell267 checked267) <|
      join (entire cell268 checked268) <|
      join (entire cell269 checked269) <|
      join (entire cell270 checked270) <|
      entire cell271 checked271
end Research6969.EarlyJoinHighDispatch2Band3
end Z6969Source1110

-- Source: Research6969.EarlyJoinHighDispatch2Band4
section Z6969Source1112
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (1:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell272 checked272) <|
      join (entire cell273 checked273) <|
      entire cell274 checked274
  · exact
      join (entire cell275 checked275) <|
      join (needed ⟨59,by decide⟩) <|
      join (needed ⟨60,by decide⟩) <|
      join (needed ⟨61,by decide⟩) <|
      join (needed ⟨62,by decide⟩) <|
      join (needed ⟨63,by decide⟩) <|
      join (needed ⟨64,by decide⟩) <|
      join (needed ⟨65,by decide⟩) <|
      join (needed ⟨66,by decide⟩) <|
      join (needed ⟨67,by decide⟩) <|
      join (needed ⟨68,by decide⟩) <|
      join (needed ⟨69,by decide⟩) <|
      join (entire cell276 checked276) <|
      entire cell277 checked277
  · exact
      join (entire cell278 checked278) <|
      join (entire cell279 checked279) <|
      join (needed ⟨70,by decide⟩) <|
      join (needed ⟨71,by decide⟩) <|
      join (needed ⟨72,by decide⟩) <|
      join (needed ⟨73,by decide⟩) <|
      join (needed ⟨74,by decide⟩) <|
      join (needed ⟨75,by decide⟩) <|
      join (needed ⟨76,by decide⟩) <|
      join (needed ⟨77,by decide⟩) <|
      join (needed ⟨78,by decide⟩) <|
      join (needed ⟨79,by decide⟩) <|
      join (needed ⟨80,by decide⟩) <|
      join (needed ⟨81,by decide⟩) <|
      join (needed ⟨82,by decide⟩) <|
      join (needed ⟨83,by decide⟩) <|
      join (needed ⟨84,by decide⟩) <|
      join (needed ⟨85,by decide⟩) <|
      join (needed ⟨86,by decide⟩) <|
      join (needed ⟨87,by decide⟩) <|
      join (needed ⟨88,by decide⟩) <|
      join (needed ⟨89,by decide⟩) <|
      join (needed ⟨90,by decide⟩) <|
      join (needed ⟨91,by decide⟩) <|
      join (entire cell280 checked280) <|
      join (entire cell281 checked281) <|
      join (entire cell282 checked282) <|
      entire cell283 checked283
  · exact
      join (entire cell284 checked284) <|
      join (entire cell285 checked285) <|
      join (entire cell286 checked286) <|
      join (needed ⟨92,by decide⟩) <|
      join (needed ⟨93,by decide⟩) <|
      join (needed ⟨94,by decide⟩) <|
      join (needed ⟨95,by decide⟩) <|
      join (entire cell287 checked287) <|
      join (entire cell288 checked288) <|
      join (entire cell289 checked289) <|
      join (entire cell290 checked290) <|
      join (entire cell291 checked291) <|
      entire cell292 checked292
end Research6969.EarlyJoinHighDispatch2Band4
end Z6969Source1112

-- Source: Research6969.EarlyJoinHighDispatch2Band5
section Z6969Source1113
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (1:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell293 checked293) <|
      entire cell294 checked294
  · exact
      join (entire cell295 checked295) <|
      join (needed ⟨96,by decide⟩) <|
      join (needed ⟨97,by decide⟩) <|
      join (needed ⟨98,by decide⟩) <|
      join (needed ⟨99,by decide⟩) <|
      join (needed ⟨100,by decide⟩) <|
      join (needed ⟨101,by decide⟩) <|
      join (needed ⟨102,by decide⟩) <|
      join (needed ⟨103,by decide⟩) <|
      join (needed ⟨104,by decide⟩) <|
      join (needed ⟨105,by decide⟩) <|
      join (needed ⟨106,by decide⟩) <|
      join (needed ⟨107,by decide⟩) <|
      entire cell296 checked296
  · exact
      join (entire cell297 checked297) <|
      join (entire cell298 checked298) <|
      join (needed ⟨108,by decide⟩) <|
      join (needed ⟨109,by decide⟩) <|
      join (needed ⟨110,by decide⟩) <|
      join (needed ⟨111,by decide⟩) <|
      join (needed ⟨112,by decide⟩) <|
      join (needed ⟨113,by decide⟩) <|
      join (needed ⟨114,by decide⟩) <|
      join (needed ⟨115,by decide⟩) <|
      join (needed ⟨116,by decide⟩) <|
      join (needed ⟨117,by decide⟩) <|
      join (needed ⟨118,by decide⟩) <|
      join (needed ⟨119,by decide⟩) <|
      join (needed ⟨120,by decide⟩) <|
      join (needed ⟨121,by decide⟩) <|
      join (needed ⟨122,by decide⟩) <|
      join (needed ⟨123,by decide⟩) <|
      join (needed ⟨124,by decide⟩) <|
      join (needed ⟨125,by decide⟩) <|
      join (needed ⟨126,by decide⟩) <|
      join (needed ⟨127,by decide⟩) <|
      join (needed ⟨128,by decide⟩) <|
      join (needed ⟨129,by decide⟩) <|
      join (needed ⟨130,by decide⟩) <|
      join (needed ⟨131,by decide⟩) <|
      join (needed ⟨132,by decide⟩) <|
      join (needed ⟨133,by decide⟩) <|
      join (needed ⟨134,by decide⟩) <|
      entire cell299 checked299
end Research6969.EarlyJoinHighDispatch2Band5
end Z6969Source1113

-- Source: Research6969.EarlyJoinHighDispatch2Band6
section Z6969Source1114
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_65:Done (1:Fin 18) ⟨50,63,10,1,65,none⟩:=entire EarlyJoinWholeRows.cell301 EarlyJoinWholeRows.checked301
private theorem tail1_65 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 1 65:=leaf1_65
private theorem leaf1_0:Done (1:Fin 18) ⟨50,63,10,1,0,some 64⟩:=entire EarlyJoinWholeRows.cell300 EarlyJoinWholeRows.checked300
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_65:Done (1:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell303 EarlyJoinWholeRows.checked303
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨151,by decide⟩
private theorem tail2_61 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨150,by decide⟩
private theorem tail2_59 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨149,by decide⟩
private theorem tail2_58 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨148,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_56 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,56,some 56⟩:=needed ⟨147,by decide⟩
private theorem tail2_56 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 56:=join (leaf2_56 needed) (tail2_57 needed)
private theorem leaf2_55 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,55,some 55⟩:=needed ⟨146,by decide⟩
private theorem tail2_55 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 55:=join (leaf2_55 needed) (tail2_56 needed)
private theorem leaf2_53 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,53,some 54⟩:=needed ⟨145,by decide⟩
private theorem tail2_53 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_55 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,49,some 52⟩:=needed ⟨144,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_53 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨143,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨142,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨141,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨140,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨139,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨138,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨137,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨136,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨135,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (1:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell302 EarlyJoinWholeRows.checked302
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (1:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell306 EarlyJoinWholeRows.checked306
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (1:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (1:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (1:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_40:Done (1:Fin 18) ⟨50,63,10,3,40,some 40⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power46 (by decide) (by decide) (by decide)
private theorem tail3_40 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 40:=join (leaf3_40) (tail3_41 needed)
private theorem leaf3_39 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,39,some 39⟩:=needed ⟨174,by decide⟩
private theorem tail3_39 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_40 needed)
private theorem leaf3_37 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,37,some 38⟩:=needed ⟨173,by decide⟩
private theorem tail3_37 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_39 needed)
private theorem leaf3_35 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,35,some 36⟩:=needed ⟨172,by decide⟩
private theorem tail3_35 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 35:=join (leaf3_35 needed) (tail3_37 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,33,some 34⟩:=needed ⟨171,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_35 needed)
private theorem leaf3_31 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨170,by decide⟩
private theorem tail3_31 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,29,some 30⟩:=needed ⟨169,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_31 needed)
private theorem leaf3_27 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,27,some 28⟩:=needed ⟨168,by decide⟩
private theorem tail3_27 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_26 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,26,some 26⟩:=needed ⟨167,by decide⟩
private theorem tail3_26 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 26:=join (leaf3_26 needed) (tail3_27 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,25,some 25⟩:=needed ⟨166,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_26 needed)
private theorem leaf3_24 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,24,some 24⟩:=needed ⟨165,by decide⟩
private theorem tail3_24 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 24:=join (leaf3_24 needed) (tail3_25 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,23,some 23⟩:=needed ⟨164,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_24 needed)
private theorem leaf3_22 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨163,by decide⟩
private theorem tail3_22 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨162,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨161,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨160,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨159,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨158,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨157,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨156,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,14,some 14⟩:=needed ⟨155,by decide⟩
private theorem tail3_14 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,13,some 13⟩:=needed ⟨154,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨153,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨152,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (1:Fin 18) ⟨50,63,10,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell305 EarlyJoinWholeRows.checked305
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (1:Fin 18) ⟨50,63,10,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell304 EarlyJoinWholeRows.checked304
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (1:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch2Band6
end Z6969Source1114

-- Source: Research6969.EarlyJoinHighDispatch2Band7
section Z6969Source1115
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch2Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (1:Fin 18) 64 722 12 a 0:=by
  interval_cases a
  · exact
      join (needed ⟨175,by decide⟩) <|
      join (needed ⟨176,by decide⟩) <|
      join (needed ⟨177,by decide⟩) <|
      join (needed ⟨178,by decide⟩) <|
      join (needed ⟨179,by decide⟩) <|
      join (needed ⟨180,by decide⟩) <|
      join (needed ⟨181,by decide⟩) <|
      join (needed ⟨182,by decide⟩) <|
      join (needed ⟨183,by decide⟩) <|
      join (needed ⟨184,by decide⟩) <|
      join (needed ⟨185,by decide⟩) <|
      join (needed ⟨186,by decide⟩) <|
      join (needed ⟨187,by decide⟩) <|
      entire cell307 checked307
  · exact
      join (entire cell308 checked308) <|
      join (needed ⟨188,by decide⟩) <|
      join (needed ⟨189,by decide⟩) <|
      join (needed ⟨190,by decide⟩) <|
      join (needed ⟨191,by decide⟩) <|
      join (needed ⟨192,by decide⟩) <|
      join (needed ⟨193,by decide⟩) <|
      join (needed ⟨194,by decide⟩) <|
      join (needed ⟨195,by decide⟩) <|
      join (needed ⟨196,by decide⟩) <|
      join (needed ⟨197,by decide⟩) <|
      join (needed ⟨198,by decide⟩) <|
      join (needed ⟨199,by decide⟩) <|
      entire cell309 checked309
end Research6969.EarlyJoinHighDispatch2Band7
end Z6969Source1115

-- Source: Research6969.EarlyJoinHighDispatchSeed2
section Z6969Source1116
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed2
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed2.Required) (s:State (1:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (1:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 1+savedRescueGrade 1) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch2Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch2Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch2Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch2Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch2Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch2Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch2Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch2Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed2
end Z6969Source1116

-- Source: Research6969.EarlyJoinHighPendingSeed3
section Z6969Source1117
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed3
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 22⟩,⟨23,24,9,2,23,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,2,29,some 32⟩,⟨23,24,9,3,4,some 8⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 14⟩,⟨23,24,9,3,15,some 16⟩,⟨23,24,9,3,17,some 20⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 22⟩,⟨25,27,9,2,23,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,2,29,some 32⟩,⟨25,27,9,3,4,some 8⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 14⟩,⟨25,27,9,3,15,some 15⟩,⟨25,27,9,3,16,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 22⟩,⟨28,32,9,2,23,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,2,33,some 40⟩,⟨28,32,9,3,4,some 8⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 14⟩,⟨28,32,9,3,15,some 15⟩,⟨28,32,9,3,16,some 16⟩,⟨28,32,9,3,17,some 17⟩,⟨28,32,9,3,18,some 18⟩,⟨28,32,9,3,19,some 19⟩,⟨28,32,9,3,20,some 20⟩,⟨28,32,9,3,21,some 21⟩,⟨28,32,9,3,22,some 22⟩,⟨28,32,9,3,23,some 24⟩,⟨28,32,9,3,25,some 28⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 22⟩,⟨33,40,9,2,23,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,33,some 40⟩,⟨33,40,9,2,41,some 48⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,2,65,some 96⟩,⟨33,40,9,3,4,some 8⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 14⟩,⟨33,40,9,3,15,some 15⟩,⟨33,40,9,3,16,some 16⟩,⟨33,40,9,3,17,some 17⟩,⟨33,40,9,3,18,some 18⟩,⟨33,40,9,3,19,some 19⟩,⟨33,40,9,3,20,some 20⟩,⟨33,40,9,3,21,some 21⟩,⟨33,40,9,3,22,some 22⟩,⟨33,40,9,3,23,some 24⟩,⟨33,40,9,3,25,some 26⟩,⟨33,40,9,3,27,some 28⟩,⟨33,40,9,3,29,some 32⟩,⟨33,40,9,3,33,some 40⟩,⟨33,40,9,4,25,some 28⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 22⟩,⟨41,49,9,2,23,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,2,65,some 96⟩,⟨41,49,9,3,4,some 8⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 14⟩,⟨41,49,9,3,15,some 15⟩,⟨41,49,9,3,16,some 16⟩,⟨41,49,9,3,17,some 17⟩,⟨41,49,9,3,18,some 18⟩,⟨41,49,9,3,19,some 19⟩,⟨41,49,9,3,20,some 20⟩,⟨41,49,9,3,21,some 21⟩,⟨41,49,9,3,22,some 22⟩,⟨41,49,9,3,23,some 24⟩,⟨41,49,9,3,25,some 26⟩,⟨41,49,9,3,27,some 28⟩,⟨41,49,9,3,29,some 32⟩,⟨41,49,9,3,33,some 36⟩,⟨41,49,9,3,37,some 40⟩,⟨41,49,9,3,41,some 44⟩,⟨41,49,9,3,45,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 22⟩,⟨50,63,10,2,23,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 44⟩,⟨50,63,10,2,45,some 48⟩,⟨50,63,10,2,49,some 50⟩,⟨50,63,10,2,51,some 51⟩,⟨50,63,10,2,52,some 52⟩,⟨50,63,10,2,53,some 53⟩,⟨50,63,10,2,54,some 54⟩,⟨50,63,10,2,55,some 55⟩,⟨50,63,10,2,56,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 13⟩,⟨50,63,10,3,14,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 23⟩,⟨50,63,10,3,24,some 24⟩,⟨50,63,10,3,25,some 25⟩,⟨50,63,10,3,26,some 26⟩,⟨50,63,10,3,27,some 27⟩,⟨50,63,10,3,28,some 28⟩,⟨50,63,10,3,29,some 29⟩,⟨50,63,10,3,30,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 33⟩,⟨50,63,10,3,34,some 34⟩,⟨50,63,10,3,35,some 35⟩,⟨50,63,10,3,36,some 36⟩,⟨50,63,10,3,37,some 37⟩,⟨50,63,10,3,38,some 38⟩,⟨50,63,10,3,39,some 39⟩,⟨64,722,12,1,0,some 0⟩,⟨64,722,12,1,1,some 1⟩,⟨64,722,12,1,2,some 3⟩,⟨64,722,12,1,4,some 8⟩,⟨64,722,12,1,9,some 12⟩,⟨64,722,12,1,13,some 16⟩,⟨64,722,12,1,17,some 20⟩,⟨64,722,12,1,21,some 24⟩,⟨64,722,12,1,25,some 28⟩,⟨64,722,12,1,29,some 32⟩,⟨64,722,12,1,33,some 40⟩,⟨64,722,12,1,41,some 48⟩,⟨64,722,12,1,49,some 64⟩,⟨64,722,12,2,4,some 8⟩,⟨64,722,12,2,9,some 12⟩,⟨64,722,12,2,13,some 16⟩,⟨64,722,12,2,17,some 20⟩,⟨64,722,12,2,21,some 22⟩,⟨64,722,12,2,23,some 24⟩,⟨64,722,12,2,25,some 28⟩,⟨64,722,12,2,29,some 32⟩,⟨64,722,12,2,33,some 36⟩,⟨64,722,12,2,37,some 40⟩,⟨64,722,12,2,41,some 44⟩,⟨64,722,12,2,45,some 48⟩,⟨64,722,12,2,49,some 50⟩,⟨64,722,12,2,51,some 51⟩,⟨64,722,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (2:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed3
end Z6969Source1117

-- Source: Research6969.EarlyJoinSharedGradeInvoice3
section Z6969Source1118
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice3
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 23) : Done (2 : Fin 18) r := by
  apply small r 23 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (2 : Fin 18) = 3 from rfl]
  exact EarlyJoinExtendedBills.bill3
end Research6969.EarlyJoinSharedGradeInvoice3
end Z6969Source1118

-- Source: Research6969.EarlyJoinHighDispatch3Band0
section Z6969Source1119
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed3.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (2 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice3.counted _ (by decide : 22 ≤ 23)
end Research6969.EarlyJoinHighDispatch3Band0
end Z6969Source1119
