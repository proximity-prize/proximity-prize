import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeWholeSplits
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeWholeRows0_7c0c3157233c3fec
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgePairComparison
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeStockRoutes1
section Merged_CP_EarlyJoinBridgeStockRoutes1

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band1
section Z6969Source1122
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band1
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (2:Fin 18) ⟨23,24,9,1,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell341 EarlyJoinBridgeWholeRows.checked341
private theorem tail1_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 1 513:=leaf1_513
private theorem leaf1_129:Done (2:Fin 18) ⟨23,24,9,1,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell340 EarlyJoinBridgeWholeRows.checked340
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (2:Fin 18) ⟨23,24,9,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell339 EarlyJoinBridgeWholeRows.checked339
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (2:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell346 EarlyJoinBridgeWholeRows.checked346
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (2:Fin 18) ⟨23,24,9,2,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell345 EarlyJoinBridgeWholeRows.checked345
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (2:Fin 18) ⟨23,24,9,2,65,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell344 EarlyJoinBridgeWholeRows.checked344
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (2:Fin 18) ⟨23,24,9,2,33,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell343 EarlyJoinBridgeWholeRows.checked343
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,29,some 32⟩:=needed ⟨7,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨6,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,23,some 24⟩:=needed ⟨5,by decide⟩
private theorem tail2_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,21,some 22⟩:=needed ⟨4,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨3,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨2,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨1,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨0,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (2:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell342 EarlyJoinBridgeWholeRows.checked342
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (2:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell354 EarlyJoinBridgeWholeRows.checked354
private theorem tail3_4097 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (2:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (2:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=entire EarlyJoinBridgeWholeRows.cell353 EarlyJoinBridgeWholeRows.checked353
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513:Done (2:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell352 EarlyJoinBridgeWholeRows.checked352
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (2:Fin 18) ⟨23,24,9,3,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell351 EarlyJoinBridgeWholeRows.checked351
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_65:Done (2:Fin 18) ⟨23,24,9,3,65,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell350 EarlyJoinBridgeWholeRows.checked350
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 65:=join (leaf3_65) (tail3_257 needed)
private theorem leaf3_25:Done (2:Fin 18) ⟨23,24,9,3,25,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell349 EarlyJoinBridgeWholeRows.checked349
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 25:=join (leaf3_25) (tail3_65 needed)
private theorem leaf3_21:Done (2:Fin 18) ⟨23,24,9,3,21,some 24⟩:=entire EarlyJoinBridgeWholeRows.cell348 EarlyJoinBridgeWholeRows.checked348
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 21:=join (leaf3_21) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,17,some 20⟩:=needed ⟨12,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,15,some 16⟩:=needed ⟨11,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 15:=join (leaf3_15 needed) (tail3_17 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,13,some 14⟩:=needed ⟨10,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨9,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,4,some 8⟩:=needed ⟨8,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (2:Fin 18) ⟨23,24,9,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell347 EarlyJoinBridgeWholeRows.checked347
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_32769:Done (2:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (2:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (2:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (2:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (2:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (2:Fin 18) ⟨23,24,9,4,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell359 EarlyJoinBridgeWholeRows.checked359
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (2:Fin 18) ⟨23,24,9,4,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell358 EarlyJoinBridgeWholeRows.checked358
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_41:Done (2:Fin 18) ⟨23,24,9,4,41,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell357 EarlyJoinBridgeWholeRows.checked357
private theorem tail4_41 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 41:=join (leaf4_41) (tail4_257 needed)
private theorem leaf4_2:Done (2:Fin 18) ⟨23,24,9,4,2,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell356 EarlyJoinBridgeWholeRows.checked356
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_41 needed)
private theorem leaf4_0:Done (2:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell355 EarlyJoinBridgeWholeRows.checked355
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (2:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (2:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (2:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (2:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (2:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (2:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell363 EarlyJoinBridgeWholeRows.checked363
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (2:Fin 18) ⟨23,24,9,5,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell362 EarlyJoinBridgeWholeRows.checked362
private theorem tail5_129 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (2:Fin 18) ⟨23,24,9,5,2,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell361 EarlyJoinBridgeWholeRows.checked361
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (2:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell360 EarlyJoinBridgeWholeRows.checked360
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (2:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (2:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (2:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (2:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (2:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_257:Done (2:Fin 18) ⟨23,24,9,6,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell366 EarlyJoinBridgeWholeRows.checked366
private theorem tail6_257 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 257:=join (leaf6_257) (tail6_1025 needed)
private theorem leaf6_2:Done (2:Fin 18) ⟨23,24,9,6,2,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell365 EarlyJoinBridgeWholeRows.checked365
private theorem tail6_2 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 2:=join (leaf6_2) (tail6_257 needed)
private theorem leaf6_0:Done (2:Fin 18) ⟨23,24,9,6,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell364 EarlyJoinBridgeWholeRows.checked364
private theorem tail6_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (2:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinBridgeHighDispatch3Band1
end Z6969Source1122

-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band2
section Z6969Source1124
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band2
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (2:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell369 EarlyJoinBridgeWholeRows.checked369
private theorem tail1_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (2:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell368 EarlyJoinBridgeWholeRows.checked368
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (2:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell367 EarlyJoinBridgeWholeRows.checked367
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (2:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell375 EarlyJoinBridgeWholeRows.checked375
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (2:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell374 EarlyJoinBridgeWholeRows.checked374
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_129:Done (2:Fin 18) ⟨25,27,9,2,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell373 EarlyJoinBridgeWholeRows.checked373
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_49:Done (2:Fin 18) ⟨25,27,9,2,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell372 EarlyJoinBridgeWholeRows.checked372
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 49:=join (leaf2_49) (tail2_129 needed)
private theorem leaf2_33:Done (2:Fin 18) ⟨25,27,9,2,33,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell371 EarlyJoinBridgeWholeRows.checked371
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,29,some 32⟩:=needed ⟨20,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨19,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,23,some 24⟩:=needed ⟨18,by decide⟩
private theorem tail2_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,21,some 22⟩:=needed ⟨17,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨16,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨15,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨14,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨13,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (2:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell370 EarlyJoinBridgeWholeRows.checked370
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (2:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell382 EarlyJoinBridgeWholeRows.checked382
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (2:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell381 EarlyJoinBridgeWholeRows.checked381
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (2:Fin 18) ⟨25,27,9,3,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell380 EarlyJoinBridgeWholeRows.checked380
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_97:Done (2:Fin 18) ⟨25,27,9,3,97,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell379 EarlyJoinBridgeWholeRows.checked379
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 97:=join (leaf3_97) (tail3_257 needed)
private theorem leaf3_33:Done (2:Fin 18) ⟨25,27,9,3,33,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell378 EarlyJoinBridgeWholeRows.checked378
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 33:=join (leaf3_33) (tail3_97 needed)
private theorem leaf3_25:Done (2:Fin 18) ⟨25,27,9,3,25,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell377 EarlyJoinBridgeWholeRows.checked377
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 25:=join (leaf3_25) (tail3_33 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨29,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,19,some 20⟩:=needed ⟨28,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨27,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨26,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,16,some 16⟩:=needed ⟨25,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,15,some 15⟩:=needed ⟨24,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,13,some 14⟩:=needed ⟨23,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨22,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,4,some 8⟩:=needed ⟨21,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (2:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell376 EarlyJoinBridgeWholeRows.checked376
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (2:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinBridgeWholeRows.cell389 EarlyJoinBridgeWholeRows.checked389
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (2:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (2:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell388 EarlyJoinBridgeWholeRows.checked388
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (2:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell387 EarlyJoinBridgeWholeRows.checked387
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_49:Done (2:Fin 18) ⟨25,27,9,4,49,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell386 EarlyJoinBridgeWholeRows.checked386
private theorem tail4_49 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 49:=join (leaf4_49) (tail4_257 needed)
private theorem leaf4_13:Done (2:Fin 18) ⟨25,27,9,4,13,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell385 EarlyJoinBridgeWholeRows.checked385
private theorem tail4_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_49 needed)
private theorem leaf4_2:Done (2:Fin 18) ⟨25,27,9,4,2,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell384 EarlyJoinBridgeWholeRows.checked384
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_13 needed)
private theorem leaf4_0:Done (2:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell383 EarlyJoinBridgeWholeRows.checked383
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (2:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell393 EarlyJoinBridgeWholeRows.checked393
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (2:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (2:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (2:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power39 (by decide) (by decide) (by decide)
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_97:Done (2:Fin 18) ⟨25,27,9,5,97,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell392 EarlyJoinBridgeWholeRows.checked392
private theorem tail5_97 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 97:=join (leaf5_97) (tail5_513 needed)
private theorem leaf5_2:Done (2:Fin 18) ⟨25,27,9,5,2,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell391 EarlyJoinBridgeWholeRows.checked391
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_97 needed)
private theorem leaf5_0:Done (2:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell390 EarlyJoinBridgeWholeRows.checked390
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (2:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinBridgeHighDispatch3Band2
end Z6969Source1124

-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band3
section Z6969Source1126
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (2:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell394 checked394) <|
      join (entire cell395 checked395) <|
      entire cell396 checked396
  · exact
      join (entire cell397 checked397) <|
      join (needed ⟨30,by decide⟩) <|
      join (needed ⟨31,by decide⟩) <|
      join (needed ⟨32,by decide⟩) <|
      join (needed ⟨33,by decide⟩) <|
      join (needed ⟨34,by decide⟩) <|
      join (needed ⟨35,by decide⟩) <|
      join (needed ⟨36,by decide⟩) <|
      join (needed ⟨37,by decide⟩) <|
      join (needed ⟨38,by decide⟩) <|
      join (entire cell398 checked398) <|
      join (entire cell399 checked399) <|
      join (entire cell400 checked400) <|
      entire cell401 checked401
  · exact
      join (entire cell402 checked402) <|
      join (needed ⟨39,by decide⟩) <|
      join (needed ⟨40,by decide⟩) <|
      join (needed ⟨41,by decide⟩) <|
      join (needed ⟨42,by decide⟩) <|
      join (needed ⟨43,by decide⟩) <|
      join (needed ⟨44,by decide⟩) <|
      join (needed ⟨45,by decide⟩) <|
      join (needed ⟨46,by decide⟩) <|
      join (needed ⟨47,by decide⟩) <|
      join (needed ⟨48,by decide⟩) <|
      join (needed ⟨49,by decide⟩) <|
      join (needed ⟨50,by decide⟩) <|
      join (needed ⟨51,by decide⟩) <|
      join (entire cell403 checked403) <|
      join (entire cell404 checked404) <|
      join (entire cell405 checked405) <|
      join (entire cell406 checked406) <|
      join (entire cell407 checked407) <|
      entire cell408 checked408
  · exact
      join (entire cell409 checked409) <|
      join (entire cell410 checked410) <|
      join (entire cell411 checked411) <|
      join (entire cell412 checked412) <|
      join (entire cell413 checked413) <|
      join (entire cell414 checked414) <|
      join (entire cell415 checked415) <|
      join (entire cell416 checked416) <|
      join (entire cell417 checked417) <|
      entire cell418 checked418
end Research6969.EarlyJoinBridgeHighDispatch3Band3
end Z6969Source1126

-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band4
section Z6969Source1127
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (2:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell419 checked419) <|
      entire cell420 checked420
  · exact
      join (entire cell421 checked421) <|
      join (needed ⟨52,by decide⟩) <|
      join (needed ⟨53,by decide⟩) <|
      join (needed ⟨54,by decide⟩) <|
      join (needed ⟨55,by decide⟩) <|
      join (needed ⟨56,by decide⟩) <|
      join (needed ⟨57,by decide⟩) <|
      join (needed ⟨58,by decide⟩) <|
      join (needed ⟨59,by decide⟩) <|
      join (needed ⟨60,by decide⟩) <|
      join (needed ⟨61,by decide⟩) <|
      join (needed ⟨62,by decide⟩) <|
      join (needed ⟨63,by decide⟩) <|
      join (entire cell422 checked422) <|
      entire cell423 checked423
  · exact
      join (entire cell424 checked424) <|
      join (needed ⟨64,by decide⟩) <|
      join (needed ⟨65,by decide⟩) <|
      join (needed ⟨66,by decide⟩) <|
      join (needed ⟨67,by decide⟩) <|
      join (needed ⟨68,by decide⟩) <|
      join (needed ⟨69,by decide⟩) <|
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
      join (entire cell425 checked425) <|
      join (entire cell426 checked426) <|
      join (entire cell427 checked427) <|
      join (entire cell428 checked428) <|
      join (entire cell429 checked429) <|
      entire cell430 checked430
  · exact
      join (entire cell431 checked431) <|
      join (entire cell432 checked432) <|
      join (entire cell433 checked433) <|
      join (entire cell434 checked434) <|
      join (entire cell435 checked435) <|
      join (needed ⟨80,by decide⟩) <|
      join (entire cell436 checked436) <|
      join (entire cell437 checked437) <|
      join (entire cell438 checked438) <|
      join (entire cell439 checked439) <|
      join (entire cell440 checked440) <|
      entire cell441 checked441
end Research6969.EarlyJoinBridgeHighDispatch3Band4
end Z6969Source1127

-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band5
section Z6969Source1128
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (2:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell442 checked442) <|
      entire cell443 checked443
  · exact
      join (entire cell444 checked444) <|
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
      join (needed ⟨92,by decide⟩) <|
      entire cell445 checked445
  · exact
      join (entire cell446 checked446) <|
      join (needed ⟨93,by decide⟩) <|
      join (needed ⟨94,by decide⟩) <|
      join (needed ⟨95,by decide⟩) <|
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
      join (needed ⟨108,by decide⟩) <|
      join (needed ⟨109,by decide⟩) <|
      join (needed ⟨110,by decide⟩) <|
      join (needed ⟨111,by decide⟩) <|
      join (needed ⟨112,by decide⟩) <|
      join (needed ⟨113,by decide⟩) <|
      entire cell447 checked447
end Research6969.EarlyJoinBridgeHighDispatch3Band5
end Z6969Source1128

-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band6
section Z6969Source1130
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_97:Done (2:Fin 18) ⟨50,63,10,1,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell449 EarlyJoinBridgeWholeRows.checked449
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 1 97:=leaf1_97
private theorem leaf1_0:Done (2:Fin 18) ⟨50,63,10,1,0,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell448 EarlyJoinBridgeWholeRows.checked448
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_97 needed)
private theorem leaf2_65:Done (2:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell451 EarlyJoinBridgeWholeRows.checked451
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨135,by decide⟩
private theorem tail2_61 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨134,by decide⟩
private theorem tail2_59 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨133,by decide⟩
private theorem tail2_58 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨132,by decide⟩
private theorem tail2_57 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_56 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,56,some 56⟩:=needed ⟨131,by decide⟩
private theorem tail2_56 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 56:=join (leaf2_56 needed) (tail2_57 needed)
private theorem leaf2_55 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,55,some 55⟩:=needed ⟨130,by decide⟩
private theorem tail2_55 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 55:=join (leaf2_55 needed) (tail2_56 needed)
private theorem leaf2_54 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,54,some 54⟩:=needed ⟨129,by decide⟩
private theorem tail2_54 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 54:=join (leaf2_54 needed) (tail2_55 needed)
private theorem leaf2_53 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,53,some 53⟩:=needed ⟨128,by decide⟩
private theorem tail2_53 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_54 needed)
private theorem leaf2_52 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,52,some 52⟩:=needed ⟨127,by decide⟩
private theorem tail2_52 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 52:=join (leaf2_52 needed) (tail2_53 needed)
private theorem leaf2_51 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,51,some 51⟩:=needed ⟨126,by decide⟩
private theorem tail2_51 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 51:=join (leaf2_51 needed) (tail2_52 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,49,some 50⟩:=needed ⟨125,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_51 needed)
private theorem leaf2_45 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,45,some 48⟩:=needed ⟨124,by decide⟩
private theorem tail2_45 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 45:=join (leaf2_45 needed) (tail2_49 needed)
private theorem leaf2_41 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,41,some 44⟩:=needed ⟨123,by decide⟩
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_45 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨122,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨121,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨120,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,23,some 24⟩:=needed ⟨119,by decide⟩
private theorem tail2_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,21,some 22⟩:=needed ⟨118,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨117,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨116,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨115,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨114,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (2:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell450 EarlyJoinBridgeWholeRows.checked450
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (2:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell453 EarlyJoinBridgeWholeRows.checked453
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (2:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (2:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (2:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_40:Done (2:Fin 18) ⟨50,63,10,3,40,some 40⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power46 (by decide) (by decide) (by decide)
private theorem tail3_40 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 40:=join (leaf3_40) (tail3_41 needed)
private theorem leaf3_39 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,39,some 39⟩:=needed ⟨163,by decide⟩
private theorem tail3_39 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_40 needed)
private theorem leaf3_38 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,38,some 38⟩:=needed ⟨162,by decide⟩
private theorem tail3_38 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 38:=join (leaf3_38 needed) (tail3_39 needed)
private theorem leaf3_37 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,37,some 37⟩:=needed ⟨161,by decide⟩
private theorem tail3_37 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_38 needed)
private theorem leaf3_36 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,36,some 36⟩:=needed ⟨160,by decide⟩
private theorem tail3_36 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 36:=join (leaf3_36 needed) (tail3_37 needed)
private theorem leaf3_35 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,35,some 35⟩:=needed ⟨159,by decide⟩
private theorem tail3_35 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 35:=join (leaf3_35 needed) (tail3_36 needed)
private theorem leaf3_34 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,34,some 34⟩:=needed ⟨158,by decide⟩
private theorem tail3_34 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 34:=join (leaf3_34 needed) (tail3_35 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,33,some 33⟩:=needed ⟨157,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_34 needed)
private theorem leaf3_31 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨156,by decide⟩
private theorem tail3_31 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_30 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,30,some 30⟩:=needed ⟨155,by decide⟩
private theorem tail3_30 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 30:=join (leaf3_30 needed) (tail3_31 needed)
private theorem leaf3_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,29,some 29⟩:=needed ⟨154,by decide⟩
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_30 needed)
private theorem leaf3_28 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,28,some 28⟩:=needed ⟨153,by decide⟩
private theorem tail3_28 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 28:=join (leaf3_28 needed) (tail3_29 needed)
private theorem leaf3_27 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,27,some 27⟩:=needed ⟨152,by decide⟩
private theorem tail3_27 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_28 needed)
private theorem leaf3_26 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,26,some 26⟩:=needed ⟨151,by decide⟩
private theorem tail3_26 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 26:=join (leaf3_26 needed) (tail3_27 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,25,some 25⟩:=needed ⟨150,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_26 needed)
private theorem leaf3_24 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,24,some 24⟩:=needed ⟨149,by decide⟩
private theorem tail3_24 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 24:=join (leaf3_24 needed) (tail3_25 needed)
private theorem leaf3_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,23,some 23⟩:=needed ⟨148,by decide⟩
private theorem tail3_23 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_24 needed)
private theorem leaf3_22 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨147,by decide⟩
private theorem tail3_22 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨146,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨145,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨144,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨143,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨142,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨141,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨140,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,14,some 14⟩:=needed ⟨139,by decide⟩
private theorem tail3_14 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,13,some 13⟩:=needed ⟨138,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨137,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨136,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (2:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell452 EarlyJoinBridgeWholeRows.checked452
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (2:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch3Band6
end Z6969Source1130

-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band7
section Z6969Source1131
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (2:Fin 18) 64 722 12 a 0:=by
  interval_cases a
  · exact
      join (needed ⟨164,by decide⟩) <|
      join (needed ⟨165,by decide⟩) <|
      join (needed ⟨166,by decide⟩) <|
      join (needed ⟨167,by decide⟩) <|
      join (needed ⟨168,by decide⟩) <|
      join (needed ⟨169,by decide⟩) <|
      join (needed ⟨170,by decide⟩) <|
      join (needed ⟨171,by decide⟩) <|
      join (needed ⟨172,by decide⟩) <|
      join (needed ⟨173,by decide⟩) <|
      join (needed ⟨174,by decide⟩) <|
      join (needed ⟨175,by decide⟩) <|
      join (needed ⟨176,by decide⟩) <|
      entire cell454 checked454
  · exact
      join (entire cell455 checked455) <|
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
      join (needed ⟨188,by decide⟩) <|
      join (needed ⟨189,by decide⟩) <|
      join (needed ⟨190,by decide⟩) <|
      join (needed ⟨191,by decide⟩) <|
      entire cell456 checked456
end Research6969.EarlyJoinBridgeHighDispatch3Band7
end Z6969Source1131

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed3
section Z6969Source1132
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed3.Required) (s:State (2:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (2:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 2+savedRescueGrade 2) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch3Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch3Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch3Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch3Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch3Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch3Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch3Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch3Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed3
end Z6969Source1132

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed4
section Z6969Source1133
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed4
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 16⟩,⟨23,24,9,3,17,some 20⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 14⟩,⟨25,27,9,3,15,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 14⟩,⟨28,32,9,3,15,some 16⟩,⟨28,32,9,3,17,some 18⟩,⟨28,32,9,3,19,some 20⟩,⟨28,32,9,3,21,some 22⟩,⟨28,32,9,3,23,some 24⟩,⟨28,32,9,3,25,some 28⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 14⟩,⟨33,40,9,3,15,some 16⟩,⟨33,40,9,3,17,some 18⟩,⟨33,40,9,3,19,some 20⟩,⟨33,40,9,3,21,some 22⟩,⟨33,40,9,3,23,some 24⟩,⟨33,40,9,3,25,some 28⟩,⟨33,40,9,3,29,some 32⟩,⟨33,40,9,3,33,some 40⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 14⟩,⟨41,49,9,3,15,some 16⟩,⟨41,49,9,3,17,some 18⟩,⟨41,49,9,3,19,some 20⟩,⟨41,49,9,3,21,some 22⟩,⟨41,49,9,3,23,some 24⟩,⟨41,49,9,3,25,some 28⟩,⟨41,49,9,3,29,some 32⟩,⟨41,49,9,3,33,some 36⟩,⟨41,49,9,3,37,some 40⟩,⟨41,49,9,3,41,some 44⟩,⟨41,49,9,3,45,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 22⟩,⟨50,63,10,2,23,some 24⟩,⟨50,63,10,2,25,some 26⟩,⟨50,63,10,2,27,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 44⟩,⟨50,63,10,2,45,some 48⟩,⟨50,63,10,2,49,some 50⟩,⟨50,63,10,2,51,some 51⟩,⟨50,63,10,2,52,some 52⟩,⟨50,63,10,2,53,some 53⟩,⟨50,63,10,2,54,some 54⟩,⟨50,63,10,2,55,some 55⟩,⟨50,63,10,2,56,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 24⟩,⟨50,63,10,3,25,some 26⟩,⟨50,63,10,3,27,some 28⟩,⟨50,63,10,3,29,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 36⟩,⟨50,63,10,3,37,some 38⟩,⟨50,63,10,3,39,some 40⟩,⟨64,650,12,1,41,some 48⟩,⟨64,650,12,1,49,some 64⟩,⟨64,650,12,2,4,some 8⟩,⟨64,650,12,2,9,some 12⟩,⟨64,650,12,2,13,some 16⟩,⟨64,650,12,2,17,some 20⟩,⟨64,650,12,2,21,some 22⟩,⟨64,650,12,2,23,some 24⟩,⟨64,650,12,2,25,some 26⟩,⟨64,650,12,2,27,some 28⟩,⟨64,650,12,2,29,some 32⟩,⟨64,650,12,2,33,some 36⟩,⟨64,650,12,2,37,some 40⟩,⟨64,650,12,2,41,some 44⟩,⟨64,650,12,2,45,some 46⟩,⟨64,650,12,2,47,some 48⟩,⟨64,650,12,2,49,some 49⟩,⟨64,650,12,2,50,some 50⟩,⟨64,650,12,2,51,some 51⟩,⟨64,650,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (3:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed4
end Z6969Source1133

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice4
section Z6969Source1134
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice4
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 23) : Done (3 : Fin 18) r := by
  apply small r 23 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (3 : Fin 18) = 4 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill4
end Research6969.EarlyJoinBridgeSharedGradeInvoice4
end Z6969Source1134

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band0
section Z6969Source1135
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed4.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (3 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice4.counted _ (by decide : 22 ≤ 23)
end Research6969.EarlyJoinBridgeHighDispatch4Band0
end Z6969Source1135

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band1
section Z6969Source1138
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band1
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (3:Fin 18) ⟨23,24,9,1,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell487 EarlyJoinBridgeWholeRows.checked487
private theorem tail1_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 1 513:=leaf1_513
private theorem leaf1_129:Done (3:Fin 18) ⟨23,24,9,1,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell486 EarlyJoinBridgeWholeRows.checked486
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (3:Fin 18) ⟨23,24,9,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell485 EarlyJoinBridgeWholeRows.checked485
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (3:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell493 EarlyJoinBridgeWholeRows.checked493
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (3:Fin 18) ⟨23,24,9,2,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell492 EarlyJoinBridgeWholeRows.checked492
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (3:Fin 18) ⟨23,24,9,2,65,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell491 EarlyJoinBridgeWholeRows.checked491
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (3:Fin 18) ⟨23,24,9,2,33,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell490 EarlyJoinBridgeWholeRows.checked490
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29:Done (3:Fin 18) ⟨23,24,9,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell489 EarlyJoinBridgeWholeRows.checked489
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨5,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,21,some 24⟩:=needed ⟨4,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨3,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨2,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨1,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨0,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (3:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell488 EarlyJoinBridgeWholeRows.checked488
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (3:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell501 EarlyJoinBridgeWholeRows.checked501
private theorem tail3_4097 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (3:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (3:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=entire EarlyJoinBridgeWholeRows.cell500 EarlyJoinBridgeWholeRows.checked500
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513:Done (3:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell499 EarlyJoinBridgeWholeRows.checked499
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_129:Done (3:Fin 18) ⟨23,24,9,3,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell498 EarlyJoinBridgeWholeRows.checked498
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_33:Done (3:Fin 18) ⟨23,24,9,3,33,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell497 EarlyJoinBridgeWholeRows.checked497
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 33:=join (leaf3_33) (tail3_129 needed)
private theorem leaf3_21:Done (3:Fin 18) ⟨23,24,9,3,21,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell496 EarlyJoinBridgeWholeRows.checked496
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 21:=join (leaf3_21) (tail3_33 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,3,17,some 20⟩:=needed ⟨8,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,3,13,some 16⟩:=needed ⟨7,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨6,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (3:Fin 18) ⟨23,24,9,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell495 EarlyJoinBridgeWholeRows.checked495
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (3:Fin 18) ⟨23,24,9,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell494 EarlyJoinBridgeWholeRows.checked494
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_32769:Done (3:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (3:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (3:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (3:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (3:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_257:Done (3:Fin 18) ⟨23,24,9,4,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell505 EarlyJoinBridgeWholeRows.checked505
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 257:=join (leaf4_257) (tail4_1025 needed)
private theorem leaf4_49:Done (3:Fin 18) ⟨23,24,9,4,49,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell504 EarlyJoinBridgeWholeRows.checked504
private theorem tail4_49 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 49:=join (leaf4_49) (tail4_257 needed)
private theorem leaf4_2:Done (3:Fin 18) ⟨23,24,9,4,2,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell503 EarlyJoinBridgeWholeRows.checked503
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_49 needed)
private theorem leaf4_0:Done (3:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell502 EarlyJoinBridgeWholeRows.checked502
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (3:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (3:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (3:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (3:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (3:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (3:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell509 EarlyJoinBridgeWholeRows.checked509
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (3:Fin 18) ⟨23,24,9,5,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell508 EarlyJoinBridgeWholeRows.checked508
private theorem tail5_129 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (3:Fin 18) ⟨23,24,9,5,2,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell507 EarlyJoinBridgeWholeRows.checked507
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (3:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell506 EarlyJoinBridgeWholeRows.checked506
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (3:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (3:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (3:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (3:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (3:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_257:Done (3:Fin 18) ⟨23,24,9,6,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell512 EarlyJoinBridgeWholeRows.checked512
private theorem tail6_257 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 257:=join (leaf6_257) (tail6_1025 needed)
private theorem leaf6_2:Done (3:Fin 18) ⟨23,24,9,6,2,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell511 EarlyJoinBridgeWholeRows.checked511
private theorem tail6_2 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 2:=join (leaf6_2) (tail6_257 needed)
private theorem leaf6_0:Done (3:Fin 18) ⟨23,24,9,6,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell510 EarlyJoinBridgeWholeRows.checked510
private theorem tail6_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (3:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinBridgeHighDispatch4Band1
end Z6969Source1138

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band2
section Z6969Source1139
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band2
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (3:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell515 EarlyJoinBridgeWholeRows.checked515
private theorem tail1_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (3:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell514 EarlyJoinBridgeWholeRows.checked514
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (3:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell513 EarlyJoinBridgeWholeRows.checked513
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_513:Done (3:Fin 18) ⟨25,27,9,2,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell521 EarlyJoinBridgeWholeRows.checked521
private theorem tail2_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 513:=leaf2_513
private theorem leaf2_129:Done (3:Fin 18) ⟨25,27,9,2,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell520 EarlyJoinBridgeWholeRows.checked520
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_513 needed)
private theorem leaf2_49:Done (3:Fin 18) ⟨25,27,9,2,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell519 EarlyJoinBridgeWholeRows.checked519
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 49:=join (leaf2_49) (tail2_129 needed)
private theorem leaf2_33:Done (3:Fin 18) ⟨25,27,9,2,33,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell518 EarlyJoinBridgeWholeRows.checked518
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29:Done (3:Fin 18) ⟨25,27,9,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell517 EarlyJoinBridgeWholeRows.checked517
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨14,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨13,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨12,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨11,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨10,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨9,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (3:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell516 EarlyJoinBridgeWholeRows.checked516
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (3:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell528 EarlyJoinBridgeWholeRows.checked528
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (3:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell527 EarlyJoinBridgeWholeRows.checked527
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_129:Done (3:Fin 18) ⟨25,27,9,3,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell526 EarlyJoinBridgeWholeRows.checked526
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_49:Done (3:Fin 18) ⟨25,27,9,3,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell525 EarlyJoinBridgeWholeRows.checked525
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_25:Done (3:Fin 18) ⟨25,27,9,3,25,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell524 EarlyJoinBridgeWholeRows.checked524
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 25:=join (leaf3_25) (tail3_49 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨21,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,19,some 20⟩:=needed ⟨20,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨19,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨18,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,15,some 16⟩:=needed ⟨17,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_17 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,13,some 14⟩:=needed ⟨16,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨15,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (3:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell523 EarlyJoinBridgeWholeRows.checked523
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (3:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell522 EarlyJoinBridgeWholeRows.checked522
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (3:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinBridgeWholeRows.cell535 EarlyJoinBridgeWholeRows.checked535
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (3:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (3:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell534 EarlyJoinBridgeWholeRows.checked534
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (3:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell533 EarlyJoinBridgeWholeRows.checked533
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_65:Done (3:Fin 18) ⟨25,27,9,4,65,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell532 EarlyJoinBridgeWholeRows.checked532
private theorem tail4_65 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 65:=join (leaf4_65) (tail4_257 needed)
private theorem leaf4_13:Done (3:Fin 18) ⟨25,27,9,4,13,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell531 EarlyJoinBridgeWholeRows.checked531
private theorem tail4_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_65 needed)
private theorem leaf4_2:Done (3:Fin 18) ⟨25,27,9,4,2,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell530 EarlyJoinBridgeWholeRows.checked530
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_13 needed)
private theorem leaf4_0:Done (3:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell529 EarlyJoinBridgeWholeRows.checked529
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (3:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell540 EarlyJoinBridgeWholeRows.checked540
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (3:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (3:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (3:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell539 EarlyJoinBridgeWholeRows.checked539
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_97:Done (3:Fin 18) ⟨25,27,9,5,97,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell538 EarlyJoinBridgeWholeRows.checked538
private theorem tail5_97 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 97:=join (leaf5_97) (tail5_513 needed)
private theorem leaf5_2:Done (3:Fin 18) ⟨25,27,9,5,2,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell537 EarlyJoinBridgeWholeRows.checked537
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_97 needed)
private theorem leaf5_0:Done (3:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell536 EarlyJoinBridgeWholeRows.checked536
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (3:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinBridgeHighDispatch4Band2
end Z6969Source1139

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band3
section Z6969Source1141
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (3:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell541 checked541) <|
      join (entire cell542 checked542) <|
      entire cell543 checked543
  · exact
      join (entire cell544 checked544) <|
      join (needed ⟨22,by decide⟩) <|
      join (needed ⟨23,by decide⟩) <|
      join (needed ⟨24,by decide⟩) <|
      join (needed ⟨25,by decide⟩) <|
      join (needed ⟨26,by decide⟩) <|
      join (needed ⟨27,by decide⟩) <|
      join (needed ⟨28,by decide⟩) <|
      join (entire cell545 checked545) <|
      join (entire cell546 checked546) <|
      join (entire cell547 checked547) <|
      join (entire cell548 checked548) <|
      entire cell549 checked549
  · exact
      join (entire cell550 checked550) <|
      join (entire cell551 checked551) <|
      join (needed ⟨29,by decide⟩) <|
      join (needed ⟨30,by decide⟩) <|
      join (needed ⟨31,by decide⟩) <|
      join (needed ⟨32,by decide⟩) <|
      join (needed ⟨33,by decide⟩) <|
      join (needed ⟨34,by decide⟩) <|
      join (needed ⟨35,by decide⟩) <|
      join (needed ⟨36,by decide⟩) <|
      join (entire cell552 checked552) <|
      join (entire cell553 checked553) <|
      join (entire cell554 checked554) <|
      join (entire cell555 checked555) <|
      entire cell556 checked556
  · exact
      join (entire cell557 checked557) <|
      join (entire cell558 checked558) <|
      join (entire cell559 checked559) <|
      join (entire cell560 checked560) <|
      join (entire cell561 checked561) <|
      join (entire cell562 checked562) <|
      join (entire cell563 checked563) <|
      join (entire cell564 checked564) <|
      entire cell565 checked565
end Research6969.EarlyJoinBridgeHighDispatch4Band3
end Z6969Source1141

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band4
section Z6969Source1143
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (3:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell566 checked566) <|
      entire cell567 checked567
  · exact
      join (entire cell568 checked568) <|
      join (needed ⟨37,by decide⟩) <|
      join (needed ⟨38,by decide⟩) <|
      join (needed ⟨39,by decide⟩) <|
      join (needed ⟨40,by decide⟩) <|
      join (needed ⟨41,by decide⟩) <|
      join (needed ⟨42,by decide⟩) <|
      join (needed ⟨43,by decide⟩) <|
      join (entire cell569 checked569) <|
      join (entire cell570 checked570) <|
      join (needed ⟨44,by decide⟩) <|
      join (entire cell571 checked571) <|
      join (entire cell572 checked572) <|
      entire cell573 checked573
  · exact
      join (entire cell574 checked574) <|
      join (entire cell575 checked575) <|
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
      join (entire cell576 checked576) <|
      join (entire cell577 checked577) <|
      join (entire cell578 checked578) <|
      join (entire cell579 checked579) <|
      entire cell580 checked580
  · exact
      join (entire cell581 checked581) <|
      join (entire cell582 checked582) <|
      join (entire cell583 checked583) <|
      join (entire cell584 checked584) <|
      join (entire cell585 checked585) <|
      join (entire cell586 checked586) <|
      join (entire cell587 checked587) <|
      join (entire cell588 checked588) <|
      join (entire cell589 checked589) <|
      entire cell590 checked590
end Research6969.EarlyJoinBridgeHighDispatch4Band4
end Z6969Source1143

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band5
section Z6969Source1144
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (3:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell591 checked591) <|
      entire cell592 checked592
  · exact
      join (entire cell593 checked593) <|
      join (needed ⟨55,by decide⟩) <|
      join (needed ⟨56,by decide⟩) <|
      join (needed ⟨57,by decide⟩) <|
      join (needed ⟨58,by decide⟩) <|
      join (needed ⟨59,by decide⟩) <|
      join (needed ⟨60,by decide⟩) <|
      join (needed ⟨61,by decide⟩) <|
      join (needed ⟨62,by decide⟩) <|
      join (needed ⟨63,by decide⟩) <|
      join (needed ⟨64,by decide⟩) <|
      join (entire cell594 checked594) <|
      entire cell595 checked595
  · exact
      join (entire cell596 checked596) <|
      join (entire cell597 checked597) <|
      join (needed ⟨65,by decide⟩) <|
      join (needed ⟨66,by decide⟩) <|
      join (needed ⟨67,by decide⟩) <|
      join (needed ⟨68,by decide⟩) <|
      join (needed ⟨69,by decide⟩) <|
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
      entire cell598 checked598
end Research6969.EarlyJoinBridgeHighDispatch4Band5
end Z6969Source1144

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band6
section Z6969Source1145
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (3:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell600 EarlyJoinBridgeWholeRows.checked600
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (3:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell599 EarlyJoinBridgeWholeRows.checked599
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (3:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell602 EarlyJoinBridgeWholeRows.checked602
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨102,by decide⟩
private theorem tail2_61 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨101,by decide⟩
private theorem tail2_59 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨100,by decide⟩
private theorem tail2_58 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨99,by decide⟩
private theorem tail2_57 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_56 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,56,some 56⟩:=needed ⟨98,by decide⟩
private theorem tail2_56 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 56:=join (leaf2_56 needed) (tail2_57 needed)
private theorem leaf2_55 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,55,some 55⟩:=needed ⟨97,by decide⟩
private theorem tail2_55 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 55:=join (leaf2_55 needed) (tail2_56 needed)
private theorem leaf2_54 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,54,some 54⟩:=needed ⟨96,by decide⟩
private theorem tail2_54 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 54:=join (leaf2_54 needed) (tail2_55 needed)
private theorem leaf2_53 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,53,some 53⟩:=needed ⟨95,by decide⟩
private theorem tail2_53 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_54 needed)
private theorem leaf2_52 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,52,some 52⟩:=needed ⟨94,by decide⟩
private theorem tail2_52 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 52:=join (leaf2_52 needed) (tail2_53 needed)
private theorem leaf2_51 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,51,some 51⟩:=needed ⟨93,by decide⟩
private theorem tail2_51 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 51:=join (leaf2_51 needed) (tail2_52 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,49,some 50⟩:=needed ⟨92,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_51 needed)
private theorem leaf2_45 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,45,some 48⟩:=needed ⟨91,by decide⟩
private theorem tail2_45 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 45:=join (leaf2_45 needed) (tail2_49 needed)
private theorem leaf2_41 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,41,some 44⟩:=needed ⟨90,by decide⟩
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_45 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨89,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨88,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_27 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,27,some 28⟩:=needed ⟨87,by decide⟩
private theorem tail2_27 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 27:=join (leaf2_27 needed) (tail2_29 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,25,some 26⟩:=needed ⟨86,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_27 needed)
private theorem leaf2_23 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,23,some 24⟩:=needed ⟨85,by decide⟩
private theorem tail2_23 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,21,some 22⟩:=needed ⟨84,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨83,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨82,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨81,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨80,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (3:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell601 EarlyJoinBridgeWholeRows.checked601
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (3:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell604 EarlyJoinBridgeWholeRows.checked604
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (3:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (3:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (3:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_39 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,39,some 40⟩:=needed ⟨121,by decide⟩
private theorem tail3_39 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_41 needed)
private theorem leaf3_37 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,37,some 38⟩:=needed ⟨120,by decide⟩
private theorem tail3_37 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_39 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,33,some 36⟩:=needed ⟨119,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_37 needed)
private theorem leaf3_31 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨118,by decide⟩
private theorem tail3_31 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_29 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,29,some 30⟩:=needed ⟨117,by decide⟩
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_31 needed)
private theorem leaf3_27 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,27,some 28⟩:=needed ⟨116,by decide⟩
private theorem tail3_27 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,25,some 26⟩:=needed ⟨115,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,23,some 24⟩:=needed ⟨114,by decide⟩
private theorem tail3_23 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨113,by decide⟩
private theorem tail3_22 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨112,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨111,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨110,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨109,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨108,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨107,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨106,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,13,some 14⟩:=needed ⟨105,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨104,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨103,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (3:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell603 EarlyJoinBridgeWholeRows.checked603
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (3:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch4Band6
end Z6969Source1145

-- Source: Research6969.EarlyJoinBridgeHighDispatch4Band7
section Z6969Source1147
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch4Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (3:Fin 18) 64 650 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell605 checked605) <|
      join (needed ⟨122,by decide⟩) <|
      join (needed ⟨123,by decide⟩) <|
      entire cell606 checked606
  · exact
      join (entire cell607 checked607) <|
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
      join (needed ⟨135,by decide⟩) <|
      join (needed ⟨136,by decide⟩) <|
      join (needed ⟨137,by decide⟩) <|
      join (needed ⟨138,by decide⟩) <|
      join (needed ⟨139,by decide⟩) <|
      join (needed ⟨140,by decide⟩) <|
      join (needed ⟨141,by decide⟩) <|
      entire cell608 checked608
end Research6969.EarlyJoinBridgeHighDispatch4Band7
end Z6969Source1147

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed4
section Z6969Source1148
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed4.Required) (s:State (3:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (3:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 3+savedRescueGrade 3) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch4Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch4Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch4Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch4Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch4Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch4Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch4Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch4Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed4
end Z6969Source1148

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed5
section Z6969Source1149
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed5
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 16⟩,⟨25,27,9,3,17,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 16⟩,⟨28,32,9,3,17,some 18⟩,⟨28,32,9,3,19,some 20⟩,⟨28,32,9,3,21,some 24⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 16⟩,⟨33,40,9,3,17,some 18⟩,⟨33,40,9,3,19,some 20⟩,⟨33,40,9,3,21,some 24⟩,⟨33,40,9,3,25,some 28⟩,⟨33,40,9,3,33,some 40⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 16⟩,⟨41,49,9,3,17,some 18⟩,⟨41,49,9,3,19,some 20⟩,⟨41,49,9,3,21,some 24⟩,⟨41,49,9,3,25,some 28⟩,⟨41,49,9,3,33,some 40⟩,⟨41,49,9,3,41,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 52⟩,⟨50,63,10,2,53,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 14⟩,⟨50,63,10,3,15,some 16⟩,⟨50,63,10,3,17,some 18⟩,⟨50,63,10,3,19,some 20⟩,⟨50,63,10,3,21,some 22⟩,⟨50,63,10,3,23,some 24⟩,⟨50,63,10,3,25,some 28⟩,⟨50,63,10,3,29,some 32⟩,⟨50,63,10,3,33,some 36⟩,⟨50,63,10,3,37,some 40⟩,⟨64,654,12,2,4,some 8⟩,⟨64,654,12,2,9,some 12⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 22⟩,⟨64,654,12,2,23,some 24⟩,⟨64,654,12,2,25,some 26⟩,⟨64,654,12,2,27,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 36⟩,⟨64,654,12,2,37,some 40⟩,⟨64,654,12,2,41,some 44⟩,⟨64,654,12,2,45,some 46⟩,⟨64,654,12,2,47,some 47⟩,⟨64,654,12,2,48,some 48⟩,⟨64,654,12,2,49,some 49⟩,⟨64,654,12,2,50,some 50⟩,⟨64,654,12,2,51,some 51⟩,⟨64,654,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (4:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed5
end Z6969Source1149

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice5
section Z6969Source1150
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice5
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 24) : Done (4 : Fin 18) r := by
  apply small r 24 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (4 : Fin 18) = 5 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill5
end Research6969.EarlyJoinBridgeSharedGradeInvoice5
end Z6969Source1150

-- Source: Research6969.EarlyJoinBridgeHighDispatch5Band0
section Z6969Source1151
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch5Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed5.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (4 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice5.counted _ (by decide : 22 ≤ 24)
end Research6969.EarlyJoinBridgeHighDispatch5Band0
end Z6969Source1151

-- Source: Research6969.EarlyJoinBridgeHighDispatch5Band1
section Z6969Source1152
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch5Band1
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed5.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (4 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice5.counted _ (by decide : 24 ≤ 24)
end Research6969.EarlyJoinBridgeHighDispatch5Band1
end Z6969Source1152

-- Source: Research6969.EarlyJoinBridgeHighDispatch5Band2
section Z6969Source1155
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch5Band2
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (4:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell661 EarlyJoinBridgeWholeRows.checked661
private theorem tail1_513 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (4:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell660 EarlyJoinBridgeWholeRows.checked660
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (4:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell659 EarlyJoinBridgeWholeRows.checked659
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (4:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell667 EarlyJoinBridgeWholeRows.checked667
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (4:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell666 EarlyJoinBridgeWholeRows.checked666
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (4:Fin 18) ⟨25,27,9,2,65,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell665 EarlyJoinBridgeWholeRows.checked665
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (4:Fin 18) ⟨25,27,9,2,33,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell664 EarlyJoinBridgeWholeRows.checked664
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29:Done (4:Fin 18) ⟨25,27,9,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell663 EarlyJoinBridgeWholeRows.checked663
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨4,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨3,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨2,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨1,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨0,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (4:Fin 18) ⟨25,27,9,2,0,some 8⟩ := by
  apply EarlyJoinBridgeNormalRoute.splitSeed (i:=(4:Fin 18)) 7
  · exact entire (i:=(4:Fin 18)) EarlyJoinBridgeWholeRows.cell662 EarlyJoinBridgeWholeRows.checked662
  · let b : EarlyJoinBridgePairCell.Row := ⟨25,27,9,2,8,some 8,0,none,257277,[],[]⟩
    exact EarlyJoinBridgePairRoute.start _ (EarlyJoinBridgeStockPairs.fromCheck
      (i:=(4:Fin 18)) (decision:=EarlyJoinBridgeStockPairs.surfaceIntersection) (row:=b) (by decide +kernel) none (by decide))
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_1025:Done (4:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell673 EarlyJoinBridgeWholeRows.checked673
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_257:Done (4:Fin 18) ⟨25,27,9,3,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell672 EarlyJoinBridgeWholeRows.checked672
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_1025 needed)
private theorem leaf3_49:Done (4:Fin 18) ⟨25,27,9,3,49,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell671 EarlyJoinBridgeWholeRows.checked671
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_257 needed)
private theorem leaf3_25:Done (4:Fin 18) ⟨25,27,9,3,25,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell670 EarlyJoinBridgeWholeRows.checked670
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 25:=join (leaf3_25) (tail3_49 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨8,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,17,some 20⟩:=needed ⟨7,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,13,some 16⟩:=needed ⟨6,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨5,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (4:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell669 EarlyJoinBridgeWholeRows.checked669
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (4:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell668 EarlyJoinBridgeWholeRows.checked668
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (4:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinBridgeWholeRows.cell679 EarlyJoinBridgeWholeRows.checked679
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (4:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (4:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell678 EarlyJoinBridgeWholeRows.checked678
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_129:Done (4:Fin 18) ⟨25,27,9,4,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell677 EarlyJoinBridgeWholeRows.checked677
private theorem tail4_129 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 129:=join (leaf4_129) (tail4_513 needed)
private theorem leaf4_29:Done (4:Fin 18) ⟨25,27,9,4,29,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell676 EarlyJoinBridgeWholeRows.checked676
private theorem tail4_29 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 29:=join (leaf4_29) (tail4_129 needed)
private theorem leaf4_2:Done (4:Fin 18) ⟨25,27,9,4,2,some 28⟩ := by
  apply EarlyJoinBridgeNormalRoute.splitSeed (i:=(4:Fin 18)) 3
  · exact entire (i:=(4:Fin 18)) EarlyJoinBridgeWholeRows.cell675 EarlyJoinBridgeWholeRows.checked675
  · exact entire (i:=(4:Fin 18)) EarlyJoinBridgeWholeRows.cell675bridge EarlyJoinBridgeWholeRows.checked675bridge
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_29 needed)
private theorem leaf4_0:Done (4:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell674 EarlyJoinBridgeWholeRows.checked674
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (4:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell684 EarlyJoinBridgeWholeRows.checked684
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (4:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (4:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (4:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell683 EarlyJoinBridgeWholeRows.checked683
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (4:Fin 18) ⟨25,27,9,5,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell682 EarlyJoinBridgeWholeRows.checked682
private theorem tail5_129 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (4:Fin 18) ⟨25,27,9,5,2,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell681 EarlyJoinBridgeWholeRows.checked681
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (4:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell680 EarlyJoinBridgeWholeRows.checked680
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed5.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (4:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinBridgeHighDispatch5Band2
end Z6969Source1155

end Merged_CP_EarlyJoinBridgeStockRoutes1

-- merge9 module CP_EarlyJoinBridgeWholeSuffix
section Merged_CP_EarlyJoinBridgeWholeSuffix

set_option Elab.async false

namespace Research6969.EarlyJoinBridgeWholeRows
open EarlyJoinBridgeCertifiedCell EarlyJoinBridgeMeasuredChoices
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def cell1138b : Row := ⟨25,27,9,3,20,some 20,[test856],.surface⟩
theorem checked1138b : cell1138b.check EarlyJoinBridgeBooks.primary8 EarlyJoinBridgeBooks.rescue8 :=
  EarlyJoinBridgeFastCell.checked (by decide +kernel)
def cell1540b : Row := ⟨50,63,10,3,32,some 32,[test1005],.surface⟩
theorem checked1540b : cell1540b.check EarlyJoinBridgeBooks.primary10 EarlyJoinBridgeBooks.rescue10 :=
  EarlyJoinBridgeFastCell.checked (by decide +kernel)
def cell697b : Row := ⟨28,32,9,3,28,some 28,[test939],.marked⟩
theorem checked697b : cell697b.check EarlyJoinBridgeBooks.primary5 EarlyJoinBridgeBooks.rescue5 :=
  EarlyJoinBridgeFastCell.checked (by decide +kernel)
end Research6969.EarlyJoinBridgeWholeRows
end Merged_CP_EarlyJoinBridgeWholeSuffix
