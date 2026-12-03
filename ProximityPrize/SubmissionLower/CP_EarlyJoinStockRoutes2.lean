import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes1
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows0_e454991c8555949c

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatch3Band1
section Z6969Source1122
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band1
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (2:Fin 18) ⟨23,24,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell341 EarlyJoinWholeRows.checked341
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 1 513:=leaf1_513
private theorem leaf1_129:Done (2:Fin 18) ⟨23,24,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell340 EarlyJoinWholeRows.checked340
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (2:Fin 18) ⟨23,24,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell339 EarlyJoinWholeRows.checked339
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (2:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell346 EarlyJoinWholeRows.checked346
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (2:Fin 18) ⟨23,24,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell345 EarlyJoinWholeRows.checked345
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (2:Fin 18) ⟨23,24,9,2,65,some 256⟩:=entire EarlyJoinWholeRows.cell344 EarlyJoinWholeRows.checked344
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (2:Fin 18) ⟨23,24,9,2,33,some 64⟩:=entire EarlyJoinWholeRows.cell343 EarlyJoinWholeRows.checked343
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,29,some 32⟩:=needed ⟨7,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨6,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_23 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,23,some 24⟩:=needed ⟨5,by decide⟩
private theorem tail2_23 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,21,some 22⟩:=needed ⟨4,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨3,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨2,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨1,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨0,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (2:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell342 EarlyJoinWholeRows.checked342
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (2:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinWholeRows.cell354 EarlyJoinWholeRows.checked354
private theorem tail3_4097 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (2:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (2:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=entire EarlyJoinWholeRows.cell353 EarlyJoinWholeRows.checked353
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513:Done (2:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=entire EarlyJoinWholeRows.cell352 EarlyJoinWholeRows.checked352
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (2:Fin 18) ⟨23,24,9,3,257,some 512⟩:=entire EarlyJoinWholeRows.cell351 EarlyJoinWholeRows.checked351
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_65:Done (2:Fin 18) ⟨23,24,9,3,65,some 256⟩:=entire EarlyJoinWholeRows.cell350 EarlyJoinWholeRows.checked350
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 65:=join (leaf3_65) (tail3_257 needed)
private theorem leaf3_25:Done (2:Fin 18) ⟨23,24,9,3,25,some 64⟩:=entire EarlyJoinWholeRows.cell349 EarlyJoinWholeRows.checked349
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 25:=join (leaf3_25) (tail3_65 needed)
private theorem leaf3_21:Done (2:Fin 18) ⟨23,24,9,3,21,some 24⟩:=entire EarlyJoinWholeRows.cell348 EarlyJoinWholeRows.checked348
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 21:=join (leaf3_21) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,17,some 20⟩:=needed ⟨12,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,15,some 16⟩:=needed ⟨11,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 15:=join (leaf3_15 needed) (tail3_17 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,13,some 14⟩:=needed ⟨10,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨9,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨23,24,9,3,4,some 8⟩:=needed ⟨8,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (2:Fin 18) ⟨23,24,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell347 EarlyJoinWholeRows.checked347
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_32769:Done (2:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (2:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (2:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (2:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (2:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (2:Fin 18) ⟨23,24,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell359 EarlyJoinWholeRows.checked359
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (2:Fin 18) ⟨23,24,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell358 EarlyJoinWholeRows.checked358
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_41:Done (2:Fin 18) ⟨23,24,9,4,41,some 256⟩:=entire EarlyJoinWholeRows.cell357 EarlyJoinWholeRows.checked357
private theorem tail4_41 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 41:=join (leaf4_41) (tail4_257 needed)
private theorem leaf4_2:Done (2:Fin 18) ⟨23,24,9,4,2,some 40⟩:=entire EarlyJoinWholeRows.cell356 EarlyJoinWholeRows.checked356
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_41 needed)
private theorem leaf4_0:Done (2:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell355 EarlyJoinWholeRows.checked355
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (2:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (2:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (2:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (2:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (2:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (2:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell363 EarlyJoinWholeRows.checked363
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (2:Fin 18) ⟨23,24,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell362 EarlyJoinWholeRows.checked362
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (2:Fin 18) ⟨23,24,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell361 EarlyJoinWholeRows.checked361
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (2:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell360 EarlyJoinWholeRows.checked360
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (2:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (2:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (2:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (2:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (2:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_257:Done (2:Fin 18) ⟨23,24,9,6,257,some 1024⟩:=entire EarlyJoinWholeRows.cell366 EarlyJoinWholeRows.checked366
private theorem tail6_257 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 257:=join (leaf6_257) (tail6_1025 needed)
private theorem leaf6_2:Done (2:Fin 18) ⟨23,24,9,6,2,some 256⟩:=entire EarlyJoinWholeRows.cell365 EarlyJoinWholeRows.checked365
private theorem tail6_2 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 2:=join (leaf6_2) (tail6_257 needed)
private theorem leaf6_0:Done (2:Fin 18) ⟨23,24,9,6,0,some 1⟩:=entire EarlyJoinWholeRows.cell364 EarlyJoinWholeRows.checked364
private theorem tail6_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (2:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinHighDispatch3Band1
end Z6969Source1122

-- Source: Research6969.EarlyJoinHighDispatch3Band2
section Z6969Source1124
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (2:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell369 EarlyJoinWholeRows.checked369
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (2:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell368 EarlyJoinWholeRows.checked368
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (2:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell367 EarlyJoinWholeRows.checked367
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (2:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell375 EarlyJoinWholeRows.checked375
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (2:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell374 EarlyJoinWholeRows.checked374
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_129:Done (2:Fin 18) ⟨25,27,9,2,129,some 256⟩:=entire EarlyJoinWholeRows.cell373 EarlyJoinWholeRows.checked373
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_49:Done (2:Fin 18) ⟨25,27,9,2,49,some 128⟩:=entire EarlyJoinWholeRows.cell372 EarlyJoinWholeRows.checked372
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 49:=join (leaf2_49) (tail2_129 needed)
private theorem leaf2_33:Done (2:Fin 18) ⟨25,27,9,2,33,some 48⟩:=entire EarlyJoinWholeRows.cell371 EarlyJoinWholeRows.checked371
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,29,some 32⟩:=needed ⟨20,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨19,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_23 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,23,some 24⟩:=needed ⟨18,by decide⟩
private theorem tail2_23 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,21,some 22⟩:=needed ⟨17,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨16,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨15,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨14,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨13,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (2:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell370 EarlyJoinWholeRows.checked370
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (2:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell382 EarlyJoinWholeRows.checked382
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (2:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=entire EarlyJoinWholeRows.cell381 EarlyJoinWholeRows.checked381
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (2:Fin 18) ⟨25,27,9,3,257,some 512⟩:=entire EarlyJoinWholeRows.cell380 EarlyJoinWholeRows.checked380
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_97:Done (2:Fin 18) ⟨25,27,9,3,97,some 256⟩:=entire EarlyJoinWholeRows.cell379 EarlyJoinWholeRows.checked379
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 97:=join (leaf3_97) (tail3_257 needed)
private theorem leaf3_33:Done (2:Fin 18) ⟨25,27,9,3,33,some 96⟩:=entire EarlyJoinWholeRows.cell378 EarlyJoinWholeRows.checked378
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 33:=join (leaf3_33) (tail3_97 needed)
private theorem leaf3_25:Done (2:Fin 18) ⟨25,27,9,3,25,some 32⟩:=entire EarlyJoinWholeRows.cell377 EarlyJoinWholeRows.checked377
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 25:=join (leaf3_25) (tail3_33 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨29,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,19,some 20⟩:=needed ⟨28,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨27,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨26,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,16,some 16⟩:=needed ⟨25,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,15,some 15⟩:=needed ⟨24,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,13,some 14⟩:=needed ⟨23,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨22,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨25,27,9,3,4,some 8⟩:=needed ⟨21,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (2:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell376 EarlyJoinWholeRows.checked376
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (2:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell389 EarlyJoinWholeRows.checked389
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (2:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (2:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell388 EarlyJoinWholeRows.checked388
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (2:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell387 EarlyJoinWholeRows.checked387
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_49:Done (2:Fin 18) ⟨25,27,9,4,49,some 256⟩:=entire EarlyJoinWholeRows.cell386 EarlyJoinWholeRows.checked386
private theorem tail4_49 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 49:=join (leaf4_49) (tail4_257 needed)
private theorem leaf4_13:Done (2:Fin 18) ⟨25,27,9,4,13,some 48⟩:=entire EarlyJoinWholeRows.cell385 EarlyJoinWholeRows.checked385
private theorem tail4_13 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_49 needed)
private theorem leaf4_2:Done (2:Fin 18) ⟨25,27,9,4,2,some 12⟩:=entire EarlyJoinWholeRows.cell384 EarlyJoinWholeRows.checked384
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_13 needed)
private theorem leaf4_0:Done (2:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell383 EarlyJoinWholeRows.checked383
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (2:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell393 EarlyJoinWholeRows.checked393
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (2:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (2:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (2:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power39 (by decide) (by decide) (by decide)
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_97:Done (2:Fin 18) ⟨25,27,9,5,97,some 512⟩:=entire EarlyJoinWholeRows.cell392 EarlyJoinWholeRows.checked392
private theorem tail5_97 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 97:=join (leaf5_97) (tail5_513 needed)
private theorem leaf5_2:Done (2:Fin 18) ⟨25,27,9,5,2,some 96⟩:=entire EarlyJoinWholeRows.cell391 EarlyJoinWholeRows.checked391
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_97 needed)
private theorem leaf5_0:Done (2:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell390 EarlyJoinWholeRows.checked390
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (2:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch3Band2
end Z6969Source1124

-- Source: Research6969.EarlyJoinHighDispatch3Band3
section Z6969Source1126
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch3Band3
end Z6969Source1126

-- Source: Research6969.EarlyJoinHighDispatch3Band4
section Z6969Source1127
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch3Band4
end Z6969Source1127

-- Source: Research6969.EarlyJoinHighDispatch3Band5
section Z6969Source1128
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinHighDispatch3Band5
end Z6969Source1128

-- Source: Research6969.EarlyJoinHighDispatch3Band6
section Z6969Source1130
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_97:Done (2:Fin 18) ⟨50,63,10,1,97,none⟩:=entire EarlyJoinWholeRows.cell449 EarlyJoinWholeRows.checked449
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 1 97:=leaf1_97
private theorem leaf1_0:Done (2:Fin 18) ⟨50,63,10,1,0,some 96⟩:=entire EarlyJoinWholeRows.cell448 EarlyJoinWholeRows.checked448
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_97 needed)
private theorem leaf2_65:Done (2:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell451 EarlyJoinWholeRows.checked451
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨135,by decide⟩
private theorem tail2_61 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨134,by decide⟩
private theorem tail2_59 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨133,by decide⟩
private theorem tail2_58 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨132,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_56 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,56,some 56⟩:=needed ⟨131,by decide⟩
private theorem tail2_56 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 56:=join (leaf2_56 needed) (tail2_57 needed)
private theorem leaf2_55 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,55,some 55⟩:=needed ⟨130,by decide⟩
private theorem tail2_55 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 55:=join (leaf2_55 needed) (tail2_56 needed)
private theorem leaf2_54 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,54,some 54⟩:=needed ⟨129,by decide⟩
private theorem tail2_54 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 54:=join (leaf2_54 needed) (tail2_55 needed)
private theorem leaf2_53 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,53,some 53⟩:=needed ⟨128,by decide⟩
private theorem tail2_53 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_54 needed)
private theorem leaf2_52 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,52,some 52⟩:=needed ⟨127,by decide⟩
private theorem tail2_52 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 52:=join (leaf2_52 needed) (tail2_53 needed)
private theorem leaf2_51 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,51,some 51⟩:=needed ⟨126,by decide⟩
private theorem tail2_51 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 51:=join (leaf2_51 needed) (tail2_52 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,49,some 50⟩:=needed ⟨125,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_51 needed)
private theorem leaf2_45 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,45,some 48⟩:=needed ⟨124,by decide⟩
private theorem tail2_45 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 45:=join (leaf2_45 needed) (tail2_49 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,41,some 44⟩:=needed ⟨123,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_45 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨122,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨121,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨120,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_23 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,23,some 24⟩:=needed ⟨119,by decide⟩
private theorem tail2_23 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,21,some 22⟩:=needed ⟨118,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨117,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨116,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨115,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨114,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (2:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell450 EarlyJoinWholeRows.checked450
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (2:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell453 EarlyJoinWholeRows.checked453
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (2:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (2:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (2:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_40:Done (2:Fin 18) ⟨50,63,10,3,40,some 40⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power46 (by decide) (by decide) (by decide)
private theorem tail3_40 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 40:=join (leaf3_40) (tail3_41 needed)
private theorem leaf3_39 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,39,some 39⟩:=needed ⟨163,by decide⟩
private theorem tail3_39 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_40 needed)
private theorem leaf3_38 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,38,some 38⟩:=needed ⟨162,by decide⟩
private theorem tail3_38 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 38:=join (leaf3_38 needed) (tail3_39 needed)
private theorem leaf3_37 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,37,some 37⟩:=needed ⟨161,by decide⟩
private theorem tail3_37 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_38 needed)
private theorem leaf3_36 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,36,some 36⟩:=needed ⟨160,by decide⟩
private theorem tail3_36 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 36:=join (leaf3_36 needed) (tail3_37 needed)
private theorem leaf3_35 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,35,some 35⟩:=needed ⟨159,by decide⟩
private theorem tail3_35 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 35:=join (leaf3_35 needed) (tail3_36 needed)
private theorem leaf3_34 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,34,some 34⟩:=needed ⟨158,by decide⟩
private theorem tail3_34 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 34:=join (leaf3_34 needed) (tail3_35 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,33,some 33⟩:=needed ⟨157,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_34 needed)
private theorem leaf3_31 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨156,by decide⟩
private theorem tail3_31 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_30 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,30,some 30⟩:=needed ⟨155,by decide⟩
private theorem tail3_30 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 30:=join (leaf3_30 needed) (tail3_31 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,29,some 29⟩:=needed ⟨154,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_30 needed)
private theorem leaf3_28 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,28,some 28⟩:=needed ⟨153,by decide⟩
private theorem tail3_28 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 28:=join (leaf3_28 needed) (tail3_29 needed)
private theorem leaf3_27 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,27,some 27⟩:=needed ⟨152,by decide⟩
private theorem tail3_27 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_28 needed)
private theorem leaf3_26 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,26,some 26⟩:=needed ⟨151,by decide⟩
private theorem tail3_26 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 26:=join (leaf3_26 needed) (tail3_27 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,25,some 25⟩:=needed ⟨150,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_26 needed)
private theorem leaf3_24 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,24,some 24⟩:=needed ⟨149,by decide⟩
private theorem tail3_24 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 24:=join (leaf3_24 needed) (tail3_25 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,23,some 23⟩:=needed ⟨148,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_24 needed)
private theorem leaf3_22 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨147,by decide⟩
private theorem tail3_22 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨146,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨145,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨144,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨143,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨142,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨141,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨140,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,14,some 14⟩:=needed ⟨139,by decide⟩
private theorem tail3_14 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,13,some 13⟩:=needed ⟨138,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨137,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed3.Required):Done (2:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨136,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (2:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell452 EarlyJoinWholeRows.checked452
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed3.Required):Tail (2:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (2:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch3Band6
end Z6969Source1130

-- Source: Research6969.EarlyJoinHighDispatch3Band7
section Z6969Source1131
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch3Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed3.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinHighDispatch3Band7
end Z6969Source1131

-- Source: Research6969.EarlyJoinHighDispatchSeed3
section Z6969Source1132
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed3
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed3.Required) (s:State (2:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (2:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 2+savedRescueGrade 2) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch3Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch3Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch3Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch3Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch3Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch3Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch3Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch3Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed3
end Z6969Source1132

-- Source: Research6969.EarlyJoinHighPendingSeed4
section Z6969Source1133
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed4
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 16⟩,⟨23,24,9,3,17,some 20⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 14⟩,⟨25,27,9,3,15,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 14⟩,⟨28,32,9,3,15,some 16⟩,⟨28,32,9,3,17,some 18⟩,⟨28,32,9,3,19,some 20⟩,⟨28,32,9,3,21,some 22⟩,⟨28,32,9,3,23,some 24⟩,⟨28,32,9,3,25,some 28⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 14⟩,⟨33,40,9,3,15,some 16⟩,⟨33,40,9,3,17,some 18⟩,⟨33,40,9,3,19,some 20⟩,⟨33,40,9,3,21,some 22⟩,⟨33,40,9,3,23,some 24⟩,⟨33,40,9,3,25,some 28⟩,⟨33,40,9,3,29,some 32⟩,⟨33,40,9,3,33,some 40⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 14⟩,⟨41,49,9,3,15,some 16⟩,⟨41,49,9,3,17,some 18⟩,⟨41,49,9,3,19,some 20⟩,⟨41,49,9,3,21,some 22⟩,⟨41,49,9,3,23,some 24⟩,⟨41,49,9,3,25,some 28⟩,⟨41,49,9,3,29,some 32⟩,⟨41,49,9,3,33,some 36⟩,⟨41,49,9,3,37,some 40⟩,⟨41,49,9,3,41,some 44⟩,⟨41,49,9,3,45,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 22⟩,⟨50,63,10,2,23,some 24⟩,⟨50,63,10,2,25,some 26⟩,⟨50,63,10,2,27,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 44⟩,⟨50,63,10,2,45,some 48⟩,⟨50,63,10,2,49,some 50⟩,⟨50,63,10,2,51,some 51⟩,⟨50,63,10,2,52,some 52⟩,⟨50,63,10,2,53,some 53⟩,⟨50,63,10,2,54,some 54⟩,⟨50,63,10,2,55,some 55⟩,⟨50,63,10,2,56,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 24⟩,⟨50,63,10,3,25,some 26⟩,⟨50,63,10,3,27,some 28⟩,⟨50,63,10,3,29,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 36⟩,⟨50,63,10,3,37,some 38⟩,⟨50,63,10,3,39,some 40⟩,⟨64,650,12,1,41,some 48⟩,⟨64,650,12,1,49,some 64⟩,⟨64,650,12,2,4,some 8⟩,⟨64,650,12,2,9,some 12⟩,⟨64,650,12,2,13,some 16⟩,⟨64,650,12,2,17,some 20⟩,⟨64,650,12,2,21,some 22⟩,⟨64,650,12,2,23,some 24⟩,⟨64,650,12,2,25,some 26⟩,⟨64,650,12,2,27,some 28⟩,⟨64,650,12,2,29,some 32⟩,⟨64,650,12,2,33,some 36⟩,⟨64,650,12,2,37,some 40⟩,⟨64,650,12,2,41,some 44⟩,⟨64,650,12,2,45,some 46⟩,⟨64,650,12,2,47,some 48⟩,⟨64,650,12,2,49,some 49⟩,⟨64,650,12,2,50,some 50⟩,⟨64,650,12,2,51,some 51⟩,⟨64,650,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (3:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed4
end Z6969Source1133

-- Source: Research6969.EarlyJoinSharedGradeInvoice4
section Z6969Source1134
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice4
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 23) : Done (3 : Fin 18) r := by
  apply small r 23 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (3 : Fin 18) = 4 from rfl]
  exact EarlyJoinExtendedBills.bill4
end Research6969.EarlyJoinSharedGradeInvoice4
end Z6969Source1134

-- Source: Research6969.EarlyJoinHighDispatch4Band0
section Z6969Source1135
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed4.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (3 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice4.counted _ (by decide : 22 ≤ 23)
end Research6969.EarlyJoinHighDispatch4Band0
end Z6969Source1135

-- Source: Research6969.EarlyJoinHighDispatch4Band1
section Z6969Source1138
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band1
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (3:Fin 18) ⟨23,24,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell487 EarlyJoinWholeRows.checked487
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 1 513:=leaf1_513
private theorem leaf1_129:Done (3:Fin 18) ⟨23,24,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell486 EarlyJoinWholeRows.checked486
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (3:Fin 18) ⟨23,24,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell485 EarlyJoinWholeRows.checked485
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (3:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell493 EarlyJoinWholeRows.checked493
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (3:Fin 18) ⟨23,24,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell492 EarlyJoinWholeRows.checked492
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (3:Fin 18) ⟨23,24,9,2,65,some 256⟩:=entire EarlyJoinWholeRows.cell491 EarlyJoinWholeRows.checked491
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (3:Fin 18) ⟨23,24,9,2,33,some 64⟩:=entire EarlyJoinWholeRows.cell490 EarlyJoinWholeRows.checked490
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29:Done (3:Fin 18) ⟨23,24,9,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell489 EarlyJoinWholeRows.checked489
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨5,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,21,some 24⟩:=needed ⟨4,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨3,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨2,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨1,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨0,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (3:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell488 EarlyJoinWholeRows.checked488
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (3:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinWholeRows.cell501 EarlyJoinWholeRows.checked501
private theorem tail3_4097 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (3:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (3:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=entire EarlyJoinWholeRows.cell500 EarlyJoinWholeRows.checked500
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513:Done (3:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=entire EarlyJoinWholeRows.cell499 EarlyJoinWholeRows.checked499
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_129:Done (3:Fin 18) ⟨23,24,9,3,129,some 512⟩:=entire EarlyJoinWholeRows.cell498 EarlyJoinWholeRows.checked498
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_33:Done (3:Fin 18) ⟨23,24,9,3,33,some 128⟩:=entire EarlyJoinWholeRows.cell497 EarlyJoinWholeRows.checked497
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 33:=join (leaf3_33) (tail3_129 needed)
private theorem leaf3_21:Done (3:Fin 18) ⟨23,24,9,3,21,some 32⟩:=entire EarlyJoinWholeRows.cell496 EarlyJoinWholeRows.checked496
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 21:=join (leaf3_21) (tail3_33 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,3,17,some 20⟩:=needed ⟨8,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,3,13,some 16⟩:=needed ⟨7,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨6,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (3:Fin 18) ⟨23,24,9,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell495 EarlyJoinWholeRows.checked495
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (3:Fin 18) ⟨23,24,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell494 EarlyJoinWholeRows.checked494
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_32769:Done (3:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (3:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (3:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (3:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (3:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_257:Done (3:Fin 18) ⟨23,24,9,4,257,some 1024⟩:=entire EarlyJoinWholeRows.cell505 EarlyJoinWholeRows.checked505
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 257:=join (leaf4_257) (tail4_1025 needed)
private theorem leaf4_49:Done (3:Fin 18) ⟨23,24,9,4,49,some 256⟩:=entire EarlyJoinWholeRows.cell504 EarlyJoinWholeRows.checked504
private theorem tail4_49 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 49:=join (leaf4_49) (tail4_257 needed)
private theorem leaf4_2:Done (3:Fin 18) ⟨23,24,9,4,2,some 48⟩:=entire EarlyJoinWholeRows.cell503 EarlyJoinWholeRows.checked503
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_49 needed)
private theorem leaf4_0:Done (3:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell502 EarlyJoinWholeRows.checked502
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (3:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (3:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (3:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (3:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (3:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (3:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell509 EarlyJoinWholeRows.checked509
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (3:Fin 18) ⟨23,24,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell508 EarlyJoinWholeRows.checked508
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (3:Fin 18) ⟨23,24,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell507 EarlyJoinWholeRows.checked507
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (3:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell506 EarlyJoinWholeRows.checked506
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (3:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (3:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (3:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (3:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (3:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_257:Done (3:Fin 18) ⟨23,24,9,6,257,some 1024⟩:=entire EarlyJoinWholeRows.cell512 EarlyJoinWholeRows.checked512
private theorem tail6_257 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 257:=join (leaf6_257) (tail6_1025 needed)
private theorem leaf6_2:Done (3:Fin 18) ⟨23,24,9,6,2,some 256⟩:=entire EarlyJoinWholeRows.cell511 EarlyJoinWholeRows.checked511
private theorem tail6_2 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 2:=join (leaf6_2) (tail6_257 needed)
private theorem leaf6_0:Done (3:Fin 18) ⟨23,24,9,6,0,some 1⟩:=entire EarlyJoinWholeRows.cell510 EarlyJoinWholeRows.checked510
private theorem tail6_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (3:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinHighDispatch4Band1
end Z6969Source1138
