import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes2
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows0_e454991c8555949c
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows9_d5ceeba1d8792db4
import ProximityPrize.SubmissionLower.CP_EarlyJoinPairInvoices
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
set_option Elab.async false

-- merge9 module CP_EarlyJoinStockRoutes3
section Merged_CP_EarlyJoinStockRoutes3

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatch4Band2
section Z6969Source1139
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (3:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell515 EarlyJoinWholeRows.checked515
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (3:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell514 EarlyJoinWholeRows.checked514
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (3:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell513 EarlyJoinWholeRows.checked513
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_513:Done (3:Fin 18) ⟨25,27,9,2,513,none⟩:=entire EarlyJoinWholeRows.cell521 EarlyJoinWholeRows.checked521
private theorem tail2_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 513:=leaf2_513
private theorem leaf2_129:Done (3:Fin 18) ⟨25,27,9,2,129,some 512⟩:=entire EarlyJoinWholeRows.cell520 EarlyJoinWholeRows.checked520
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_513 needed)
private theorem leaf2_49:Done (3:Fin 18) ⟨25,27,9,2,49,some 128⟩:=entire EarlyJoinWholeRows.cell519 EarlyJoinWholeRows.checked519
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 49:=join (leaf2_49) (tail2_129 needed)
private theorem leaf2_33:Done (3:Fin 18) ⟨25,27,9,2,33,some 48⟩:=entire EarlyJoinWholeRows.cell518 EarlyJoinWholeRows.checked518
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29:Done (3:Fin 18) ⟨25,27,9,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell517 EarlyJoinWholeRows.checked517
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨14,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨13,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨12,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨11,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨10,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨9,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (3:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell516 EarlyJoinWholeRows.checked516
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (3:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell528 EarlyJoinWholeRows.checked528
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (3:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=entire EarlyJoinWholeRows.cell527 EarlyJoinWholeRows.checked527
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_129:Done (3:Fin 18) ⟨25,27,9,3,129,some 512⟩:=entire EarlyJoinWholeRows.cell526 EarlyJoinWholeRows.checked526
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_49:Done (3:Fin 18) ⟨25,27,9,3,49,some 128⟩:=entire EarlyJoinWholeRows.cell525 EarlyJoinWholeRows.checked525
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_25:Done (3:Fin 18) ⟨25,27,9,3,25,some 48⟩:=entire EarlyJoinWholeRows.cell524 EarlyJoinWholeRows.checked524
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 25:=join (leaf3_25) (tail3_49 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨21,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,19,some 20⟩:=needed ⟨20,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨19,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨18,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,15,some 16⟩:=needed ⟨17,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_17 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,13,some 14⟩:=needed ⟨16,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨15,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (3:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell523 EarlyJoinWholeRows.checked523
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (3:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell522 EarlyJoinWholeRows.checked522
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (3:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell535 EarlyJoinWholeRows.checked535
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (3:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (3:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell534 EarlyJoinWholeRows.checked534
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (3:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell533 EarlyJoinWholeRows.checked533
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_65:Done (3:Fin 18) ⟨25,27,9,4,65,some 256⟩:=entire EarlyJoinWholeRows.cell532 EarlyJoinWholeRows.checked532
private theorem tail4_65 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 65:=join (leaf4_65) (tail4_257 needed)
private theorem leaf4_13:Done (3:Fin 18) ⟨25,27,9,4,13,some 64⟩:=entire EarlyJoinWholeRows.cell531 EarlyJoinWholeRows.checked531
private theorem tail4_13 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_65 needed)
private theorem leaf4_2:Done (3:Fin 18) ⟨25,27,9,4,2,some 12⟩:=entire EarlyJoinWholeRows.cell530 EarlyJoinWholeRows.checked530
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_13 needed)
private theorem leaf4_0:Done (3:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell529 EarlyJoinWholeRows.checked529
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (3:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell540 EarlyJoinWholeRows.checked540
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (3:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (3:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (3:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell539 EarlyJoinWholeRows.checked539
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_97:Done (3:Fin 18) ⟨25,27,9,5,97,some 512⟩:=entire EarlyJoinWholeRows.cell538 EarlyJoinWholeRows.checked538
private theorem tail5_97 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 97:=join (leaf5_97) (tail5_513 needed)
private theorem leaf5_2:Done (3:Fin 18) ⟨25,27,9,5,2,some 96⟩:=entire EarlyJoinWholeRows.cell537 EarlyJoinWholeRows.checked537
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_97 needed)
private theorem leaf5_0:Done (3:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell536 EarlyJoinWholeRows.checked536
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (3:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch4Band2
end Z6969Source1139

-- Source: Research6969.EarlyJoinHighDispatch4Band3
section Z6969Source1141
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch4Band3
end Z6969Source1141

-- Source: Research6969.EarlyJoinHighDispatch4Band4
section Z6969Source1143
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch4Band4
end Z6969Source1143

-- Source: Research6969.EarlyJoinHighDispatch4Band5
section Z6969Source1144
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinHighDispatch4Band5
end Z6969Source1144

-- Source: Research6969.EarlyJoinHighDispatch4Band6
section Z6969Source1145
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (3:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell600 EarlyJoinWholeRows.checked600
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (3:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell599 EarlyJoinWholeRows.checked599
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (3:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell602 EarlyJoinWholeRows.checked602
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨102,by decide⟩
private theorem tail2_61 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨101,by decide⟩
private theorem tail2_59 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨100,by decide⟩
private theorem tail2_58 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨99,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_56 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,56,some 56⟩:=needed ⟨98,by decide⟩
private theorem tail2_56 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 56:=join (leaf2_56 needed) (tail2_57 needed)
private theorem leaf2_55 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,55,some 55⟩:=needed ⟨97,by decide⟩
private theorem tail2_55 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 55:=join (leaf2_55 needed) (tail2_56 needed)
private theorem leaf2_54 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,54,some 54⟩:=needed ⟨96,by decide⟩
private theorem tail2_54 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 54:=join (leaf2_54 needed) (tail2_55 needed)
private theorem leaf2_53 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,53,some 53⟩:=needed ⟨95,by decide⟩
private theorem tail2_53 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_54 needed)
private theorem leaf2_52 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,52,some 52⟩:=needed ⟨94,by decide⟩
private theorem tail2_52 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 52:=join (leaf2_52 needed) (tail2_53 needed)
private theorem leaf2_51 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,51,some 51⟩:=needed ⟨93,by decide⟩
private theorem tail2_51 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 51:=join (leaf2_51 needed) (tail2_52 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,49,some 50⟩:=needed ⟨92,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_51 needed)
private theorem leaf2_45 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,45,some 48⟩:=needed ⟨91,by decide⟩
private theorem tail2_45 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 45:=join (leaf2_45 needed) (tail2_49 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,41,some 44⟩:=needed ⟨90,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_45 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨89,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨88,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_27 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,27,some 28⟩:=needed ⟨87,by decide⟩
private theorem tail2_27 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 27:=join (leaf2_27 needed) (tail2_29 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,25,some 26⟩:=needed ⟨86,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_27 needed)
private theorem leaf2_23 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,23,some 24⟩:=needed ⟨85,by decide⟩
private theorem tail2_23 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 23:=join (leaf2_23 needed) (tail2_25 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,21,some 22⟩:=needed ⟨84,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_23 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨83,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨82,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨81,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨80,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (3:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell601 EarlyJoinWholeRows.checked601
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (3:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell604 EarlyJoinWholeRows.checked604
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (3:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (3:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (3:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_39 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,39,some 40⟩:=needed ⟨121,by decide⟩
private theorem tail3_39 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_41 needed)
private theorem leaf3_37 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,37,some 38⟩:=needed ⟨120,by decide⟩
private theorem tail3_37 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_39 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,33,some 36⟩:=needed ⟨119,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_37 needed)
private theorem leaf3_31 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨118,by decide⟩
private theorem tail3_31 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,29,some 30⟩:=needed ⟨117,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_31 needed)
private theorem leaf3_27 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,27,some 28⟩:=needed ⟨116,by decide⟩
private theorem tail3_27 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,25,some 26⟩:=needed ⟨115,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,23,some 24⟩:=needed ⟨114,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨113,by decide⟩
private theorem tail3_22 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨112,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨111,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨110,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨109,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨108,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨107,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨106,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,13,some 14⟩:=needed ⟨105,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨104,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed4.Required):Done (3:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨103,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_0:Done (3:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell603 EarlyJoinWholeRows.checked603
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed4.Required):Tail (3:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (3:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch4Band6
end Z6969Source1145

-- Source: Research6969.EarlyJoinHighDispatch4Band7
section Z6969Source1147
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch4Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed4.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinHighDispatch4Band7
end Z6969Source1147

-- Source: Research6969.EarlyJoinHighDispatchSeed4
section Z6969Source1148
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed4
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed4.Required) (s:State (3:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (3:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 3+savedRescueGrade 3) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch4Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch4Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch4Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch4Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch4Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch4Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch4Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch4Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed4
end Z6969Source1148

-- Source: Research6969.EarlyJoinHighPendingSeed5
section Z6969Source1149
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed5
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 16⟩,⟨25,27,9,3,17,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 16⟩,⟨28,32,9,3,17,some 18⟩,⟨28,32,9,3,19,some 20⟩,⟨28,32,9,3,21,some 24⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 16⟩,⟨33,40,9,3,17,some 18⟩,⟨33,40,9,3,19,some 20⟩,⟨33,40,9,3,21,some 24⟩,⟨33,40,9,3,25,some 28⟩,⟨33,40,9,3,33,some 40⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 16⟩,⟨41,49,9,3,17,some 18⟩,⟨41,49,9,3,19,some 20⟩,⟨41,49,9,3,21,some 24⟩,⟨41,49,9,3,25,some 28⟩,⟨41,49,9,3,33,some 40⟩,⟨41,49,9,3,41,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 52⟩,⟨50,63,10,2,53,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 14⟩,⟨50,63,10,3,15,some 16⟩,⟨50,63,10,3,17,some 18⟩,⟨50,63,10,3,19,some 20⟩,⟨50,63,10,3,21,some 22⟩,⟨50,63,10,3,23,some 24⟩,⟨50,63,10,3,25,some 28⟩,⟨50,63,10,3,29,some 32⟩,⟨50,63,10,3,33,some 36⟩,⟨50,63,10,3,37,some 40⟩,⟨64,654,12,2,4,some 8⟩,⟨64,654,12,2,9,some 12⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 22⟩,⟨64,654,12,2,23,some 24⟩,⟨64,654,12,2,25,some 26⟩,⟨64,654,12,2,27,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 36⟩,⟨64,654,12,2,37,some 40⟩,⟨64,654,12,2,41,some 44⟩,⟨64,654,12,2,45,some 46⟩,⟨64,654,12,2,47,some 47⟩,⟨64,654,12,2,48,some 48⟩,⟨64,654,12,2,49,some 49⟩,⟨64,654,12,2,50,some 50⟩,⟨64,654,12,2,51,some 51⟩,⟨64,654,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (4:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed5
end Z6969Source1149

-- Source: Research6969.EarlyJoinSharedGradeInvoice5
section Z6969Source1150
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice5
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 24) : Done (4 : Fin 18) r := by
  apply small r 24 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (4 : Fin 18) = 5 from rfl]
  exact EarlyJoinExtendedBills.bill5
end Research6969.EarlyJoinSharedGradeInvoice5
end Z6969Source1150

-- Source: Research6969.EarlyJoinHighDispatch5Band0
section Z6969Source1151
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed5.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (4 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice5.counted _ (by decide : 22 ≤ 24)
end Research6969.EarlyJoinHighDispatch5Band0
end Z6969Source1151

-- Source: Research6969.EarlyJoinHighDispatch5Band1
section Z6969Source1152
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed5.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (4 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice5.counted _ (by decide : 24 ≤ 24)
end Research6969.EarlyJoinHighDispatch5Band1
end Z6969Source1152

-- Source: Research6969.EarlyJoinHighDispatch5Band2
section Z6969Source1155
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (4:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell661 EarlyJoinWholeRows.checked661
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (4:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell660 EarlyJoinWholeRows.checked660
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (4:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell659 EarlyJoinWholeRows.checked659
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (4:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell667 EarlyJoinWholeRows.checked667
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (4:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell666 EarlyJoinWholeRows.checked666
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (4:Fin 18) ⟨25,27,9,2,65,some 256⟩:=entire EarlyJoinWholeRows.cell665 EarlyJoinWholeRows.checked665
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (4:Fin 18) ⟨25,27,9,2,33,some 64⟩:=entire EarlyJoinWholeRows.cell664 EarlyJoinWholeRows.checked664
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29:Done (4:Fin 18) ⟨25,27,9,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell663 EarlyJoinWholeRows.checked663
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨4,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨3,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨2,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨1,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨0,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (4:Fin 18) ⟨25,27,9,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell662 EarlyJoinWholeRows.checked662
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_1025:Done (4:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell673 EarlyJoinWholeRows.checked673
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_257:Done (4:Fin 18) ⟨25,27,9,3,257,some 1024⟩:=entire EarlyJoinWholeRows.cell672 EarlyJoinWholeRows.checked672
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_1025 needed)
private theorem leaf3_49:Done (4:Fin 18) ⟨25,27,9,3,49,some 256⟩:=entire EarlyJoinWholeRows.cell671 EarlyJoinWholeRows.checked671
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_257 needed)
private theorem leaf3_25:Done (4:Fin 18) ⟨25,27,9,3,25,some 48⟩:=entire EarlyJoinWholeRows.cell670 EarlyJoinWholeRows.checked670
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 25:=join (leaf3_25) (tail3_49 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨8,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,17,some 20⟩:=needed ⟨7,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,13,some 16⟩:=needed ⟨6,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨5,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (4:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell669 EarlyJoinWholeRows.checked669
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (4:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell668 EarlyJoinWholeRows.checked668
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (4:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell679 EarlyJoinWholeRows.checked679
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (4:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (4:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell678 EarlyJoinWholeRows.checked678
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_129:Done (4:Fin 18) ⟨25,27,9,4,129,some 512⟩:=entire EarlyJoinWholeRows.cell677 EarlyJoinWholeRows.checked677
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 129:=join (leaf4_129) (tail4_513 needed)
private theorem leaf4_29:Done (4:Fin 18) ⟨25,27,9,4,29,some 128⟩:=entire EarlyJoinWholeRows.cell676 EarlyJoinWholeRows.checked676
private theorem tail4_29 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 29:=join (leaf4_29) (tail4_129 needed)
private theorem leaf4_2:Done (4:Fin 18) ⟨25,27,9,4,2,some 28⟩:=entire EarlyJoinWholeRows.cell675 EarlyJoinWholeRows.checked675
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_29 needed)
private theorem leaf4_0:Done (4:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell674 EarlyJoinWholeRows.checked674
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (4:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell684 EarlyJoinWholeRows.checked684
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (4:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (4:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (4:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell683 EarlyJoinWholeRows.checked683
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (4:Fin 18) ⟨25,27,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell682 EarlyJoinWholeRows.checked682
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (4:Fin 18) ⟨25,27,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell681 EarlyJoinWholeRows.checked681
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (4:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell680 EarlyJoinWholeRows.checked680
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed5.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (4:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch5Band2
end Z6969Source1155

end Merged_CP_EarlyJoinStockRoutes3

-- merge9 module CP_EarlyJoinWholeSuffix
section Merged_CP_EarlyJoinWholeSuffix

set_option Elab.async false

namespace Research6969.EarlyJoinWholeRows
open EarlyJoinCertifiedCell EarlyJoinMeasuredChoices
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def cell1138b : Row := ⟨25,27,9,3,20,some 20,[test856],.surface⟩
theorem checked1138b : cell1138b.check EarlyJoinBooks.primary8 EarlyJoinBooks.rescue8 :=
  EarlyJoinFastCell.checked (by decide +kernel)
def cell1540b : Row := ⟨50,63,10,3,32,some 32,[test1005],.surface⟩
theorem checked1540b : cell1540b.check EarlyJoinBooks.primary10 EarlyJoinBooks.rescue10 :=
  EarlyJoinFastCell.checked (by decide +kernel)
def cell697b : Row := ⟨28,32,9,3,28,some 28,[test939],.marked⟩
theorem checked697b : cell697b.check EarlyJoinBooks.primary5 EarlyJoinBooks.rescue5 :=
  EarlyJoinFastCell.checked (by decide +kernel)
end Research6969.EarlyJoinWholeRows
end Merged_CP_EarlyJoinWholeSuffix
