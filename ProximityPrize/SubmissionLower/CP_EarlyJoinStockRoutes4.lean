import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinWholeSuffix
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows9_d5ceeba1d8792db4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatch5Band3
section Z6969Source1157
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band3
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (4:Fin 18) ⟨28,32,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell687 EarlyJoinWholeRows.checked687
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 1 513:=leaf1_513
private theorem leaf1_129:Done (4:Fin 18) ⟨28,32,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell686 EarlyJoinWholeRows.checked686
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (4:Fin 18) ⟨28,32,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell685 EarlyJoinWholeRows.checked685
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_513:Done (4:Fin 18) ⟨28,32,9,2,513,none⟩:=entire EarlyJoinWholeRows.cell694 EarlyJoinWholeRows.checked694
private theorem tail2_513 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 513:=leaf2_513
private theorem leaf2_129:Done (4:Fin 18) ⟨28,32,9,2,129,some 512⟩:=entire EarlyJoinWholeRows.cell693 EarlyJoinWholeRows.checked693
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 129:=join (leaf2_129) (tail2_513 needed)
private theorem leaf2_65:Done (4:Fin 18) ⟨28,32,9,2,65,some 128⟩:=entire EarlyJoinWholeRows.cell692 EarlyJoinWholeRows.checked692
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 65:=join (leaf2_65) (tail2_129 needed)
private theorem leaf2_41:Done (4:Fin 18) ⟨28,32,9,2,41,some 64⟩:=entire EarlyJoinWholeRows.cell691 EarlyJoinWholeRows.checked691
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 41:=join (leaf2_41) (tail2_65 needed)
private theorem leaf2_33:Done (4:Fin 18) ⟨28,32,9,2,33,some 40⟩:=entire EarlyJoinWholeRows.cell690 EarlyJoinWholeRows.checked690
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (4:Fin 18) ⟨28,32,9,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell689 EarlyJoinWholeRows.checked689
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,2,25,some 28⟩:=needed ⟨13,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,2,21,some 24⟩:=needed ⟨12,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,2,17,some 20⟩:=needed ⟨11,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,2,13,some 16⟩:=needed ⟨10,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,2,9,some 12⟩:=needed ⟨9,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (4:Fin 18) ⟨28,32,9,2,0,some 8⟩ := by
  apply EarlyJoinNormalRoute.splitSeed (i:=(4:Fin 18)) 7
  · exact entire (i:=(4:Fin 18)) EarlyJoinWholeRows.cell688 EarlyJoinWholeRows.checked688
  · let b : EarlyJoinPairCell.Row := ⟨28,32,9,2,8,some 8,0,none,257319,[],[]⟩
    exact EarlyJoinPairRoute.start _ (EarlyJoinStockPairs.fromCheck
      (i:=(4:Fin 18)) (decision:=EarlyJoinStockPairs.surfaceIntersection) (row:=b) (by decide +kernel) none (by decide))
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_1025:Done (4:Fin 18) ⟨28,32,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell702 EarlyJoinWholeRows.checked702
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 1025:=leaf3_1025
private theorem leaf3_257:Done (4:Fin 18) ⟨28,32,9,3,257,some 1024⟩:=entire EarlyJoinWholeRows.cell701 EarlyJoinWholeRows.checked701
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 257:=join (leaf3_257) (tail3_1025 needed)
private theorem leaf3_129:Done (4:Fin 18) ⟨28,32,9,3,129,some 256⟩:=entire EarlyJoinWholeRows.cell700 EarlyJoinWholeRows.checked700
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_49:Done (4:Fin 18) ⟨28,32,9,3,49,some 128⟩:=entire EarlyJoinWholeRows.cell699 EarlyJoinWholeRows.checked699
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_29:Done (4:Fin 18) ⟨28,32,9,3,29,some 48⟩:=entire EarlyJoinWholeRows.cell698 EarlyJoinWholeRows.checked698
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 29:=join (leaf3_29) (tail3_49 needed)
private theorem leaf3_25:Done (4:Fin 18) ⟨28,32,9,3,25,some 28⟩:=by
  intro s eligible
  obtain ⟨gl,gh,ct,d,low,high⟩:=eligible
  by_cases first:K1_14_2_2_2_1.seedDegree s.native.poly≤27
  · exact entire (i := (4 : Fin 18)) EarlyJoinWholeRows.cell697 EarlyJoinWholeRows.checked697 s ⟨gl,gh,ct,d,low,fun v eq=>by
      change some 27=some v at eq
      have same:27=v:=Option.some.inj eq
      simpa [←same] using first⟩
  · exact entire (i := (4 : Fin 18)) EarlyJoinWholeRows.cell697b EarlyJoinWholeRows.checked697b s ⟨gl,gh,ct,d,by
      change 28≤K1_14_2_2_2_1.seedDegree s.native.poly
      omega,high⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 25:=join (leaf3_25) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,3,21,some 24⟩:=needed ⟨18,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,3,19,some 20⟩:=needed ⟨17,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,3,17,some 18⟩:=needed ⟨16,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 17:=join (leaf3_17 needed) (tail3_19 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,3,13,some 16⟩:=needed ⟨15,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨28,32,9,3,9,some 12⟩:=needed ⟨14,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (4:Fin 18) ⟨28,32,9,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell696 EarlyJoinWholeRows.checked696
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (4:Fin 18) ⟨28,32,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell695 EarlyJoinWholeRows.checked695
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_1025:Done (4:Fin 18) ⟨28,32,9,4,1025,none⟩:=entire EarlyJoinWholeRows.cell710 EarlyJoinWholeRows.checked710
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 1025:=leaf4_1025
private theorem leaf4_513:Done (4:Fin 18) ⟨28,32,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell709 EarlyJoinWholeRows.checked709
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (4:Fin 18) ⟨28,32,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell708 EarlyJoinWholeRows.checked708
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_129:Done (4:Fin 18) ⟨28,32,9,4,129,some 256⟩:=entire EarlyJoinWholeRows.cell707 EarlyJoinWholeRows.checked707
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_33:Done (4:Fin 18) ⟨28,32,9,4,33,some 128⟩:=entire EarlyJoinWholeRows.cell706 EarlyJoinWholeRows.checked706
private theorem tail4_33 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 33:=join (leaf4_33) (tail4_129 needed)
private theorem leaf4_13:Done (4:Fin 18) ⟨28,32,9,4,13,some 32⟩:=entire EarlyJoinWholeRows.cell705 EarlyJoinWholeRows.checked705
private theorem tail4_13 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 13:=join (leaf4_13) (tail4_33 needed)
private theorem leaf4_2:Done (4:Fin 18) ⟨28,32,9,4,2,some 12⟩:=entire EarlyJoinWholeRows.cell704 EarlyJoinWholeRows.checked704
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 2:=join (leaf4_2) (tail4_13 needed)
private theorem leaf4_0:Done (4:Fin 18) ⟨28,32,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell703 EarlyJoinWholeRows.checked703
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 28 32 9 4 0:=join (leaf4_0) (tail4_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed5.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (4:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
end Research6969.EarlyJoinHighDispatch5Band3
end Z6969Source1157

-- Source: Research6969.EarlyJoinHighDispatch5Band4
section Z6969Source1159
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed5.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (4:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell711 checked711) <|
      entire cell712 checked712
  · exact
      join (entire cell713 checked713) <|
      join (needed ⟨19,by decide⟩) <|
      join (needed ⟨20,by decide⟩) <|
      join (needed ⟨21,by decide⟩) <|
      join (needed ⟨22,by decide⟩) <|
      join (needed ⟨23,by decide⟩) <|
      join (needed ⟨24,by decide⟩) <|
      join (entire cell714 checked714) <|
      join (entire cell715 checked715) <|
      join (entire cell716 checked716) <|
      join (entire cell717 checked717) <|
      join (entire cell718 checked718) <|
      join (entire cell719 checked719) <|
      entire cell720 checked720
  · exact
      join (entire cell721 checked721) <|
      join (entire cell722 checked722) <|
      join (needed ⟨25,by decide⟩) <|
      join (needed ⟨26,by decide⟩) <|
      join (needed ⟨27,by decide⟩) <|
      join (needed ⟨28,by decide⟩) <|
      join (needed ⟨29,by decide⟩) <|
      join (needed ⟨30,by decide⟩) <|
      join (entire cell723 checked723) <|
      join (needed ⟨31,by decide⟩) <|
      join (entire cell724 checked724) <|
      join (entire cell725 checked725) <|
      join (entire cell726 checked726) <|
      entire cell727 checked727
  · exact
      join (entire cell728 checked728) <|
      join (entire cell729 checked729) <|
      join (entire cell730 checked730) <|
      join (entire cell731 checked731) <|
      join (entire cell732 checked732) <|
      join (entire cell733 checked733) <|
      join (entire cell734 checked734) <|
      join (entire cell735 checked735) <|
      entire cell736 checked736
end Research6969.EarlyJoinHighDispatch5Band4
end Z6969Source1159

-- Source: Research6969.EarlyJoinHighDispatch5Band5
section Z6969Source1160
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed5.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (4:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell737 checked737) <|
      entire cell738 checked738
  · exact
      join (entire cell739 checked739) <|
      join (needed ⟨32,by decide⟩) <|
      join (needed ⟨33,by decide⟩) <|
      join (needed ⟨34,by decide⟩) <|
      join (needed ⟨35,by decide⟩) <|
      join (needed ⟨36,by decide⟩) <|
      join (needed ⟨37,by decide⟩) <|
      join (entire cell740 checked740) <|
      join (entire cell741 checked741) <|
      join (entire cell742 checked742) <|
      join (needed ⟨38,by decide⟩) <|
      join (entire cell743 checked743) <|
      entire cell744 checked744
  · exact
      join (entire cell745 checked745) <|
      join (entire cell746 checked746) <|
      join (needed ⟨39,by decide⟩) <|
      join (needed ⟨40,by decide⟩) <|
      join (needed ⟨41,by decide⟩) <|
      join (needed ⟨42,by decide⟩) <|
      join (needed ⟨43,by decide⟩) <|
      join (needed ⟨44,by decide⟩) <|
      join (entire cell747 checked747) <|
      join (needed ⟨45,by decide⟩) <|
      join (needed ⟨46,by decide⟩) <|
      join (needed ⟨47,by decide⟩) <|
      join (entire cell748 checked748) <|
      entire cell749 checked749
end Research6969.EarlyJoinHighDispatch5Band5
end Z6969Source1160

-- Source: Research6969.EarlyJoinHighDispatch5Band6
section Z6969Source1161
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (4:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell751 EarlyJoinWholeRows.checked751
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (4:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell750 EarlyJoinWholeRows.checked750
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (4:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell755 EarlyJoinWholeRows.checked755
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61:Done (4:Fin 18) ⟨50,63,10,2,61,some 64⟩:=entire EarlyJoinWholeRows.cell754 EarlyJoinWholeRows.checked754
private theorem tail2_61 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 61:=join (leaf2_61) (tail2_65 needed)
private theorem leaf2_59:Done (4:Fin 18) ⟨50,63,10,2,59,some 60⟩:=entire EarlyJoinWholeRows.cell753 EarlyJoinWholeRows.checked753
private theorem tail2_59 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 59:=join (leaf2_59) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨59,by decide⟩
private theorem tail2_58 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨58,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_53 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,53,some 56⟩:=needed ⟨57,by decide⟩
private theorem tail2_53 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_57 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,49,some 52⟩:=needed ⟨56,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_53 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨55,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨54,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨53,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨52,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨51,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨50,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨49,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨48,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (4:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell752 EarlyJoinWholeRows.checked752
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (4:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell758 EarlyJoinWholeRows.checked758
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (4:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (4:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (4:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_37 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,37,some 40⟩:=needed ⟨70,by decide⟩
private theorem tail3_37 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_41 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,33,some 36⟩:=needed ⟨69,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_37 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,29,some 32⟩:=needed ⟨68,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,25,some 28⟩:=needed ⟨67,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,23,some 24⟩:=needed ⟨66,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,21,some 22⟩:=needed ⟨65,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_23 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,19,some 20⟩:=needed ⟨64,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,17,some 18⟩:=needed ⟨63,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_19 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,15,some 16⟩:=needed ⟨62,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_17 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,13,some 14⟩:=needed ⟨61,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed5.Required):Done (4:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨60,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (4:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell757 EarlyJoinWholeRows.checked757
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (4:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell756 EarlyJoinWholeRows.checked756
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed5.Required):Tail (4:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed5.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (4:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch5Band6
end Z6969Source1161

-- Source: Research6969.EarlyJoinHighDispatch5Band7
section Z6969Source1162
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch5Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed5.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (4:Fin 18) 64 654 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell759 checked759) <|
      entire cell760 checked760
  · exact
      join (entire cell761 checked761) <|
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
      entire cell762 checked762
end Research6969.EarlyJoinHighDispatch5Band7
end Z6969Source1162

-- Source: Research6969.EarlyJoinHighDispatchSeed5
section Z6969Source1163
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed5
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed5.Required) (s:State (4:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (4:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 4+savedRescueGrade 4) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch5Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch5Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch5Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch5Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch5Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch5Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch5Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch5Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed5
end Z6969Source1163

-- Source: Research6969.EarlyJoinHighPendingSeed6
section Z6969Source1164
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed6
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 16⟩,⟨25,27,9,3,17,some 20⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 16⟩,⟨28,32,9,3,17,some 20⟩,⟨28,32,9,3,21,some 24⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 16⟩,⟨33,40,9,3,17,some 20⟩,⟨33,40,9,3,21,some 24⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 16⟩,⟨41,49,9,3,17,some 20⟩,⟨41,49,9,3,21,some 24⟩,⟨41,49,9,3,33,some 40⟩,⟨41,49,9,3,41,some 48⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 56⟩,⟨50,63,10,2,57,some 60⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 16⟩,⟨50,63,10,3,17,some 18⟩,⟨50,63,10,3,19,some 20⟩,⟨50,63,10,3,21,some 24⟩,⟨50,63,10,3,25,some 28⟩,⟨50,63,10,3,29,some 32⟩,⟨50,63,10,3,33,some 40⟩,⟨64,654,12,2,9,some 12⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 22⟩,⟨64,654,12,2,23,some 23⟩,⟨64,654,12,2,24,some 24⟩,⟨64,654,12,2,25,some 26⟩,⟨64,654,12,2,27,some 28⟩,⟨64,654,12,2,29,some 30⟩,⟨64,654,12,2,31,some 32⟩,⟨64,654,12,2,33,some 36⟩,⟨64,654,12,2,37,some 38⟩,⟨64,654,12,2,39,some 40⟩,⟨64,654,12,2,41,some 42⟩,⟨64,654,12,2,43,some 44⟩,⟨64,654,12,2,45,some 46⟩,⟨64,654,12,2,47,some 47⟩,⟨64,654,12,2,48,some 48⟩,⟨64,654,12,2,49,some 49⟩,⟨64,654,12,2,50,some 50⟩,⟨64,654,12,2,51,some 51⟩,⟨64,654,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (5:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed6
end Z6969Source1164

-- Source: Research6969.EarlyJoinSharedGradeInvoice6
section Z6969Source1165
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 25) : Done (5 : Fin 18) r := by
  apply small r 25 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (5 : Fin 18) = 6 from rfl]
  exact EarlyJoinExtendedBills.bill6
end Research6969.EarlyJoinSharedGradeInvoice6
end Z6969Source1165

-- Source: Research6969.EarlyJoinHighDispatch6Band0
section Z6969Source1166
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed6.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (5 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice6.counted _ (by decide : 22 ≤ 25)
end Research6969.EarlyJoinHighDispatch6Band0
end Z6969Source1166

-- Source: Research6969.EarlyJoinHighDispatch6Band1
section Z6969Source1167
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed6.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (5 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice6.counted _ (by decide : 24 ≤ 25)
end Research6969.EarlyJoinHighDispatch6Band1
end Z6969Source1167

-- Source: Research6969.EarlyJoinHighDispatch6Band2
section Z6969Source1170
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (5:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell816 EarlyJoinWholeRows.checked816
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (5:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell815 EarlyJoinWholeRows.checked815
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (5:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell814 EarlyJoinWholeRows.checked814
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (5:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell822 EarlyJoinWholeRows.checked822
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (5:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell821 EarlyJoinWholeRows.checked821
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (5:Fin 18) ⟨25,27,9,2,65,some 256⟩:=entire EarlyJoinWholeRows.cell820 EarlyJoinWholeRows.checked820
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (5:Fin 18) ⟨25,27,9,2,33,some 64⟩:=entire EarlyJoinWholeRows.cell819 EarlyJoinWholeRows.checked819
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29:Done (5:Fin 18) ⟨25,27,9,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell818 EarlyJoinWholeRows.checked818
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨4,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨3,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨2,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨1,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨0,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (5:Fin 18) ⟨25,27,9,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell817 EarlyJoinWholeRows.checked817
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_1025:Done (5:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell829 EarlyJoinWholeRows.checked829
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (5:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=entire EarlyJoinWholeRows.cell828 EarlyJoinWholeRows.checked828
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_97:Done (5:Fin 18) ⟨25,27,9,3,97,some 512⟩:=entire EarlyJoinWholeRows.cell827 EarlyJoinWholeRows.checked827
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 97:=join (leaf3_97) (tail3_513 needed)
private theorem leaf3_29:Done (5:Fin 18) ⟨25,27,9,3,29,some 96⟩:=entire EarlyJoinWholeRows.cell826 EarlyJoinWholeRows.checked826
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 29:=join (leaf3_29) (tail3_97 needed)
private theorem leaf3_21:Done (5:Fin 18) ⟨25,27,9,3,21,some 28⟩:=entire EarlyJoinWholeRows.cell825 EarlyJoinWholeRows.checked825
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 21:=join (leaf3_21) (tail3_29 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,3,17,some 20⟩:=needed ⟨7,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,3,13,some 16⟩:=needed ⟨6,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨5,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (5:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell824 EarlyJoinWholeRows.checked824
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (5:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell823 EarlyJoinWholeRows.checked823
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (5:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell836 EarlyJoinWholeRows.checked836
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (5:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=entire EarlyJoinWholeRows.cell835 EarlyJoinWholeRows.checked835
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (5:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell834 EarlyJoinWholeRows.checked834
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (5:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell833 EarlyJoinWholeRows.checked833
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_41:Done (5:Fin 18) ⟨25,27,9,4,41,some 256⟩:=entire EarlyJoinWholeRows.cell832 EarlyJoinWholeRows.checked832
private theorem tail4_41 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 4 41:=join (leaf4_41) (tail4_257 needed)
private theorem leaf4_2:Done (5:Fin 18) ⟨25,27,9,4,2,some 40⟩:=entire EarlyJoinWholeRows.cell831 EarlyJoinWholeRows.checked831
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_41 needed)
private theorem leaf4_0:Done (5:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell830 EarlyJoinWholeRows.checked830
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (5:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell841 EarlyJoinWholeRows.checked841
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (5:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (5:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (5:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell840 EarlyJoinWholeRows.checked840
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (5:Fin 18) ⟨25,27,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell839 EarlyJoinWholeRows.checked839
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (5:Fin 18) ⟨25,27,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell838 EarlyJoinWholeRows.checked838
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (5:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell837 EarlyJoinWholeRows.checked837
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed6.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (5:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch6Band2
end Z6969Source1170

-- Source: Research6969.EarlyJoinHighDispatch6Band3
section Z6969Source1172
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed6.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (5:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell842 checked842) <|
      join (entire cell843 checked843) <|
      entire cell844 checked844
  · exact
      join (entire cell845 checked845) <|
      join (needed ⟨8,by decide⟩) <|
      join (needed ⟨9,by decide⟩) <|
      join (needed ⟨10,by decide⟩) <|
      join (needed ⟨11,by decide⟩) <|
      join (needed ⟨12,by decide⟩) <|
      join (entire cell846 checked846) <|
      join (entire cell847 checked847) <|
      join (entire cell848 checked848) <|
      join (entire cell849 checked849) <|
      entire cell850 checked850
  · exact
      join (entire cell851 checked851) <|
      join (entire cell852 checked852) <|
      join (needed ⟨13,by decide⟩) <|
      join (needed ⟨14,by decide⟩) <|
      join (needed ⟨15,by decide⟩) <|
      join (needed ⟨16,by decide⟩) <|
      join (entire cell853 checked853) <|
      join (entire cell854 checked854) <|
      join (entire cell855 checked855) <|
      join (entire cell856 checked856) <|
      entire cell857 checked857
  · exact
      join (entire cell858 checked858) <|
      join (entire cell859 checked859) <|
      join (entire cell860 checked860) <|
      join (entire cell861 checked861) <|
      join (entire cell862 checked862) <|
      join (entire cell863 checked863) <|
      join (entire cell864 checked864) <|
      entire cell865 checked865
end Research6969.EarlyJoinHighDispatch6Band3
end Z6969Source1172
