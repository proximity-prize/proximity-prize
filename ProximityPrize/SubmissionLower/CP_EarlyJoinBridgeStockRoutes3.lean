import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes2
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeWholeRows0_7c0c3157233c3fec
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeWholeSuffix

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHighDispatch7Band5
section Z6969Source1190
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch7Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (6:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1046 checked1046) <|
      entire cell1047 checked1047
  · exact
      join (entire cell1048 checked1048) <|
      join (needed ⟨25,by decide⟩) <|
      join (needed ⟨26,by decide⟩) <|
      join (needed ⟨27,by decide⟩) <|
      join (needed ⟨28,by decide⟩) <|
      join (needed ⟨29,by decide⟩) <|
      join (entire cell1049 checked1049) <|
      join (entire cell1050 checked1050) <|
      join (entire cell1051 checked1051) <|
      join (needed ⟨30,by decide⟩) <|
      join (entire cell1052 checked1052) <|
      entire cell1053 checked1053
  · exact
      join (entire cell1054 checked1054) <|
      join (entire cell1055 checked1055) <|
      join (needed ⟨31,by decide⟩) <|
      join (needed ⟨32,by decide⟩) <|
      join (needed ⟨33,by decide⟩) <|
      join (needed ⟨34,by decide⟩) <|
      join (entire cell1056 checked1056) <|
      join (entire cell1057 checked1057) <|
      join (needed ⟨35,by decide⟩) <|
      join (needed ⟨36,by decide⟩) <|
      join (entire cell1058 checked1058) <|
      join (entire cell1059 checked1059) <|
      entire cell1060 checked1060
end Research6969.EarlyJoinBridgeHighDispatch7Band5
end Z6969Source1190

-- Source: Research6969.EarlyJoinBridgeHighDispatch7Band6
section Z6969Source1191
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch7Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (6:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1062 EarlyJoinBridgeWholeRows.checked1062
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (6:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1061 EarlyJoinBridgeWholeRows.checked1061
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (6:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell1067 EarlyJoinBridgeWholeRows.checked1067
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61:Done (6:Fin 18) ⟨50,63,10,2,61,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell1066 EarlyJoinBridgeWholeRows.checked1066
private theorem tail2_61 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 61:=join (leaf2_61) (tail2_65 needed)
private theorem leaf2_57 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,57,some 60⟩:=needed ⟨44,by decide⟩
private theorem tail2_57 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_61 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,49,some 56⟩:=needed ⟨43,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_57 needed)
private theorem leaf2_41 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨42,by decide⟩
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33:Done (6:Fin 18) ⟨50,63,10,2,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1065 EarlyJoinBridgeWholeRows.checked1065
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (6:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1064 EarlyJoinBridgeWholeRows.checked1064
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨41,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨40,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨39,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨38,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨37,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (6:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1063 EarlyJoinBridgeWholeRows.checked1063
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (6:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell1071 EarlyJoinBridgeWholeRows.checked1071
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (6:Fin 18) ⟨50,63,10,3,65,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell1070 EarlyJoinBridgeWholeRows.checked1070
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (6:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (6:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,33,some 40⟩:=needed ⟨51,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,29,some 32⟩:=needed ⟨50,by decide⟩
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,25,some 28⟩:=needed ⟨49,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,21,some 24⟩:=needed ⟨48,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,17,some 20⟩:=needed ⟨47,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,13,some 16⟩:=needed ⟨46,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨45,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (6:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1069 EarlyJoinBridgeWholeRows.checked1069
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (6:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1068 EarlyJoinBridgeWholeRows.checked1068
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (6:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch7Band6
end Z6969Source1191

-- Source: Research6969.EarlyJoinBridgeHighDispatch7Band7
section Z6969Source1192
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch7Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (6:Fin 18) 64 706 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1072 checked1072) <|
      entire cell1073 checked1073
  · exact
      join (entire cell1074 checked1074) <|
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
      join (needed ⟨64,by decide⟩) <|
      join (needed ⟨65,by decide⟩) <|
      join (needed ⟨66,by decide⟩) <|
      join (needed ⟨67,by decide⟩) <|
      join (needed ⟨68,by decide⟩) <|
      entire cell1075 checked1075
end Research6969.EarlyJoinBridgeHighDispatch7Band7
end Z6969Source1192

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed7
section Z6969Source1193
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed7.Required) (s:State (6:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (6:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 6+savedRescueGrade 6) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch7Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch7Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch7Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch7Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch7Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch7Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch7Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch7Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed7
end Z6969Source1193

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed8
section Z6969Source1194
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed8
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,3,17,some 20⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,3,17,some 20⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,17,some 20⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 56⟩,⟨50,63,10,2,57,some 64⟩,⟨50,63,10,3,13,some 16⟩,⟨50,63,10,3,17,some 20⟩,⟨50,63,10,3,21,some 24⟩,⟨50,63,10,3,33,some 40⟩,⟨64,722,12,2,9,some 12⟩,⟨64,722,12,2,13,some 16⟩,⟨64,722,12,2,17,some 20⟩,⟨64,722,12,2,21,some 24⟩,⟨64,722,12,2,25,some 28⟩,⟨64,722,12,2,29,some 32⟩,⟨64,722,12,2,33,some 36⟩,⟨64,722,12,2,37,some 40⟩,⟨64,722,12,2,41,some 44⟩,⟨64,722,12,2,45,some 48⟩,⟨64,722,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (7:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed8
end Z6969Source1194

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice8
section Z6969Source1195
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice8
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 26) : Done (7 : Fin 18) r := by
  apply small r 26 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (7 : Fin 18) = 8 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill8
end Research6969.EarlyJoinBridgeSharedGradeInvoice8
end Z6969Source1195

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band0
section Z6969Source1196
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed8.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (7 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice8.counted _ (by decide : 22 ≤ 26)
end Research6969.EarlyJoinBridgeHighDispatch8Band0
end Z6969Source1196

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band1
section Z6969Source1197
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band1
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed8.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (7 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice8.counted _ (by decide : 24 ≤ 26)
end Research6969.EarlyJoinBridgeHighDispatch8Band1
end Z6969Source1197

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band2
section Z6969Source1200
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band2
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_1025:Done (7:Fin 18) ⟨25,27,9,1,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell1128 EarlyJoinBridgeWholeRows.checked1128
private theorem tail1_1025 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 1 1025:=leaf1_1025
private theorem leaf1_129:Done (7:Fin 18) ⟨25,27,9,1,129,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell1127 EarlyJoinBridgeWholeRows.checked1127
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_1025 needed)
private theorem leaf1_0:Done (7:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1126 EarlyJoinBridgeWholeRows.checked1126
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_513:Done (7:Fin 18) ⟨25,27,9,2,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell1133 EarlyJoinBridgeWholeRows.checked1133
private theorem tail2_513 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 513:=leaf2_513
private theorem leaf2_129:Done (7:Fin 18) ⟨25,27,9,2,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell1132 EarlyJoinBridgeWholeRows.checked1132
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_513 needed)
private theorem leaf2_41:Done (7:Fin 18) ⟨25,27,9,2,41,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1131 EarlyJoinBridgeWholeRows.checked1131
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 41:=join (leaf2_41) (tail2_129 needed)
private theorem leaf2_29:Done (7:Fin 18) ⟨25,27,9,2,29,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1130 EarlyJoinBridgeWholeRows.checked1130
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_41 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨4,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨3,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨2,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨1,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨0,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (7:Fin 18) ⟨25,27,9,2,0,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1129 EarlyJoinBridgeWholeRows.checked1129
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_1025:Done (7:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell1142 EarlyJoinBridgeWholeRows.checked1142
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_257:Done (7:Fin 18) ⟨25,27,9,3,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell1141 EarlyJoinBridgeWholeRows.checked1141
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_1025 needed)
private theorem leaf3_41:Done (7:Fin 18) ⟨25,27,9,3,41,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell1140 EarlyJoinBridgeWholeRows.checked1140
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 41:=join (leaf3_41) (tail3_257 needed)
private theorem leaf3_21:Done (7:Fin 18) ⟨25,27,9,3,21,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1139 EarlyJoinBridgeWholeRows.checked1139
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 21:=join (leaf3_21) (tail3_41 needed)
private theorem leaf3_17:Done (7:Fin 18) ⟨25,27,9,3,17,some 20⟩:=
  EarlyJoinBridgeNormalRoute.splitSeed 19 (entire EarlyJoinBridgeWholeRows.cell1138 EarlyJoinBridgeWholeRows.checked1138) (entire EarlyJoinBridgeWholeRows.cell1138b EarlyJoinBridgeWholeRows.checked1138b)
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 17:=join (leaf3_17) (tail3_21 needed)
private theorem leaf3_13:Done (7:Fin 18) ⟨25,27,9,3,13,some 16⟩:=entire EarlyJoinBridgeWholeRows.cell1137 EarlyJoinBridgeWholeRows.checked1137
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_9:Done (7:Fin 18) ⟨25,27,9,3,9,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1136 EarlyJoinBridgeWholeRows.checked1136
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (7:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1135 EarlyJoinBridgeWholeRows.checked1135
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (7:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1134 EarlyJoinBridgeWholeRows.checked1134
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (7:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinBridgeWholeRows.cell1148 EarlyJoinBridgeWholeRows.checked1148
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (7:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=entire EarlyJoinBridgeWholeRows.cell1147 EarlyJoinBridgeWholeRows.checked1147
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (7:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell1146 EarlyJoinBridgeWholeRows.checked1146
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_65:Done (7:Fin 18) ⟨25,27,9,4,65,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell1145 EarlyJoinBridgeWholeRows.checked1145
private theorem tail4_65 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 65:=join (leaf4_65) (tail4_513 needed)
private theorem leaf4_4:Done (7:Fin 18) ⟨25,27,9,4,4,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell1144 EarlyJoinBridgeWholeRows.checked1144
private theorem tail4_4 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 4:=join (leaf4_4) (tail4_65 needed)
private theorem leaf4_0:Done (7:Fin 18) ⟨25,27,9,4,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1143 EarlyJoinBridgeWholeRows.checked1143
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_4 needed)
private theorem leaf5_4097:Done (7:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell1153 EarlyJoinBridgeWholeRows.checked1153
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (7:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (7:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (7:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell1152 EarlyJoinBridgeWholeRows.checked1152
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (7:Fin 18) ⟨25,27,9,5,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell1151 EarlyJoinBridgeWholeRows.checked1151
private theorem tail5_129 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (7:Fin 18) ⟨25,27,9,5,2,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1150 EarlyJoinBridgeWholeRows.checked1150
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (7:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell1149 EarlyJoinBridgeWholeRows.checked1149
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (7:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinBridgeHighDispatch8Band2
end Z6969Source1200

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band3
section Z6969Source1201
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (7:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1154 checked1154) <|
      join (entire cell1155 checked1155) <|
      entire cell1156 checked1156
  · exact
      join (entire cell1157 checked1157) <|
      join (needed ⟨5,by decide⟩) <|
      join (needed ⟨6,by decide⟩) <|
      join (needed ⟨7,by decide⟩) <|
      join (needed ⟨8,by decide⟩) <|
      join (needed ⟨9,by decide⟩) <|
      join (entire cell1158 checked1158) <|
      join (entire cell1159 checked1159) <|
      join (entire cell1160 checked1160) <|
      entire cell1161 checked1161
  · exact
      join (entire cell1162 checked1162) <|
      join (entire cell1163 checked1163) <|
      join (entire cell1164 checked1164) <|
      join (entire cell1165 checked1165) <|
      join (needed ⟨10,by decide⟩) <|
      join (entire cell1166 checked1166) <|
      join (entire cell1167 checked1167) <|
      join (entire cell1168 checked1168) <|
      join (entire cell1169 checked1169) <|
      entire cell1170 checked1170
  · exact
      join (entire cell1171 checked1171) <|
      join (entire cell1172 checked1172) <|
      join (entire cell1173 checked1173) <|
      join (entire cell1174 checked1174) <|
      join (entire cell1175 checked1175) <|
      entire cell1176 checked1176
end Research6969.EarlyJoinBridgeHighDispatch8Band3
end Z6969Source1201

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band4
section Z6969Source1203
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (7:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1177 checked1177) <|
      entire cell1178 checked1178
  · exact
      join (entire cell1179 checked1179) <|
      join (needed ⟨11,by decide⟩) <|
      join (needed ⟨12,by decide⟩) <|
      join (needed ⟨13,by decide⟩) <|
      join (needed ⟨14,by decide⟩) <|
      join (needed ⟨15,by decide⟩) <|
      join (entire cell1180 checked1180) <|
      join (entire cell1181 checked1181) <|
      join (entire cell1182 checked1182) <|
      join (entire cell1183 checked1183) <|
      entire cell1184 checked1184
  · exact
      join (entire cell1185 checked1185) <|
      join (entire cell1186 checked1186) <|
      join (entire cell1187 checked1187) <|
      join (entire cell1188 checked1188) <|
      join (needed ⟨16,by decide⟩) <|
      join (entire cell1189 checked1189) <|
      join (entire cell1190 checked1190) <|
      join (entire cell1191 checked1191) <|
      join (entire cell1192 checked1192) <|
      join (entire cell1193 checked1193) <|
      join (entire cell1194 checked1194) <|
      entire cell1195 checked1195
  · exact
      join (entire cell1196 checked1196) <|
      join (entire cell1197 checked1197) <|
      join (entire cell1198 checked1198) <|
      join (entire cell1199 checked1199) <|
      join (entire cell1200 checked1200) <|
      join (entire cell1201 checked1201) <|
      entire cell1202 checked1202
end Research6969.EarlyJoinBridgeHighDispatch8Band4
end Z6969Source1203

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band5
section Z6969Source1205
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (7:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1203 checked1203) <|
      entire cell1204 checked1204
  · exact
      join (entire cell1205 checked1205) <|
      join (needed ⟨17,by decide⟩) <|
      join (needed ⟨18,by decide⟩) <|
      join (needed ⟨19,by decide⟩) <|
      join (needed ⟨20,by decide⟩) <|
      join (needed ⟨21,by decide⟩) <|
      join (entire cell1206 checked1206) <|
      join (entire cell1207 checked1207) <|
      join (entire cell1208 checked1208) <|
      join (needed ⟨22,by decide⟩) <|
      join (entire cell1209 checked1209) <|
      entire cell1210 checked1210
  · exact
      join (entire cell1211 checked1211) <|
      join (entire cell1212 checked1212) <|
      join (entire cell1213 checked1213) <|
      join (entire cell1214 checked1214) <|
      join (needed ⟨23,by decide⟩) <|
      join (entire cell1215 checked1215) <|
      join (entire cell1216 checked1216) <|
      join (entire cell1217 checked1217) <|
      join (entire cell1218 checked1218) <|
      join (entire cell1219 checked1219) <|
      join (entire cell1220 checked1220) <|
      join (entire cell1221 checked1221) <|
      entire cell1222 checked1222
end Research6969.EarlyJoinBridgeHighDispatch8Band5
end Z6969Source1205

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band6
section Z6969Source1206
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (7:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1224 EarlyJoinBridgeWholeRows.checked1224
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (7:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1223 EarlyJoinBridgeWholeRows.checked1223
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (7:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell1229 EarlyJoinBridgeWholeRows.checked1229
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_57 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,57,some 64⟩:=needed ⟨30,by decide⟩
private theorem tail2_57 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_65 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,49,some 56⟩:=needed ⟨29,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_57 needed)
private theorem leaf2_41:Done (7:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1228 EarlyJoinBridgeWholeRows.checked1228
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_33:Done (7:Fin 18) ⟨50,63,10,2,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1227 EarlyJoinBridgeWholeRows.checked1227
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (7:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1226 EarlyJoinBridgeWholeRows.checked1226
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨28,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨27,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨26,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨25,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨24,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (7:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1225 EarlyJoinBridgeWholeRows.checked1225
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (7:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell1236 EarlyJoinBridgeWholeRows.checked1236
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (7:Fin 18) ⟨50,63,10,3,65,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell1235 EarlyJoinBridgeWholeRows.checked1235
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (7:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (7:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,33,some 40⟩:=needed ⟨34,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29:Done (7:Fin 18) ⟨50,63,10,3,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1234 EarlyJoinBridgeWholeRows.checked1234
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 29:=join (leaf3_29) (tail3_33 needed)
private theorem leaf3_25:Done (7:Fin 18) ⟨50,63,10,3,25,some 28⟩:=entire EarlyJoinBridgeWholeRows.cell1233 EarlyJoinBridgeWholeRows.checked1233
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,21,some 24⟩:=needed ⟨33,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,17,some 20⟩:=needed ⟨32,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,13,some 16⟩:=needed ⟨31,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9:Done (7:Fin 18) ⟨50,63,10,3,9,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1232 EarlyJoinBridgeWholeRows.checked1232
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (7:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1231 EarlyJoinBridgeWholeRows.checked1231
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (7:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1230 EarlyJoinBridgeWholeRows.checked1230
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (7:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch8Band6
end Z6969Source1206

-- Source: Research6969.EarlyJoinBridgeHighDispatch8Band7
section Z6969Source1207
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch8Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (7:Fin 18) 64 722 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell1237 checked1237) <|
      entire cell1238 checked1238
  · exact
      join (entire cell1239 checked1239) <|
      join (needed ⟨35,by decide⟩) <|
      join (needed ⟨36,by decide⟩) <|
      join (needed ⟨37,by decide⟩) <|
      join (needed ⟨38,by decide⟩) <|
      join (needed ⟨39,by decide⟩) <|
      join (needed ⟨40,by decide⟩) <|
      join (needed ⟨41,by decide⟩) <|
      join (needed ⟨42,by decide⟩) <|
      join (needed ⟨43,by decide⟩) <|
      join (needed ⟨44,by decide⟩) <|
      join (needed ⟨45,by decide⟩) <|
      entire cell1240 checked1240
end Research6969.EarlyJoinBridgeHighDispatch8Band7
end Z6969Source1207

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed8
section Z6969Source1208
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed8
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed8.Required) (s:State (7:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (7:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 7+savedRescueGrade 7) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch8Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch8Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch8Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch8Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch8Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch8Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch8Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch8Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed8
end Z6969Source1208

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed9
section Z6969Source1209
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed9
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 56⟩,⟨50,63,10,3,17,some 20⟩,⟨50,63,10,3,21,some 24⟩,⟨50,63,10,3,33,some 40⟩,⟨64,654,12,2,9,some 12⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 24⟩,⟨64,654,12,2,25,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 36⟩,⟨64,654,12,2,37,some 40⟩,⟨64,654,12,2,41,some 48⟩,⟨64,654,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (8:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed9
end Z6969Source1209

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice9
section Z6969Source1210
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice9
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 27) : Done (8 : Fin 18) r := by
  apply small r 27 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (8 : Fin 18) = 9 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill9
end Research6969.EarlyJoinBridgeSharedGradeInvoice9
end Z6969Source1210

-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band0
section Z6969Source1211
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed9.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (8 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice9.counted _ (by decide : 22 ≤ 27)
end Research6969.EarlyJoinBridgeHighDispatch9Band0
end Z6969Source1211

-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band1
section Z6969Source1212
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band1
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed9.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (8 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice9.counted _ (by decide : 24 ≤ 27)
end Research6969.EarlyJoinBridgeHighDispatch9Band1
end Z6969Source1212

-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band2
section Z6969Source1213
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band2
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed9.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (8 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice9.counted _ (by decide : 27 ≤ 27)
end Research6969.EarlyJoinBridgeHighDispatch9Band2
end Z6969Source1213

-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band3
section Z6969Source1216
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (8:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1310 checked1310) <|
      join (entire cell1311 checked1311) <|
      entire cell1312 checked1312
  · exact
      join (entire cell1313 checked1313) <|
      join (needed ⟨0,by decide⟩) <|
      join (needed ⟨1,by decide⟩) <|
      join (needed ⟨2,by decide⟩) <|
      join (needed ⟨3,by decide⟩) <|
      join (needed ⟨4,by decide⟩) <|
      join (entire cell1314 checked1314) <|
      join (entire cell1315 checked1315) <|
      join (entire cell1316 checked1316) <|
      entire cell1317 checked1317
  · exact
      join (entire cell1318 checked1318) <|
      join (entire cell1319 checked1319) <|
      join (entire cell1320 checked1320) <|
      join (entire cell1321 checked1321) <|
      join (entire cell1322 checked1322) <|
      join (entire cell1323 checked1323) <|
      join (entire cell1324 checked1324) <|
      join (entire cell1325 checked1325) <|
      join (entire cell1326 checked1326) <|
      entire cell1327 checked1327
  · exact
      join (entire cell1328 checked1328) <|
      join (entire cell1329 checked1329) <|
      join (entire cell1330 checked1330) <|
      join (entire cell1331 checked1331) <|
      join (entire cell1332 checked1332) <|
      entire cell1333 checked1333
end Research6969.EarlyJoinBridgeHighDispatch9Band3
end Z6969Source1216

-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band4
section Z6969Source1218
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (8:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1334 checked1334) <|
      entire cell1335 checked1335
  · exact
      join (entire cell1336 checked1336) <|
      join (needed ⟨5,by decide⟩) <|
      join (needed ⟨6,by decide⟩) <|
      join (needed ⟨7,by decide⟩) <|
      join (needed ⟨8,by decide⟩) <|
      join (needed ⟨9,by decide⟩) <|
      join (entire cell1337 checked1337) <|
      join (entire cell1338 checked1338) <|
      join (entire cell1339 checked1339) <|
      entire cell1340 checked1340
  · exact
      join (entire cell1341 checked1341) <|
      join (entire cell1342 checked1342) <|
      join (entire cell1343 checked1343) <|
      join (entire cell1344 checked1344) <|
      join (entire cell1345 checked1345) <|
      join (entire cell1346 checked1346) <|
      join (entire cell1347 checked1347) <|
      join (entire cell1348 checked1348) <|
      join (entire cell1349 checked1349) <|
      join (entire cell1350 checked1350) <|
      entire cell1351 checked1351
  · exact
      join (entire cell1352 checked1352) <|
      join (entire cell1353 checked1353) <|
      join (entire cell1354 checked1354) <|
      join (entire cell1355 checked1355) <|
      join (entire cell1356 checked1356) <|
      entire cell1357 checked1357
end Research6969.EarlyJoinBridgeHighDispatch9Band4
end Z6969Source1218

-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band5
section Z6969Source1220
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (8:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1358 checked1358) <|
      entire cell1359 checked1359
  · exact
      join (entire cell1360 checked1360) <|
      join (needed ⟨10,by decide⟩) <|
      join (needed ⟨11,by decide⟩) <|
      join (needed ⟨12,by decide⟩) <|
      join (needed ⟨13,by decide⟩) <|
      join (needed ⟨14,by decide⟩) <|
      join (entire cell1361 checked1361) <|
      join (entire cell1362 checked1362) <|
      join (needed ⟨15,by decide⟩) <|
      join (entire cell1363 checked1363) <|
      entire cell1364 checked1364
  · exact
      join (entire cell1365 checked1365) <|
      join (entire cell1366 checked1366) <|
      join (entire cell1367 checked1367) <|
      join (entire cell1368 checked1368) <|
      join (entire cell1369 checked1369) <|
      join (entire cell1370 checked1370) <|
      join (entire cell1371 checked1371) <|
      join (entire cell1372 checked1372) <|
      join (entire cell1373 checked1373) <|
      join (entire cell1374 checked1374) <|
      join (entire cell1375 checked1375) <|
      entire cell1376 checked1376
end Research6969.EarlyJoinBridgeHighDispatch9Band5
end Z6969Source1220

-- Source: Research6969.EarlyJoinBridgeHighDispatch9Band6
section Z6969Source1221
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch9Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (8:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell1378 EarlyJoinBridgeWholeRows.checked1378
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (8:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell1377 EarlyJoinBridgeWholeRows.checked1377
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (8:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell1384 EarlyJoinBridgeWholeRows.checked1384
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_57:Done (8:Fin 18) ⟨50,63,10,2,57,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell1383 EarlyJoinBridgeWholeRows.checked1383
private theorem tail2_57 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 57:=join (leaf2_57) (tail2_65 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,49,some 56⟩:=needed ⟨21,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_57 needed)
private theorem leaf2_41:Done (8:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell1382 EarlyJoinBridgeWholeRows.checked1382
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_33:Done (8:Fin 18) ⟨50,63,10,2,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell1381 EarlyJoinBridgeWholeRows.checked1381
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (8:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1380 EarlyJoinBridgeWholeRows.checked1380
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨20,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨19,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨18,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨17,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨16,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (8:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1379 EarlyJoinBridgeWholeRows.checked1379
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (8:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell1392 EarlyJoinBridgeWholeRows.checked1392
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (8:Fin 18) ⟨50,63,10,3,65,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell1391 EarlyJoinBridgeWholeRows.checked1391
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (8:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (8:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,3,33,some 40⟩:=needed ⟨24,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29:Done (8:Fin 18) ⟨50,63,10,3,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell1390 EarlyJoinBridgeWholeRows.checked1390
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 29:=join (leaf3_29) (tail3_33 needed)
private theorem leaf3_25:Done (8:Fin 18) ⟨50,63,10,3,25,some 28⟩:=entire EarlyJoinBridgeWholeRows.cell1389 EarlyJoinBridgeWholeRows.checked1389
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,3,21,some 24⟩:=needed ⟨23,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,3,17,some 20⟩:=needed ⟨22,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13:Done (8:Fin 18) ⟨50,63,10,3,13,some 16⟩:=entire EarlyJoinBridgeWholeRows.cell1388 EarlyJoinBridgeWholeRows.checked1388
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_9:Done (8:Fin 18) ⟨50,63,10,3,9,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell1387 EarlyJoinBridgeWholeRows.checked1387
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (8:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell1386 EarlyJoinBridgeWholeRows.checked1386
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (8:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell1385 EarlyJoinBridgeWholeRows.checked1385
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (8:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch9Band6
end Z6969Source1221
