import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes5
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows9_d5ceeba1d8792db4
import ProximityPrize.SubmissionLower.CP_EarlyJoinWholeSuffix

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatch7Band5
section Z6969Source1190
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinHighDispatch7Band5
end Z6969Source1190

-- Source: Research6969.EarlyJoinHighDispatch7Band6
section Z6969Source1191
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (6:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell1062 EarlyJoinWholeRows.checked1062
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (6:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell1061 EarlyJoinWholeRows.checked1061
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (6:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell1067 EarlyJoinWholeRows.checked1067
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61:Done (6:Fin 18) ⟨50,63,10,2,61,some 64⟩:=entire EarlyJoinWholeRows.cell1066 EarlyJoinWholeRows.checked1066
private theorem tail2_61 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 61:=join (leaf2_61) (tail2_65 needed)
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,57,some 60⟩:=needed ⟨44,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_61 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,49,some 56⟩:=needed ⟨43,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_57 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨42,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33:Done (6:Fin 18) ⟨50,63,10,2,33,some 40⟩:=entire EarlyJoinWholeRows.cell1065 EarlyJoinWholeRows.checked1065
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (6:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell1064 EarlyJoinWholeRows.checked1064
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨41,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨40,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨39,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨38,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨37,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (6:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell1063 EarlyJoinWholeRows.checked1063
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (6:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell1071 EarlyJoinWholeRows.checked1071
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (6:Fin 18) ⟨50,63,10,3,65,some 96⟩:=entire EarlyJoinWholeRows.cell1070 EarlyJoinWholeRows.checked1070
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (6:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (6:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,33,some 40⟩:=needed ⟨51,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,29,some 32⟩:=needed ⟨50,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,25,some 28⟩:=needed ⟨49,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,21,some 24⟩:=needed ⟨48,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,17,some 20⟩:=needed ⟨47,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,13,some 16⟩:=needed ⟨46,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨45,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (6:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell1069 EarlyJoinWholeRows.checked1069
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (6:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell1068 EarlyJoinWholeRows.checked1068
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (6:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch7Band6
end Z6969Source1191

-- Source: Research6969.EarlyJoinHighDispatch7Band7
section Z6969Source1192
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinHighDispatch7Band7
end Z6969Source1192

-- Source: Research6969.EarlyJoinHighDispatchSeed7
section Z6969Source1193
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed7
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed7.Required) (s:State (6:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (6:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 6+savedRescueGrade 6) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch7Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch7Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch7Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch7Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch7Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch7Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch7Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch7Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed7
end Z6969Source1193

-- Source: Research6969.EarlyJoinHighPendingSeed8
section Z6969Source1194
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed8
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,3,17,some 20⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,3,17,some 20⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,17,some 20⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 56⟩,⟨50,63,10,2,57,some 64⟩,⟨50,63,10,3,13,some 16⟩,⟨50,63,10,3,17,some 20⟩,⟨50,63,10,3,21,some 24⟩,⟨50,63,10,3,33,some 40⟩,⟨64,722,12,2,9,some 12⟩,⟨64,722,12,2,13,some 16⟩,⟨64,722,12,2,17,some 20⟩,⟨64,722,12,2,21,some 24⟩,⟨64,722,12,2,25,some 28⟩,⟨64,722,12,2,29,some 32⟩,⟨64,722,12,2,33,some 36⟩,⟨64,722,12,2,37,some 40⟩,⟨64,722,12,2,41,some 44⟩,⟨64,722,12,2,45,some 48⟩,⟨64,722,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (7:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed8
end Z6969Source1194

-- Source: Research6969.EarlyJoinSharedGradeInvoice8
section Z6969Source1195
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice8
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 26) : Done (7 : Fin 18) r := by
  apply small r 26 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (7 : Fin 18) = 8 from rfl]
  exact EarlyJoinExtendedBills.bill8
end Research6969.EarlyJoinSharedGradeInvoice8
end Z6969Source1195

-- Source: Research6969.EarlyJoinHighDispatch8Band0
section Z6969Source1196
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed8.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (7 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice8.counted _ (by decide : 22 ≤ 26)
end Research6969.EarlyJoinHighDispatch8Band0
end Z6969Source1196

-- Source: Research6969.EarlyJoinHighDispatch8Band1
section Z6969Source1197
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed8.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (7 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice8.counted _ (by decide : 24 ≤ 26)
end Research6969.EarlyJoinHighDispatch8Band1
end Z6969Source1197

-- Source: Research6969.EarlyJoinHighDispatch8Band2
section Z6969Source1200
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_1025:Done (7:Fin 18) ⟨25,27,9,1,1025,none⟩:=entire EarlyJoinWholeRows.cell1128 EarlyJoinWholeRows.checked1128
private theorem tail1_1025 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 1 1025:=leaf1_1025
private theorem leaf1_129:Done (7:Fin 18) ⟨25,27,9,1,129,some 1024⟩:=entire EarlyJoinWholeRows.cell1127 EarlyJoinWholeRows.checked1127
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_1025 needed)
private theorem leaf1_0:Done (7:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell1126 EarlyJoinWholeRows.checked1126
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_513:Done (7:Fin 18) ⟨25,27,9,2,513,none⟩:=entire EarlyJoinWholeRows.cell1133 EarlyJoinWholeRows.checked1133
private theorem tail2_513 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 513:=leaf2_513
private theorem leaf2_129:Done (7:Fin 18) ⟨25,27,9,2,129,some 512⟩:=entire EarlyJoinWholeRows.cell1132 EarlyJoinWholeRows.checked1132
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_513 needed)
private theorem leaf2_41:Done (7:Fin 18) ⟨25,27,9,2,41,some 128⟩:=entire EarlyJoinWholeRows.cell1131 EarlyJoinWholeRows.checked1131
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 41:=join (leaf2_41) (tail2_129 needed)
private theorem leaf2_29:Done (7:Fin 18) ⟨25,27,9,2,29,some 40⟩:=entire EarlyJoinWholeRows.cell1130 EarlyJoinWholeRows.checked1130
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_41 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨4,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨3,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨2,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨1,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨0,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (7:Fin 18) ⟨25,27,9,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell1129 EarlyJoinWholeRows.checked1129
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_1025:Done (7:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell1142 EarlyJoinWholeRows.checked1142
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_257:Done (7:Fin 18) ⟨25,27,9,3,257,some 1024⟩:=entire EarlyJoinWholeRows.cell1141 EarlyJoinWholeRows.checked1141
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_1025 needed)
private theorem leaf3_41:Done (7:Fin 18) ⟨25,27,9,3,41,some 256⟩:=entire EarlyJoinWholeRows.cell1140 EarlyJoinWholeRows.checked1140
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 41:=join (leaf3_41) (tail3_257 needed)
private theorem leaf3_21:Done (7:Fin 18) ⟨25,27,9,3,21,some 40⟩:=entire EarlyJoinWholeRows.cell1139 EarlyJoinWholeRows.checked1139
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 21:=join (leaf3_21) (tail3_41 needed)
private theorem leaf3_17:Done (7:Fin 18) ⟨25,27,9,3,17,some 20⟩:=
  EarlyJoinNormalRoute.splitSeed 19 (entire EarlyJoinWholeRows.cell1138 EarlyJoinWholeRows.checked1138) (entire EarlyJoinWholeRows.cell1138b EarlyJoinWholeRows.checked1138b)
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 17:=join (leaf3_17) (tail3_21 needed)
private theorem leaf3_13:Done (7:Fin 18) ⟨25,27,9,3,13,some 16⟩:=entire EarlyJoinWholeRows.cell1137 EarlyJoinWholeRows.checked1137
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_9:Done (7:Fin 18) ⟨25,27,9,3,9,some 12⟩:=entire EarlyJoinWholeRows.cell1136 EarlyJoinWholeRows.checked1136
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (7:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell1135 EarlyJoinWholeRows.checked1135
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (7:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell1134 EarlyJoinWholeRows.checked1134
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (7:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell1148 EarlyJoinWholeRows.checked1148
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (7:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=entire EarlyJoinWholeRows.cell1147 EarlyJoinWholeRows.checked1147
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (7:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell1146 EarlyJoinWholeRows.checked1146
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_65:Done (7:Fin 18) ⟨25,27,9,4,65,some 512⟩:=entire EarlyJoinWholeRows.cell1145 EarlyJoinWholeRows.checked1145
private theorem tail4_65 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 65:=join (leaf4_65) (tail4_513 needed)
private theorem leaf4_4:Done (7:Fin 18) ⟨25,27,9,4,4,some 64⟩:=entire EarlyJoinWholeRows.cell1144 EarlyJoinWholeRows.checked1144
private theorem tail4_4 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 4:=join (leaf4_4) (tail4_65 needed)
private theorem leaf4_0:Done (7:Fin 18) ⟨25,27,9,4,0,some 3⟩:=entire EarlyJoinWholeRows.cell1143 EarlyJoinWholeRows.checked1143
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_4 needed)
private theorem leaf5_4097:Done (7:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell1153 EarlyJoinWholeRows.checked1153
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (7:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (7:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (7:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell1152 EarlyJoinWholeRows.checked1152
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (7:Fin 18) ⟨25,27,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell1151 EarlyJoinWholeRows.checked1151
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (7:Fin 18) ⟨25,27,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell1150 EarlyJoinWholeRows.checked1150
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (7:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell1149 EarlyJoinWholeRows.checked1149
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (7:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch8Band2
end Z6969Source1200

-- Source: Research6969.EarlyJoinHighDispatch8Band3
section Z6969Source1201
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch8Band3
end Z6969Source1201

-- Source: Research6969.EarlyJoinHighDispatch8Band4
section Z6969Source1203
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch8Band4
end Z6969Source1203

-- Source: Research6969.EarlyJoinHighDispatch8Band5
section Z6969Source1205
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinHighDispatch8Band5
end Z6969Source1205
