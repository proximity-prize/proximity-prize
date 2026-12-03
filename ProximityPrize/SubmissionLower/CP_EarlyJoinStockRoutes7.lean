import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes6
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows9_d5ceeba1d8792db4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatch8Band6
section Z6969Source1206
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (7:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell1224 EarlyJoinWholeRows.checked1224
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (7:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell1223 EarlyJoinWholeRows.checked1223
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (7:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell1229 EarlyJoinWholeRows.checked1229
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,57,some 64⟩:=needed ⟨30,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_65 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,49,some 56⟩:=needed ⟨29,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_57 needed)
private theorem leaf2_41:Done (7:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinWholeRows.cell1228 EarlyJoinWholeRows.checked1228
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_33:Done (7:Fin 18) ⟨50,63,10,2,33,some 40⟩:=entire EarlyJoinWholeRows.cell1227 EarlyJoinWholeRows.checked1227
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (7:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell1226 EarlyJoinWholeRows.checked1226
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨28,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨27,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨26,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨25,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨24,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (7:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell1225 EarlyJoinWholeRows.checked1225
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (7:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell1236 EarlyJoinWholeRows.checked1236
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (7:Fin 18) ⟨50,63,10,3,65,some 96⟩:=entire EarlyJoinWholeRows.cell1235 EarlyJoinWholeRows.checked1235
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (7:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (7:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,33,some 40⟩:=needed ⟨34,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29:Done (7:Fin 18) ⟨50,63,10,3,29,some 32⟩:=entire EarlyJoinWholeRows.cell1234 EarlyJoinWholeRows.checked1234
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 29:=join (leaf3_29) (tail3_33 needed)
private theorem leaf3_25:Done (7:Fin 18) ⟨50,63,10,3,25,some 28⟩:=entire EarlyJoinWholeRows.cell1233 EarlyJoinWholeRows.checked1233
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,21,some 24⟩:=needed ⟨33,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,17,some 20⟩:=needed ⟨32,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed8.Required):Done (7:Fin 18) ⟨50,63,10,3,13,some 16⟩:=needed ⟨31,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9:Done (7:Fin 18) ⟨50,63,10,3,9,some 12⟩:=entire EarlyJoinWholeRows.cell1232 EarlyJoinWholeRows.checked1232
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (7:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell1231 EarlyJoinWholeRows.checked1231
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (7:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell1230 EarlyJoinWholeRows.checked1230
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed8.Required):Tail (7:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (7:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch8Band6
end Z6969Source1206

-- Source: Research6969.EarlyJoinHighDispatch8Band7
section Z6969Source1207
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch8Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed8.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinHighDispatch8Band7
end Z6969Source1207

-- Source: Research6969.EarlyJoinHighDispatchSeed8
section Z6969Source1208
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed8
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed8.Required) (s:State (7:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (7:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 7+savedRescueGrade 7) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch8Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch8Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch8Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch8Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch8Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch8Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch8Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch8Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed8
end Z6969Source1208

-- Source: Research6969.EarlyJoinHighPendingSeed9
section Z6969Source1209
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed9
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,49,some 56⟩,⟨50,63,10,3,17,some 20⟩,⟨50,63,10,3,21,some 24⟩,⟨50,63,10,3,33,some 40⟩,⟨64,654,12,2,9,some 12⟩,⟨64,654,12,2,13,some 16⟩,⟨64,654,12,2,17,some 20⟩,⟨64,654,12,2,21,some 24⟩,⟨64,654,12,2,25,some 28⟩,⟨64,654,12,2,29,some 32⟩,⟨64,654,12,2,33,some 36⟩,⟨64,654,12,2,37,some 40⟩,⟨64,654,12,2,41,some 48⟩,⟨64,654,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (8:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed9
end Z6969Source1209

-- Source: Research6969.EarlyJoinSharedGradeInvoice9
section Z6969Source1210
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice9
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 27) : Done (8 : Fin 18) r := by
  apply small r 27 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (8 : Fin 18) = 9 from rfl]
  exact EarlyJoinExtendedBills.bill9
end Research6969.EarlyJoinSharedGradeInvoice9
end Z6969Source1210

-- Source: Research6969.EarlyJoinHighDispatch9Band0
section Z6969Source1211
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch9Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed9.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (8 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice9.counted _ (by decide : 22 ≤ 27)
end Research6969.EarlyJoinHighDispatch9Band0
end Z6969Source1211

-- Source: Research6969.EarlyJoinHighDispatch9Band1
section Z6969Source1212
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch9Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed9.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (8 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice9.counted _ (by decide : 24 ≤ 27)
end Research6969.EarlyJoinHighDispatch9Band1
end Z6969Source1212

-- Source: Research6969.EarlyJoinHighDispatch9Band2
section Z6969Source1213
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch9Band2
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed9.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 5) :
    Tail (8 : Fin 18) 25 27 9 a 0 :=
  EarlyJoinSharedGradeInvoice9.counted _ (by decide : 27 ≤ 27)
end Research6969.EarlyJoinHighDispatch9Band2
end Z6969Source1213

-- Source: Research6969.EarlyJoinHighDispatch9Band3
section Z6969Source1216
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch9Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch9Band3
end Z6969Source1216

-- Source: Research6969.EarlyJoinHighDispatch9Band4
section Z6969Source1218
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch9Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinHighDispatch9Band4
end Z6969Source1218

-- Source: Research6969.EarlyJoinHighDispatch9Band5
section Z6969Source1220
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch9Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinHighDispatch9Band5
end Z6969Source1220

-- Source: Research6969.EarlyJoinHighDispatch9Band6
section Z6969Source1221
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch9Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (8:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell1378 EarlyJoinWholeRows.checked1378
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (8:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell1377 EarlyJoinWholeRows.checked1377
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (8:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell1384 EarlyJoinWholeRows.checked1384
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_57:Done (8:Fin 18) ⟨50,63,10,2,57,some 64⟩:=entire EarlyJoinWholeRows.cell1383 EarlyJoinWholeRows.checked1383
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 57:=join (leaf2_57) (tail2_65 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,49,some 56⟩:=needed ⟨21,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_57 needed)
private theorem leaf2_41:Done (8:Fin 18) ⟨50,63,10,2,41,some 48⟩:=entire EarlyJoinWholeRows.cell1382 EarlyJoinWholeRows.checked1382
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_33:Done (8:Fin 18) ⟨50,63,10,2,33,some 40⟩:=entire EarlyJoinWholeRows.cell1381 EarlyJoinWholeRows.checked1381
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29:Done (8:Fin 18) ⟨50,63,10,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell1380 EarlyJoinWholeRows.checked1380
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨20,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨19,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨18,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨17,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨16,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (8:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell1379 EarlyJoinWholeRows.checked1379
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (8:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell1392 EarlyJoinWholeRows.checked1392
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (8:Fin 18) ⟨50,63,10,3,65,some 96⟩:=entire EarlyJoinWholeRows.cell1391 EarlyJoinWholeRows.checked1391
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (8:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (8:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,3,33,some 40⟩:=needed ⟨24,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29:Done (8:Fin 18) ⟨50,63,10,3,29,some 32⟩:=entire EarlyJoinWholeRows.cell1390 EarlyJoinWholeRows.checked1390
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 29:=join (leaf3_29) (tail3_33 needed)
private theorem leaf3_25:Done (8:Fin 18) ⟨50,63,10,3,25,some 28⟩:=entire EarlyJoinWholeRows.cell1389 EarlyJoinWholeRows.checked1389
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 25:=join (leaf3_25) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,3,21,some 24⟩:=needed ⟨23,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed9.Required):Done (8:Fin 18) ⟨50,63,10,3,17,some 20⟩:=needed ⟨22,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13:Done (8:Fin 18) ⟨50,63,10,3,13,some 16⟩:=entire EarlyJoinWholeRows.cell1388 EarlyJoinWholeRows.checked1388
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 13:=join (leaf3_13) (tail3_17 needed)
private theorem leaf3_9:Done (8:Fin 18) ⟨50,63,10,3,9,some 12⟩:=entire EarlyJoinWholeRows.cell1387 EarlyJoinWholeRows.checked1387
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (8:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell1386 EarlyJoinWholeRows.checked1386
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (8:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell1385 EarlyJoinWholeRows.checked1385
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed9.Required):Tail (8:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed9.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (8:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch9Band6
end Z6969Source1221
