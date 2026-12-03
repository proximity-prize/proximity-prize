import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes4
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows9_d5ceeba1d8792db4

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighDispatch6Band4
section Z6969Source1173
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed6.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (5:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell866 checked866) <|
      entire cell867 checked867
  · exact
      join (entire cell868 checked868) <|
      join (needed ⟨17,by decide⟩) <|
      join (needed ⟨18,by decide⟩) <|
      join (needed ⟨19,by decide⟩) <|
      join (needed ⟨20,by decide⟩) <|
      join (needed ⟨21,by decide⟩) <|
      join (entire cell869 checked869) <|
      join (entire cell870 checked870) <|
      join (entire cell871 checked871) <|
      join (entire cell872 checked872) <|
      join (entire cell873 checked873) <|
      entire cell874 checked874
  · exact
      join (entire cell875 checked875) <|
      join (entire cell876 checked876) <|
      join (needed ⟨22,by decide⟩) <|
      join (needed ⟨23,by decide⟩) <|
      join (needed ⟨24,by decide⟩) <|
      join (needed ⟨25,by decide⟩) <|
      join (entire cell877 checked877) <|
      join (entire cell878 checked878) <|
      join (entire cell879 checked879) <|
      join (entire cell880 checked880) <|
      join (entire cell881 checked881) <|
      join (entire cell882 checked882) <|
      entire cell883 checked883
  · exact
      join (entire cell884 checked884) <|
      join (entire cell885 checked885) <|
      join (entire cell886 checked886) <|
      join (entire cell887 checked887) <|
      join (entire cell888 checked888) <|
      join (entire cell889 checked889) <|
      entire cell890 checked890
end Research6969.EarlyJoinHighDispatch6Band4
end Z6969Source1173

-- Source: Research6969.EarlyJoinHighDispatch6Band5
section Z6969Source1175
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed6.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (5:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell891 checked891) <|
      entire cell892 checked892
  · exact
      join (entire cell893 checked893) <|
      join (needed ⟨26,by decide⟩) <|
      join (needed ⟨27,by decide⟩) <|
      join (needed ⟨28,by decide⟩) <|
      join (needed ⟨29,by decide⟩) <|
      join (needed ⟨30,by decide⟩) <|
      join (entire cell894 checked894) <|
      join (entire cell895 checked895) <|
      join (entire cell896 checked896) <|
      join (needed ⟨31,by decide⟩) <|
      join (entire cell897 checked897) <|
      entire cell898 checked898
  · exact
      join (entire cell899 checked899) <|
      join (entire cell900 checked900) <|
      join (needed ⟨32,by decide⟩) <|
      join (needed ⟨33,by decide⟩) <|
      join (needed ⟨34,by decide⟩) <|
      join (needed ⟨35,by decide⟩) <|
      join (entire cell901 checked901) <|
      join (entire cell902 checked902) <|
      join (needed ⟨36,by decide⟩) <|
      join (needed ⟨37,by decide⟩) <|
      join (entire cell903 checked903) <|
      join (entire cell904 checked904) <|
      entire cell905 checked905
end Research6969.EarlyJoinHighDispatch6Band5
end Z6969Source1175

-- Source: Research6969.EarlyJoinHighDispatch6Band6
section Z6969Source1176
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (5:Fin 18) ⟨50,63,10,1,129,none⟩:=entire EarlyJoinWholeRows.cell907 EarlyJoinWholeRows.checked907
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 1 129:=leaf1_129
private theorem leaf1_0:Done (5:Fin 18) ⟨50,63,10,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell906 EarlyJoinWholeRows.checked906
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_65:Done (5:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell910 EarlyJoinWholeRows.checked910
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61:Done (5:Fin 18) ⟨50,63,10,2,61,some 64⟩:=entire EarlyJoinWholeRows.cell909 EarlyJoinWholeRows.checked909
private theorem tail2_61 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 61:=join (leaf2_61) (tail2_65 needed)
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,57,some 60⟩:=needed ⟨47,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_61 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,49,some 56⟩:=needed ⟨46,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_57 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨45,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨44,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨43,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨42,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨41,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨40,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨39,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨38,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (5:Fin 18) ⟨50,63,10,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell908 EarlyJoinWholeRows.checked908
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_97:Done (5:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell914 EarlyJoinWholeRows.checked914
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (5:Fin 18) ⟨50,63,10,3,65,some 96⟩:=entire EarlyJoinWholeRows.cell913 EarlyJoinWholeRows.checked913
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (5:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (5:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,33,some 40⟩:=needed ⟨55,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,29,some 32⟩:=needed ⟨54,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,25,some 28⟩:=needed ⟨53,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,21,some 24⟩:=needed ⟨52,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,19,some 20⟩:=needed ⟨51,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,17,some 18⟩:=needed ⟨50,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_19 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,13,some 16⟩:=needed ⟨49,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed6.Required):Done (5:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨48,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4:Done (5:Fin 18) ⟨50,63,10,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell912 EarlyJoinWholeRows.checked912
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (5:Fin 18) ⟨50,63,10,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell911 EarlyJoinWholeRows.checked911
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed6.Required):Tail (5:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_4 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed6.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (5:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch6Band6
end Z6969Source1176

-- Source: Research6969.EarlyJoinHighDispatch6Band7
section Z6969Source1177
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch6Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed6.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (5:Fin 18) 64 654 12 a 0:=by
  interval_cases a
  · exact
      join (entire cell915 checked915) <|
      entire cell916 checked916
  · exact
      join (entire cell917 checked917) <|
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
      join (needed ⟨69,by decide⟩) <|
      join (needed ⟨70,by decide⟩) <|
      join (needed ⟨71,by decide⟩) <|
      join (needed ⟨72,by decide⟩) <|
      join (needed ⟨73,by decide⟩) <|
      join (needed ⟨74,by decide⟩) <|
      join (needed ⟨75,by decide⟩) <|
      join (needed ⟨76,by decide⟩) <|
      join (needed ⟨77,by decide⟩) <|
      entire cell918 checked918
end Research6969.EarlyJoinHighDispatch6Band7
end Z6969Source1177

-- Source: Research6969.EarlyJoinHighDispatchSeed6
section Z6969Source1178
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed6
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed6.Required) (s:State (5:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (5:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 5+savedRescueGrade 5) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch6Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch6Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch6Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch6Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch6Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch6Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch6Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch6Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed6
end Z6969Source1178

-- Source: Research6969.EarlyJoinHighPendingSeed7
section Z6969Source1179
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed7
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,3,13,some 16⟩,⟨25,27,9,3,17,some 20⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 16⟩,⟨28,32,9,3,17,some 20⟩,⟨28,32,9,3,21,some 24⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 16⟩,⟨33,40,9,3,17,some 20⟩,⟨33,40,9,3,21,some 24⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 16⟩,⟨41,49,9,3,17,some 20⟩,⟨41,49,9,3,21,some 24⟩,⟨41,49,9,3,33,some 40⟩,⟨41,49,9,3,41,some 48⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 56⟩,⟨50,63,10,2,57,some 60⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 16⟩,⟨50,63,10,3,17,some 20⟩,⟨50,63,10,3,21,some 24⟩,⟨50,63,10,3,25,some 28⟩,⟨50,63,10,3,29,some 32⟩,⟨50,63,10,3,33,some 40⟩,⟨64,706,12,2,9,some 12⟩,⟨64,706,12,2,13,some 16⟩,⟨64,706,12,2,17,some 20⟩,⟨64,706,12,2,21,some 22⟩,⟨64,706,12,2,23,some 24⟩,⟨64,706,12,2,25,some 26⟩,⟨64,706,12,2,27,some 28⟩,⟨64,706,12,2,29,some 32⟩,⟨64,706,12,2,33,some 36⟩,⟨64,706,12,2,37,some 40⟩,⟨64,706,12,2,41,some 44⟩,⟨64,706,12,2,45,some 46⟩,⟨64,706,12,2,47,some 48⟩,⟨64,706,12,2,49,some 49⟩,⟨64,706,12,2,50,some 50⟩,⟨64,706,12,2,51,some 51⟩,⟨64,706,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (6:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed7
end Z6969Source1179

-- Source: Research6969.EarlyJoinSharedGradeInvoice7
section Z6969Source1180
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice7
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 25) : Done (6 : Fin 18) r := by
  apply small r 25 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (6 : Fin 18) = 7 from rfl]
  exact EarlyJoinExtendedBills.bill7
end Research6969.EarlyJoinSharedGradeInvoice7
end Z6969Source1180

-- Source: Research6969.EarlyJoinHighDispatch7Band0
section Z6969Source1181
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band0
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed7.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (6 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinSharedGradeInvoice7.counted _ (by decide : 22 ≤ 25)
end Research6969.EarlyJoinHighDispatch7Band0
end Z6969Source1181

-- Source: Research6969.EarlyJoinHighDispatch7Band1
section Z6969Source1182
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band1
open EarlyJoinNormalRoute
theorem allDegrees (_ : EarlyJoinHighPendingSeed7.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (6 : Fin 18) 23 24 9 a 0 :=
  EarlyJoinSharedGradeInvoice7.counted _ (by decide : 24 ≤ 25)
end Research6969.EarlyJoinHighDispatch7Band1
end Z6969Source1182

-- Source: Research6969.EarlyJoinHighDispatch7Band2
section Z6969Source1185
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (6:Fin 18) ⟨25,27,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell971 EarlyJoinWholeRows.checked971
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 1 513:=leaf1_513
private theorem leaf1_129:Done (6:Fin 18) ⟨25,27,9,1,129,some 512⟩:=entire EarlyJoinWholeRows.cell970 EarlyJoinWholeRows.checked970
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_513 needed)
private theorem leaf1_0:Done (6:Fin 18) ⟨25,27,9,1,0,some 128⟩:=entire EarlyJoinWholeRows.cell969 EarlyJoinWholeRows.checked969
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_129 needed)
private theorem leaf2_1025:Done (6:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell977 EarlyJoinWholeRows.checked977
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (6:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinWholeRows.cell976 EarlyJoinWholeRows.checked976
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_65:Done (6:Fin 18) ⟨25,27,9,2,65,some 256⟩:=entire EarlyJoinWholeRows.cell975 EarlyJoinWholeRows.checked975
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_257 needed)
private theorem leaf2_33:Done (6:Fin 18) ⟨25,27,9,2,33,some 64⟩:=entire EarlyJoinWholeRows.cell974 EarlyJoinWholeRows.checked974
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 33:=join (leaf2_33) (tail2_65 needed)
private theorem leaf2_29:Done (6:Fin 18) ⟨25,27,9,2,29,some 32⟩:=entire EarlyJoinWholeRows.cell973 EarlyJoinWholeRows.checked973
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 29:=join (leaf2_29) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨4,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨3,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨2,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨1,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨0,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_0:Done (6:Fin 18) ⟨25,27,9,2,0,some 8⟩:=entire EarlyJoinWholeRows.cell972 EarlyJoinWholeRows.checked972
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_9 needed)
private theorem leaf3_2049:Done (6:Fin 18) ⟨25,27,9,3,2049,none⟩:=entire EarlyJoinWholeRows.cell985 EarlyJoinWholeRows.checked985
private theorem tail3_2049 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 2049:=leaf3_2049
private theorem leaf3_513:Done (6:Fin 18) ⟨25,27,9,3,513,some 2048⟩:=entire EarlyJoinWholeRows.cell984 EarlyJoinWholeRows.checked984
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_2049 needed)
private theorem leaf3_97:Done (6:Fin 18) ⟨25,27,9,3,97,some 512⟩:=entire EarlyJoinWholeRows.cell983 EarlyJoinWholeRows.checked983
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 97:=join (leaf3_97) (tail3_513 needed)
private theorem leaf3_29:Done (6:Fin 18) ⟨25,27,9,3,29,some 96⟩:=entire EarlyJoinWholeRows.cell982 EarlyJoinWholeRows.checked982
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 29:=join (leaf3_29) (tail3_97 needed)
private theorem leaf3_21:Done (6:Fin 18) ⟨25,27,9,3,21,some 28⟩:=entire EarlyJoinWholeRows.cell981 EarlyJoinWholeRows.checked981
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 21:=join (leaf3_21) (tail3_29 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨25,27,9,3,17,some 20⟩:=needed ⟨6,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed7.Required):Done (6:Fin 18) ⟨25,27,9,3,13,some 16⟩:=needed ⟨5,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_17 needed)
private theorem leaf3_9:Done (6:Fin 18) ⟨25,27,9,3,9,some 12⟩:=entire EarlyJoinWholeRows.cell980 EarlyJoinWholeRows.checked980
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 9:=join (leaf3_9) (tail3_13 needed)
private theorem leaf3_4:Done (6:Fin 18) ⟨25,27,9,3,4,some 8⟩:=entire EarlyJoinWholeRows.cell979 EarlyJoinWholeRows.checked979
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 4:=join (leaf3_4) (tail3_9 needed)
private theorem leaf3_0:Done (6:Fin 18) ⟨25,27,9,3,0,some 3⟩:=entire EarlyJoinWholeRows.cell978 EarlyJoinWholeRows.checked978
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_4 needed)
private theorem leaf4_2049:Done (6:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell992 EarlyJoinWholeRows.checked992
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (6:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=entire EarlyJoinWholeRows.cell991 EarlyJoinWholeRows.checked991
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (6:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinWholeRows.cell990 EarlyJoinWholeRows.checked990
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (6:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell989 EarlyJoinWholeRows.checked989
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_41:Done (6:Fin 18) ⟨25,27,9,4,41,some 256⟩:=entire EarlyJoinWholeRows.cell988 EarlyJoinWholeRows.checked988
private theorem tail4_41 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 4 41:=join (leaf4_41) (tail4_257 needed)
private theorem leaf4_2:Done (6:Fin 18) ⟨25,27,9,4,2,some 40⟩:=entire EarlyJoinWholeRows.cell987 EarlyJoinWholeRows.checked987
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_41 needed)
private theorem leaf4_0:Done (6:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell986 EarlyJoinWholeRows.checked986
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (6:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell997 EarlyJoinWholeRows.checked997
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (6:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (6:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (6:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell996 EarlyJoinWholeRows.checked996
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (6:Fin 18) ⟨25,27,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell995 EarlyJoinWholeRows.checked995
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (6:Fin 18) ⟨25,27,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell994 EarlyJoinWholeRows.checked994
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (6:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell993 EarlyJoinWholeRows.checked993
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed7.Required):Tail (6:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (6:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch7Band2
end Z6969Source1185

-- Source: Research6969.EarlyJoinHighDispatch7Band3
section Z6969Source1186
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band3
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (6:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell998 checked998) <|
      join (entire cell999 checked999) <|
      entire cell1000 checked1000
  · exact
      join (entire cell1001 checked1001) <|
      join (needed ⟨7,by decide⟩) <|
      join (needed ⟨8,by decide⟩) <|
      join (needed ⟨9,by decide⟩) <|
      join (needed ⟨10,by decide⟩) <|
      join (needed ⟨11,by decide⟩) <|
      join (entire cell1002 checked1002) <|
      join (entire cell1003 checked1003) <|
      join (entire cell1004 checked1004) <|
      join (entire cell1005 checked1005) <|
      entire cell1006 checked1006
  · exact
      join (entire cell1007 checked1007) <|
      join (entire cell1008 checked1008) <|
      join (needed ⟨12,by decide⟩) <|
      join (needed ⟨13,by decide⟩) <|
      join (needed ⟨14,by decide⟩) <|
      join (needed ⟨15,by decide⟩) <|
      join (entire cell1009 checked1009) <|
      join (entire cell1010 checked1010) <|
      join (entire cell1011 checked1011) <|
      join (entire cell1012 checked1012) <|
      entire cell1013 checked1013
  · exact
      join (entire cell1014 checked1014) <|
      join (entire cell1015 checked1015) <|
      join (entire cell1016 checked1016) <|
      join (entire cell1017 checked1017) <|
      join (entire cell1018 checked1018) <|
      join (entire cell1019 checked1019) <|
      entire cell1020 checked1020
end Research6969.EarlyJoinHighDispatch7Band3
end Z6969Source1186

-- Source: Research6969.EarlyJoinHighDispatch7Band4
section Z6969Source1188
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch7Band4
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed7.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (6:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell1021 checked1021) <|
      entire cell1022 checked1022
  · exact
      join (entire cell1023 checked1023) <|
      join (needed ⟨16,by decide⟩) <|
      join (needed ⟨17,by decide⟩) <|
      join (needed ⟨18,by decide⟩) <|
      join (needed ⟨19,by decide⟩) <|
      join (needed ⟨20,by decide⟩) <|
      join (entire cell1024 checked1024) <|
      join (entire cell1025 checked1025) <|
      join (entire cell1026 checked1026) <|
      join (entire cell1027 checked1027) <|
      join (entire cell1028 checked1028) <|
      entire cell1029 checked1029
  · exact
      join (entire cell1030 checked1030) <|
      join (entire cell1031 checked1031) <|
      join (needed ⟨21,by decide⟩) <|
      join (needed ⟨22,by decide⟩) <|
      join (needed ⟨23,by decide⟩) <|
      join (needed ⟨24,by decide⟩) <|
      join (entire cell1032 checked1032) <|
      join (entire cell1033 checked1033) <|
      join (entire cell1034 checked1034) <|
      join (entire cell1035 checked1035) <|
      join (entire cell1036 checked1036) <|
      join (entire cell1037 checked1037) <|
      entire cell1038 checked1038
  · exact
      join (entire cell1039 checked1039) <|
      join (entire cell1040 checked1040) <|
      join (entire cell1041 checked1041) <|
      join (entire cell1042 checked1042) <|
      join (entire cell1043 checked1043) <|
      join (entire cell1044 checked1044) <|
      entire cell1045 checked1045
end Research6969.EarlyJoinHighDispatch7Band4
end Z6969Source1188
