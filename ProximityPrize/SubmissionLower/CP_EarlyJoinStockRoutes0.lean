import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinWholeRows0_e454991c8555949c

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHighPendingSeed1
section Z6969Source1032
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed1
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨22,22,9,1,129,some 256⟩,⟨22,22,9,2,4,some 8⟩,⟨22,22,9,2,9,some 12⟩,⟨22,22,9,2,13,some 16⟩,⟨22,22,9,2,17,some 20⟩,⟨22,22,9,2,21,some 24⟩,⟨22,22,9,2,25,some 28⟩,⟨22,22,9,2,29,some 32⟩,⟨22,22,9,3,4,some 8⟩,⟨22,22,9,3,9,some 12⟩,⟨22,22,9,3,13,some 14⟩,⟨22,22,9,3,15,some 16⟩,⟨22,22,9,3,17,some 20⟩,⟨22,22,9,3,21,some 24⟩,⟨22,22,9,3,513,some 1024⟩,⟨22,22,9,4,513,some 1024⟩,⟨22,22,9,5,1025,some 1536⟩,⟨22,22,9,6,1025,some 1536⟩,⟨23,24,9,1,129,some 256⟩,⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,2,29,some 32⟩,⟨23,24,9,2,33,some 40⟩,⟨23,24,9,3,4,some 8⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 13⟩,⟨23,24,9,3,14,some 14⟩,⟨23,24,9,3,15,some 15⟩,⟨23,24,9,3,16,some 16⟩,⟨23,24,9,3,17,some 17⟩,⟨23,24,9,3,18,some 18⟩,⟨23,24,9,3,19,some 20⟩,⟨23,24,9,3,21,some 24⟩,⟨23,24,9,3,513,some 1024⟩,⟨23,24,9,4,513,some 1024⟩,⟨23,24,9,5,513,some 1024⟩,⟨23,24,9,6,513,some 1024⟩,⟨25,27,9,1,65,some 96⟩,⟨25,27,9,1,129,some 256⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,2,29,some 32⟩,⟨25,27,9,2,33,some 40⟩,⟨25,27,9,3,4,some 8⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 13⟩,⟨25,27,9,3,14,some 14⟩,⟨25,27,9,3,15,some 15⟩,⟨25,27,9,3,16,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 19⟩,⟨25,27,9,3,20,some 20⟩,⟨25,27,9,3,21,some 22⟩,⟨25,27,9,3,23,some 24⟩,⟨25,27,9,3,25,some 28⟩,⟨28,32,9,1,65,some 96⟩,⟨28,32,9,1,129,some 256⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,2,33,some 40⟩,⟨28,32,9,2,41,some 48⟩,⟨28,32,9,2,49,some 64⟩,⟨28,32,9,2,65,some 96⟩,⟨28,32,9,3,4,some 8⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 14⟩,⟨28,32,9,3,15,some 15⟩,⟨28,32,9,3,16,some 16⟩,⟨28,32,9,3,17,some 17⟩,⟨28,32,9,3,18,some 18⟩,⟨28,32,9,3,19,some 19⟩,⟨28,32,9,3,20,some 20⟩,⟨28,32,9,3,21,some 21⟩,⟨28,32,9,3,22,some 22⟩,⟨28,32,9,3,23,some 24⟩,⟨28,32,9,3,25,some 26⟩,⟨28,32,9,3,27,some 28⟩,⟨28,32,9,3,29,some 32⟩,⟨28,32,9,3,33,some 40⟩,⟨28,32,9,4,13,some 16⟩,⟨28,32,9,4,17,some 20⟩,⟨28,32,9,4,21,some 24⟩,⟨33,40,9,1,65,some 96⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,33,some 40⟩,⟨33,40,9,2,41,some 48⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,2,65,some 96⟩,⟨33,40,9,3,4,some 8⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 14⟩,⟨33,40,9,3,15,some 15⟩,⟨33,40,9,3,16,some 16⟩,⟨33,40,9,3,17,some 17⟩,⟨33,40,9,3,18,some 18⟩,⟨33,40,9,3,19,some 19⟩,⟨33,40,9,3,20,some 20⟩,⟨33,40,9,3,21,some 21⟩,⟨33,40,9,3,22,some 22⟩,⟨33,40,9,3,23,some 24⟩,⟨33,40,9,3,25,some 26⟩,⟨33,40,9,3,27,some 28⟩,⟨33,40,9,3,29,some 32⟩,⟨33,40,9,3,33,some 36⟩,⟨33,40,9,3,37,some 40⟩,⟨33,40,9,3,41,some 48⟩,⟨33,40,9,3,49,some 64⟩,⟨33,40,9,3,65,some 96⟩,⟨33,40,9,4,13,some 16⟩,⟨33,40,9,4,17,some 20⟩,⟨33,40,9,4,21,some 24⟩,⟨33,40,9,4,25,some 28⟩,⟨33,40,9,4,29,some 32⟩,⟨33,40,9,4,33,some 40⟩,⟨41,49,9,1,65,some 96⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 56⟩,⟨41,49,9,2,57,some 64⟩,⟨41,49,9,2,65,some 96⟩,⟨41,49,9,3,4,some 8⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 14⟩,⟨41,49,9,3,15,some 15⟩,⟨41,49,9,3,16,some 16⟩,⟨41,49,9,3,17,some 17⟩,⟨41,49,9,3,18,some 18⟩,⟨41,49,9,3,19,some 19⟩,⟨41,49,9,3,20,some 20⟩,⟨41,49,9,3,21,some 21⟩,⟨41,49,9,3,22,some 22⟩,⟨41,49,9,3,23,some 24⟩,⟨41,49,9,3,25,some 26⟩,⟨41,49,9,3,27,some 28⟩,⟨41,49,9,3,29,some 30⟩,⟨41,49,9,3,31,some 32⟩,⟨41,49,9,3,33,some 36⟩,⟨41,49,9,3,37,some 40⟩,⟨41,49,9,3,41,some 42⟩,⟨41,49,9,3,43,some 44⟩,⟨41,49,9,3,45,some 46⟩,⟨41,49,9,3,47,some 48⟩,⟨41,49,9,3,49,some 56⟩,⟨41,49,9,3,57,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,1,41,some 48⟩,⟨50,63,10,1,49,some 64⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 52⟩,⟨50,63,10,2,53,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 24⟩,⟨50,63,10,3,25,some 26⟩,⟨50,63,10,3,27,some 28⟩,⟨50,63,10,3,29,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 36⟩,⟨50,63,10,3,37,some 38⟩,⟨50,63,10,3,39,some 40⟩,⟨64,721,12,1,0,some 0⟩,⟨64,721,12,1,1,some 1⟩,⟨64,721,12,1,2,some 3⟩,⟨64,721,12,1,4,some 8⟩,⟨64,721,12,1,9,some 12⟩,⟨64,721,12,1,13,some 16⟩,⟨64,721,12,1,17,some 20⟩,⟨64,721,12,1,21,some 24⟩,⟨64,721,12,1,25,some 28⟩,⟨64,721,12,1,29,some 32⟩,⟨64,721,12,1,33,some 40⟩,⟨64,721,12,1,41,some 48⟩,⟨64,721,12,1,49,some 64⟩,⟨64,721,12,2,0,some 0⟩,⟨64,721,12,2,1,some 1⟩,⟨64,721,12,2,2,some 3⟩,⟨64,721,12,2,4,some 8⟩,⟨64,721,12,2,9,some 12⟩,⟨64,721,12,2,13,some 16⟩,⟨64,721,12,2,17,some 20⟩,⟨64,721,12,2,21,some 24⟩,⟨64,721,12,2,25,some 28⟩,⟨64,721,12,2,29,some 32⟩,⟨64,721,12,2,33,some 36⟩,⟨64,721,12,2,37,some 40⟩,⟨64,721,12,2,41,some 48⟩,⟨64,721,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (0:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed1
end Z6969Source1032

-- Source: Research6969.EarlyJoinHighDispatch1Band0
section Z6969Source1079
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band0
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_1025:Done (0:Fin 18) ⟨22,22,9,1,1025,none⟩:=entire EarlyJoinWholeRows.cell5 EarlyJoinWholeRows.checked5
private theorem tail1_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 1025:=leaf1_1025
private theorem leaf1_513:Done (0:Fin 18) ⟨22,22,9,1,513,some 1024⟩:=entire EarlyJoinWholeRows.cell4 EarlyJoinWholeRows.checked4
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 513:=join (leaf1_513) (tail1_1025 needed)
private theorem leaf1_257:Done (0:Fin 18) ⟨22,22,9,1,257,some 512⟩:=entire EarlyJoinWholeRows.cell3 EarlyJoinWholeRows.checked3
private theorem tail1_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 257:=join (leaf1_257) (tail1_513 needed)
private theorem leaf1_129 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,1,129,some 256⟩:=needed ⟨0,by decide⟩
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨22,22,9,1,97,some 128⟩:=entire EarlyJoinWholeRows.cell2 EarlyJoinWholeRows.checked2
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65:Done (0:Fin 18) ⟨22,22,9,1,65,some 96⟩:=entire EarlyJoinWholeRows.cell1 EarlyJoinWholeRows.checked1
private theorem tail1_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 65:=join (leaf1_65) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨22,22,9,1,0,some 64⟩:=entire EarlyJoinWholeRows.cell0 EarlyJoinWholeRows.checked0
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_2049:Done (0:Fin 18) ⟨22,22,9,2,2049,none⟩:=entire EarlyJoinWholeRows.cell12 EarlyJoinWholeRows.checked12
private theorem tail2_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 2049:=leaf2_2049
private theorem leaf2_1025:Done (0:Fin 18) ⟨22,22,9,2,1025,some 2048⟩:=power _ 257319 (by decide) EarlyJoinPowerReceipts.power0 (by decide) (by decide) (by decide)
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 1025:=join (leaf2_1025) (tail2_2049 needed)
private theorem leaf2_513:Done (0:Fin 18) ⟨22,22,9,2,513,some 1024⟩:=entire EarlyJoinWholeRows.cell11 EarlyJoinWholeRows.checked11
private theorem tail2_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 513:=join (leaf2_513) (tail2_1025 needed)
private theorem leaf2_257:Done (0:Fin 18) ⟨22,22,9,2,257,some 512⟩:=entire EarlyJoinWholeRows.cell10 EarlyJoinWholeRows.checked10
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 257:=join (leaf2_257) (tail2_513 needed)
private theorem leaf2_97:Done (0:Fin 18) ⟨22,22,9,2,97,some 256⟩:=entire EarlyJoinWholeRows.cell9 EarlyJoinWholeRows.checked9
private theorem tail2_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 97:=join (leaf2_97) (tail2_257 needed)
private theorem leaf2_41:Done (0:Fin 18) ⟨22,22,9,2,41,some 96⟩:=entire EarlyJoinWholeRows.cell8 EarlyJoinWholeRows.checked8
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 41:=join (leaf2_41) (tail2_97 needed)
private theorem leaf2_33:Done (0:Fin 18) ⟨22,22,9,2,33,some 40⟩:=entire EarlyJoinWholeRows.cell7 EarlyJoinWholeRows.checked7
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,29,some 32⟩:=needed ⟨7,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,25,some 28⟩:=needed ⟨6,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,21,some 24⟩:=needed ⟨5,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,17,some 20⟩:=needed ⟨4,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,13,some 16⟩:=needed ⟨3,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,9,some 12⟩:=needed ⟨2,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,4,some 8⟩:=needed ⟨1,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨22,22,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell6 EarlyJoinWholeRows.checked6
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_8193:Done (0:Fin 18) ⟨22,22,9,3,8193,none⟩:=entire EarlyJoinWholeRows.cell18 EarlyJoinWholeRows.checked18
private theorem tail3_8193 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 8193:=leaf3_8193
private theorem leaf3_4097:Done (0:Fin 18) ⟨22,22,9,3,4097,some 8192⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power3 (by decide) (by decide) (by decide)
private theorem tail3_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 4097:=join (leaf3_4097) (tail3_8193 needed)
private theorem leaf3_2049:Done (0:Fin 18) ⟨22,22,9,3,2049,some 4096⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power2 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (0:Fin 18) ⟨22,22,9,3,1025,some 2048⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power1 (by decide) (by decide) (by decide)
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,513,some 1024⟩:=needed ⟨14,by decide⟩
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 513:=join (leaf3_513 needed) (tail3_1025 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨22,22,9,3,129,some 512⟩:=entire EarlyJoinWholeRows.cell17 EarlyJoinWholeRows.checked17
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_41:Done (0:Fin 18) ⟨22,22,9,3,41,some 128⟩:=entire EarlyJoinWholeRows.cell16 EarlyJoinWholeRows.checked16
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 41:=join (leaf3_41) (tail3_129 needed)
private theorem leaf3_25:Done (0:Fin 18) ⟨22,22,9,3,25,some 40⟩:=entire EarlyJoinWholeRows.cell15 EarlyJoinWholeRows.checked15
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 25:=join (leaf3_25) (tail3_41 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,21,some 24⟩:=needed ⟨13,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,17,some 20⟩:=needed ⟨12,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,15,some 16⟩:=needed ⟨11,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 15:=join (leaf3_15 needed) (tail3_17 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,13,some 14⟩:=needed ⟨10,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,9,some 12⟩:=needed ⟨9,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,4,some 8⟩:=needed ⟨8,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨22,22,9,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell14 EarlyJoinWholeRows.checked14
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨22,22,9,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell13 EarlyJoinWholeRows.checked13
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_32769:Done (0:Fin 18) ⟨22,22,9,4,32769,none⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power8 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (0:Fin 18) ⟨22,22,9,4,8193,some 32768⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power7 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (0:Fin 18) ⟨22,22,9,4,4097,some 8192⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power6 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (0:Fin 18) ⟨22,22,9,4,2049,some 4096⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power5 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (0:Fin 18) ⟨22,22,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power4 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,4,513,some 1024⟩:=needed ⟨15,by decide⟩
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 513:=join (leaf4_513 needed) (tail4_1025 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨22,22,9,4,129,some 512⟩:=entire EarlyJoinWholeRows.cell22 EarlyJoinWholeRows.checked22
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 129:=join (leaf4_129) (tail4_513 needed)
private theorem leaf4_25:Done (0:Fin 18) ⟨22,22,9,4,25,some 128⟩:=entire EarlyJoinWholeRows.cell21 EarlyJoinWholeRows.checked21
private theorem tail4_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 25:=join (leaf4_25) (tail4_129 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨22,22,9,4,2,some 24⟩:=entire EarlyJoinWholeRows.cell20 EarlyJoinWholeRows.checked20
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 2:=join (leaf4_2) (tail4_25 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨22,22,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell19 EarlyJoinWholeRows.checked19
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (0:Fin 18) ⟨22,22,9,5,32769,none⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power13 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (0:Fin 18) ⟨22,22,9,5,8193,some 32768⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power12 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (0:Fin 18) ⟨22,22,9,5,4097,some 8192⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power11 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (0:Fin 18) ⟨22,22,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power10 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1537:Done (0:Fin 18) ⟨22,22,9,5,1537,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power9 (by decide) (by decide) (by decide)
private theorem tail5_1537 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 1537:=join (leaf5_1537) (tail5_2049 needed)
private theorem leaf5_1025 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,5,1025,some 1536⟩:=needed ⟨16,by decide⟩
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 1025:=join (leaf5_1025 needed) (tail5_1537 needed)
private theorem leaf5_513:Done (0:Fin 18) ⟨22,22,9,5,513,some 1024⟩:=entire EarlyJoinWholeRows.cell26 EarlyJoinWholeRows.checked26
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (0:Fin 18) ⟨22,22,9,5,129,some 512⟩:=entire EarlyJoinWholeRows.cell25 EarlyJoinWholeRows.checked25
private theorem tail5_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (0:Fin 18) ⟨22,22,9,5,2,some 128⟩:=entire EarlyJoinWholeRows.cell24 EarlyJoinWholeRows.checked24
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (0:Fin 18) ⟨22,22,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell23 EarlyJoinWholeRows.checked23
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (0:Fin 18) ⟨22,22,9,6,32769,none⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power18 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (0:Fin 18) ⟨22,22,9,6,8193,some 32768⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power17 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (0:Fin 18) ⟨22,22,9,6,4097,some 8192⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power16 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (0:Fin 18) ⟨22,22,9,6,2049,some 4096⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power15 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1537:Done (0:Fin 18) ⟨22,22,9,6,1537,some 2048⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power14 (by decide) (by decide) (by decide)
private theorem tail6_1537 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 1537:=join (leaf6_1537) (tail6_2049 needed)
private theorem leaf6_1025 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,6,1025,some 1536⟩:=needed ⟨17,by decide⟩
private theorem tail6_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 1025:=join (leaf6_1025 needed) (tail6_1537 needed)
private theorem leaf6_513:Done (0:Fin 18) ⟨22,22,9,6,513,some 1024⟩:=entire EarlyJoinWholeRows.cell30 EarlyJoinWholeRows.checked30
private theorem tail6_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 513:=join (leaf6_513) (tail6_1025 needed)
private theorem leaf6_257:Done (0:Fin 18) ⟨22,22,9,6,257,some 512⟩:=entire EarlyJoinWholeRows.cell29 EarlyJoinWholeRows.checked29
private theorem tail6_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 257:=join (leaf6_257) (tail6_513 needed)
private theorem leaf6_1:Done (0:Fin 18) ⟨22,22,9,6,1,some 256⟩:=entire EarlyJoinWholeRows.cell28 EarlyJoinWholeRows.checked28
private theorem tail6_1 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 1:=join (leaf6_1) (tail6_257 needed)
private theorem leaf6_0:Done (0:Fin 18) ⟨22,22,9,6,0,some 0⟩:=entire EarlyJoinWholeRows.cell27 EarlyJoinWholeRows.checked27
private theorem tail6_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 0:=join (leaf6_0) (tail6_1 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (0:Fin 18) 22 22 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinHighDispatch1Band0
end Z6969Source1079

-- Source: Research6969.EarlyJoinHighDispatch1Band1
section Z6969Source1087
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band1
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (0:Fin 18) ⟨23,24,9,1,513,none⟩:=entire EarlyJoinWholeRows.cell35 EarlyJoinWholeRows.checked35
private theorem tail1_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 513:=leaf1_513
private theorem leaf1_257:Done (0:Fin 18) ⟨23,24,9,1,257,some 512⟩:=entire EarlyJoinWholeRows.cell34 EarlyJoinWholeRows.checked34
private theorem tail1_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 257:=join (leaf1_257) (tail1_513 needed)
private theorem leaf1_129 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,1,129,some 256⟩:=needed ⟨18,by decide⟩
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨23,24,9,1,97,some 128⟩:=entire EarlyJoinWholeRows.cell33 EarlyJoinWholeRows.checked33
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65:Done (0:Fin 18) ⟨23,24,9,1,65,some 96⟩:=entire EarlyJoinWholeRows.cell32 EarlyJoinWholeRows.checked32
private theorem tail1_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 65:=join (leaf1_65) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨23,24,9,1,0,some 64⟩:=entire EarlyJoinWholeRows.cell31 EarlyJoinWholeRows.checked31
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_1025:Done (0:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinWholeRows.cell42 EarlyJoinWholeRows.checked42
private theorem tail2_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_513:Done (0:Fin 18) ⟨23,24,9,2,513,some 1024⟩:=entire EarlyJoinWholeRows.cell41 EarlyJoinWholeRows.checked41
private theorem tail2_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 513:=join (leaf2_513) (tail2_1025 needed)
private theorem leaf2_257:Done (0:Fin 18) ⟨23,24,9,2,257,some 512⟩:=entire EarlyJoinWholeRows.cell40 EarlyJoinWholeRows.checked40
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_513 needed)
private theorem leaf2_129:Done (0:Fin 18) ⟨23,24,9,2,129,some 256⟩:=entire EarlyJoinWholeRows.cell39 EarlyJoinWholeRows.checked39
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_65:Done (0:Fin 18) ⟨23,24,9,2,65,some 128⟩:=entire EarlyJoinWholeRows.cell38 EarlyJoinWholeRows.checked38
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 65:=join (leaf2_65) (tail2_129 needed)
private theorem leaf2_41:Done (0:Fin 18) ⟨23,24,9,2,41,some 64⟩:=entire EarlyJoinWholeRows.cell37 EarlyJoinWholeRows.checked37
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 41:=join (leaf2_41) (tail2_65 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,33,some 40⟩:=needed ⟨26,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,29,some 32⟩:=needed ⟨25,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨24,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,21,some 24⟩:=needed ⟨23,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨22,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨21,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨20,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨19,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell36 EarlyJoinWholeRows.checked36
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (0:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinWholeRows.cell50 EarlyJoinWholeRows.checked50
private theorem tail3_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (0:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (0:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power19 (by decide) (by decide) (by decide)
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=needed ⟨37,by decide⟩
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 513:=join (leaf3_513 needed) (tail3_1025 needed)
private theorem leaf3_257:Done (0:Fin 18) ⟨23,24,9,3,257,some 512⟩:=entire EarlyJoinWholeRows.cell49 EarlyJoinWholeRows.checked49
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨23,24,9,3,129,some 256⟩:=entire EarlyJoinWholeRows.cell48 EarlyJoinWholeRows.checked48
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨23,24,9,3,49,some 128⟩:=entire EarlyJoinWholeRows.cell47 EarlyJoinWholeRows.checked47
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_29:Done (0:Fin 18) ⟨23,24,9,3,29,some 48⟩:=entire EarlyJoinWholeRows.cell46 EarlyJoinWholeRows.checked46
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 29:=join (leaf3_29) (tail3_49 needed)
private theorem leaf3_25:Done (0:Fin 18) ⟨23,24,9,3,25,some 28⟩:=entire EarlyJoinWholeRows.cell45 EarlyJoinWholeRows.checked45
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 25:=join (leaf3_25) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,21,some 24⟩:=needed ⟨36,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,19,some 20⟩:=needed ⟨35,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,18,some 18⟩:=needed ⟨34,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,17,some 17⟩:=needed ⟨33,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,16,some 16⟩:=needed ⟨32,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,15,some 15⟩:=needed ⟨31,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,14,some 14⟩:=needed ⟨30,by decide⟩
private theorem tail3_14 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,13,some 13⟩:=needed ⟨29,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨28,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,4,some 8⟩:=needed ⟨27,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨23,24,9,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell44 EarlyJoinWholeRows.checked44
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨23,24,9,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell43 EarlyJoinWholeRows.checked43
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_32769:Done (0:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (0:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (0:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (0:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (0:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,4,513,some 1024⟩:=needed ⟨38,by decide⟩
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 513:=join (leaf4_513 needed) (tail4_1025 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨23,24,9,4,129,some 512⟩:=entire EarlyJoinWholeRows.cell55 EarlyJoinWholeRows.checked55
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 129:=join (leaf4_129) (tail4_513 needed)
private theorem leaf4_29:Done (0:Fin 18) ⟨23,24,9,4,29,some 128⟩:=entire EarlyJoinWholeRows.cell54 EarlyJoinWholeRows.checked54
private theorem tail4_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 29:=join (leaf4_29) (tail4_129 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨23,24,9,4,9,some 28⟩:=entire EarlyJoinWholeRows.cell53 EarlyJoinWholeRows.checked53
private theorem tail4_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 9:=join (leaf4_9) (tail4_29 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨23,24,9,4,2,some 8⟩:=entire EarlyJoinWholeRows.cell52 EarlyJoinWholeRows.checked52
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell51 EarlyJoinWholeRows.checked51
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (0:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (0:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (0:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (0:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (0:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=needed ⟨39,by decide⟩
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 513:=join (leaf5_513 needed) (tail5_1025 needed)
private theorem leaf5_97:Done (0:Fin 18) ⟨23,24,9,5,97,some 512⟩:=entire EarlyJoinWholeRows.cell58 EarlyJoinWholeRows.checked58
private theorem tail5_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 97:=join (leaf5_97) (tail5_513 needed)
private theorem leaf5_2:Done (0:Fin 18) ⟨23,24,9,5,2,some 96⟩:=entire EarlyJoinWholeRows.cell57 EarlyJoinWholeRows.checked57
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_97 needed)
private theorem leaf5_0:Done (0:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell56 EarlyJoinWholeRows.checked56
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (0:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (0:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (0:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (0:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (0:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771959 (by decide) EarlyJoinPowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_513 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,6,513,some 1024⟩:=needed ⟨40,by decide⟩
private theorem tail6_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 513:=join (leaf6_513 needed) (tail6_1025 needed)
private theorem leaf6_129:Done (0:Fin 18) ⟨23,24,9,6,129,some 512⟩:=entire EarlyJoinWholeRows.cell61 EarlyJoinWholeRows.checked61
private theorem tail6_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 129:=join (leaf6_129) (tail6_513 needed)
private theorem leaf6_1:Done (0:Fin 18) ⟨23,24,9,6,1,some 128⟩:=entire EarlyJoinWholeRows.cell60 EarlyJoinWholeRows.checked60
private theorem tail6_1 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 1:=join (leaf6_1) (tail6_129 needed)
private theorem leaf6_0:Done (0:Fin 18) ⟨23,24,9,6,0,some 0⟩:=entire EarlyJoinWholeRows.cell59 EarlyJoinWholeRows.checked59
private theorem tail6_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_1 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (0:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinHighDispatch1Band1
end Z6969Source1087

-- Source: Research6969.EarlyJoinHighDispatch1Band2
section Z6969Source1091
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_257:Done (0:Fin 18) ⟨25,27,9,1,257,none⟩:=entire EarlyJoinWholeRows.cell64 EarlyJoinWholeRows.checked64
private theorem tail1_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 257:=leaf1_257
private theorem leaf1_129 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,1,129,some 256⟩:=needed ⟨42,by decide⟩
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨25,27,9,1,97,some 128⟩:=entire EarlyJoinWholeRows.cell63 EarlyJoinWholeRows.checked63
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,1,65,some 96⟩:=needed ⟨41,by decide⟩
private theorem tail1_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 65:=join (leaf1_65 needed) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨25,27,9,1,0,some 64⟩:=entire EarlyJoinWholeRows.cell62 EarlyJoinWholeRows.checked62
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_513:Done (0:Fin 18) ⟨25,27,9,2,513,none⟩:=entire EarlyJoinWholeRows.cell71 EarlyJoinWholeRows.checked71
private theorem tail2_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 513:=leaf2_513
private theorem leaf2_257:Done (0:Fin 18) ⟨25,27,9,2,257,some 512⟩:=entire EarlyJoinWholeRows.cell70 EarlyJoinWholeRows.checked70
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_513 needed)
private theorem leaf2_129:Done (0:Fin 18) ⟨25,27,9,2,129,some 256⟩:=entire EarlyJoinWholeRows.cell69 EarlyJoinWholeRows.checked69
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_65:Done (0:Fin 18) ⟨25,27,9,2,65,some 128⟩:=entire EarlyJoinWholeRows.cell68 EarlyJoinWholeRows.checked68
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_129 needed)
private theorem leaf2_49:Done (0:Fin 18) ⟨25,27,9,2,49,some 64⟩:=entire EarlyJoinWholeRows.cell67 EarlyJoinWholeRows.checked67
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 49:=join (leaf2_49) (tail2_65 needed)
private theorem leaf2_41:Done (0:Fin 18) ⟨25,27,9,2,41,some 48⟩:=entire EarlyJoinWholeRows.cell66 EarlyJoinWholeRows.checked66
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,33,some 40⟩:=needed ⟨50,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,29,some 32⟩:=needed ⟨49,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨48,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨47,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨46,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨45,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨44,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨43,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell65 EarlyJoinWholeRows.checked65
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (0:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinWholeRows.cell79 EarlyJoinWholeRows.checked79
private theorem tail3_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (0:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power36 (by decide) (by decide) (by decide)
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (0:Fin 18) ⟨25,27,9,3,257,some 512⟩:=entire EarlyJoinWholeRows.cell78 EarlyJoinWholeRows.checked78
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨25,27,9,3,129,some 256⟩:=entire EarlyJoinWholeRows.cell77 EarlyJoinWholeRows.checked77
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨25,27,9,3,49,some 128⟩:=entire EarlyJoinWholeRows.cell76 EarlyJoinWholeRows.checked76
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_33:Done (0:Fin 18) ⟨25,27,9,3,33,some 48⟩:=entire EarlyJoinWholeRows.cell75 EarlyJoinWholeRows.checked75
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 33:=join (leaf3_33) (tail3_49 needed)
private theorem leaf3_29:Done (0:Fin 18) ⟨25,27,9,3,29,some 32⟩:=entire EarlyJoinWholeRows.cell74 EarlyJoinWholeRows.checked74
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 29:=join (leaf3_29) (tail3_33 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,25,some 28⟩:=needed ⟨63,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,23,some 24⟩:=needed ⟨62,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,21,some 22⟩:=needed ⟨61,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_23 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,20,some 20⟩:=needed ⟨60,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,19,some 19⟩:=needed ⟨59,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨58,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨57,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,16,some 16⟩:=needed ⟨56,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,15,some 15⟩:=needed ⟨55,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,14,some 14⟩:=needed ⟨54,by decide⟩
private theorem tail3_14 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,13,some 13⟩:=needed ⟨53,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨52,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,4,some 8⟩:=needed ⟨51,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨25,27,9,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell73 EarlyJoinWholeRows.checked73
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨25,27,9,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell72 EarlyJoinWholeRows.checked72
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_2049:Done (0:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinWholeRows.cell88 EarlyJoinWholeRows.checked88
private theorem tail4_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (0:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (0:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power37 (by decide) (by decide) (by decide)
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (0:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell87 EarlyJoinWholeRows.checked87
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨25,27,9,4,129,some 256⟩:=entire EarlyJoinWholeRows.cell86 EarlyJoinWholeRows.checked86
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_49:Done (0:Fin 18) ⟨25,27,9,4,49,some 128⟩:=entire EarlyJoinWholeRows.cell85 EarlyJoinWholeRows.checked85
private theorem tail4_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 49:=join (leaf4_49) (tail4_129 needed)
private theorem leaf4_21:Done (0:Fin 18) ⟨25,27,9,4,21,some 48⟩:=entire EarlyJoinWholeRows.cell84 EarlyJoinWholeRows.checked84
private theorem tail4_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 21:=join (leaf4_21) (tail4_49 needed)
private theorem leaf4_13:Done (0:Fin 18) ⟨25,27,9,4,13,some 20⟩:=entire EarlyJoinWholeRows.cell83 EarlyJoinWholeRows.checked83
private theorem tail4_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_21 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨25,27,9,4,9,some 12⟩:=entire EarlyJoinWholeRows.cell82 EarlyJoinWholeRows.checked82
private theorem tail4_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 9:=join (leaf4_9) (tail4_13 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨25,27,9,4,2,some 8⟩:=entire EarlyJoinWholeRows.cell81 EarlyJoinWholeRows.checked81
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell80 EarlyJoinWholeRows.checked80
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (0:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinWholeRows.cell93 EarlyJoinWholeRows.checked93
private theorem tail5_4097 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (0:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (0:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (0:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=power _ 643299 (by decide) EarlyJoinPowerReceipts.power39 (by decide) (by decide) (by decide)
private theorem tail5_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_257:Done (0:Fin 18) ⟨25,27,9,5,257,some 512⟩:=entire EarlyJoinWholeRows.cell92 EarlyJoinWholeRows.checked92
private theorem tail5_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 257:=join (leaf5_257) (tail5_513 needed)
private theorem leaf5_65:Done (0:Fin 18) ⟨25,27,9,5,65,some 256⟩:=entire EarlyJoinWholeRows.cell91 EarlyJoinWholeRows.checked91
private theorem tail5_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 65:=join (leaf5_65) (tail5_257 needed)
private theorem leaf5_2:Done (0:Fin 18) ⟨25,27,9,5,2,some 64⟩:=entire EarlyJoinWholeRows.cell90 EarlyJoinWholeRows.checked90
private theorem tail5_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_65 needed)
private theorem leaf5_0:Done (0:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinWholeRows.cell89 EarlyJoinWholeRows.checked89
private theorem tail5_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (0:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinHighDispatch1Band2
end Z6969Source1091

-- Source: Research6969.EarlyJoinHighDispatch1Band3
section Z6969Source1093
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band3
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_257:Done (0:Fin 18) ⟨28,32,9,1,257,none⟩:=entire EarlyJoinWholeRows.cell96 EarlyJoinWholeRows.checked96
private theorem tail1_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 257:=leaf1_257
private theorem leaf1_129 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,1,129,some 256⟩:=needed ⟨65,by decide⟩
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨28,32,9,1,97,some 128⟩:=entire EarlyJoinWholeRows.cell95 EarlyJoinWholeRows.checked95
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,1,65,some 96⟩:=needed ⟨64,by decide⟩
private theorem tail1_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 65:=join (leaf1_65 needed) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨28,32,9,1,0,some 64⟩:=entire EarlyJoinWholeRows.cell94 EarlyJoinWholeRows.checked94
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_257:Done (0:Fin 18) ⟨28,32,9,2,257,none⟩:=entire EarlyJoinWholeRows.cell100 EarlyJoinWholeRows.checked100
private theorem tail2_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 257:=leaf2_257
private theorem leaf2_129:Done (0:Fin 18) ⟨28,32,9,2,129,some 256⟩:=entire EarlyJoinWholeRows.cell99 EarlyJoinWholeRows.checked99
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_97:Done (0:Fin 18) ⟨28,32,9,2,97,some 128⟩:=entire EarlyJoinWholeRows.cell98 EarlyJoinWholeRows.checked98
private theorem tail2_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 97:=join (leaf2_97) (tail2_129 needed)
private theorem leaf2_65 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,65,some 96⟩:=needed ⟨76,by decide⟩
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 65:=join (leaf2_65 needed) (tail2_97 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,49,some 64⟩:=needed ⟨75,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,41,some 48⟩:=needed ⟨74,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,33,some 40⟩:=needed ⟨73,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,29,some 32⟩:=needed ⟨72,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,25,some 28⟩:=needed ⟨71,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,21,some 24⟩:=needed ⟨70,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,17,some 20⟩:=needed ⟨69,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,13,some 16⟩:=needed ⟨68,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,9,some 12⟩:=needed ⟨67,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,4,some 8⟩:=needed ⟨66,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨28,32,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell97 EarlyJoinWholeRows.checked97
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_513:Done (0:Fin 18) ⟨28,32,9,3,513,none⟩:=entire EarlyJoinWholeRows.cell108 EarlyJoinWholeRows.checked108
private theorem tail3_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 513:=leaf3_513
private theorem leaf3_257:Done (0:Fin 18) ⟨28,32,9,3,257,some 512⟩:=entire EarlyJoinWholeRows.cell107 EarlyJoinWholeRows.checked107
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨28,32,9,3,129,some 256⟩:=entire EarlyJoinWholeRows.cell106 EarlyJoinWholeRows.checked106
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_65:Done (0:Fin 18) ⟨28,32,9,3,65,some 128⟩:=entire EarlyJoinWholeRows.cell105 EarlyJoinWholeRows.checked105
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨28,32,9,3,49,some 64⟩:=entire EarlyJoinWholeRows.cell104 EarlyJoinWholeRows.checked104
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (0:Fin 18) ⟨28,32,9,3,41,some 48⟩:=entire EarlyJoinWholeRows.cell103 EarlyJoinWholeRows.checked103
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,33,some 40⟩:=needed ⟨92,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,29,some 32⟩:=needed ⟨91,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_27 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,27,some 28⟩:=needed ⟨90,by decide⟩
private theorem tail3_27 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,25,some 26⟩:=needed ⟨89,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,23,some 24⟩:=needed ⟨88,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,22,some 22⟩:=needed ⟨87,by decide⟩
private theorem tail3_22 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,21,some 21⟩:=needed ⟨86,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,20,some 20⟩:=needed ⟨85,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,19,some 19⟩:=needed ⟨84,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,18,some 18⟩:=needed ⟨83,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,17,some 17⟩:=needed ⟨82,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,16,some 16⟩:=needed ⟨81,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,15,some 15⟩:=needed ⟨80,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,13,some 14⟩:=needed ⟨79,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,9,some 12⟩:=needed ⟨78,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,4,some 8⟩:=needed ⟨77,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨28,32,9,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell102 EarlyJoinWholeRows.checked102
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨28,32,9,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell101 EarlyJoinWholeRows.checked101
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_1025:Done (0:Fin 18) ⟨28,32,9,4,1025,none⟩:=entire EarlyJoinWholeRows.cell117 EarlyJoinWholeRows.checked117
private theorem tail4_1025 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 1025:=leaf4_1025
private theorem leaf4_513:Done (0:Fin 18) ⟨28,32,9,4,513,some 1024⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power43 (by decide) (by decide) (by decide)
private theorem tail4_513 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (0:Fin 18) ⟨28,32,9,4,257,some 512⟩:=entire EarlyJoinWholeRows.cell116 EarlyJoinWholeRows.checked116
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨28,32,9,4,129,some 256⟩:=entire EarlyJoinWholeRows.cell115 EarlyJoinWholeRows.checked115
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_65:Done (0:Fin 18) ⟨28,32,9,4,65,some 128⟩:=entire EarlyJoinWholeRows.cell114 EarlyJoinWholeRows.checked114
private theorem tail4_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 65:=join (leaf4_65) (tail4_129 needed)
private theorem leaf4_33:Done (0:Fin 18) ⟨28,32,9,4,33,some 64⟩:=entire EarlyJoinWholeRows.cell113 EarlyJoinWholeRows.checked113
private theorem tail4_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 33:=join (leaf4_33) (tail4_65 needed)
private theorem leaf4_25:Done (0:Fin 18) ⟨28,32,9,4,25,some 32⟩:=entire EarlyJoinWholeRows.cell112 EarlyJoinWholeRows.checked112
private theorem tail4_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 25:=join (leaf4_25) (tail4_33 needed)
private theorem leaf4_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,4,21,some 24⟩:=needed ⟨95,by decide⟩
private theorem tail4_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 21:=join (leaf4_21 needed) (tail4_25 needed)
private theorem leaf4_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,4,17,some 20⟩:=needed ⟨94,by decide⟩
private theorem tail4_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 17:=join (leaf4_17 needed) (tail4_21 needed)
private theorem leaf4_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,4,13,some 16⟩:=needed ⟨93,by decide⟩
private theorem tail4_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 13:=join (leaf4_13 needed) (tail4_17 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨28,32,9,4,9,some 12⟩:=entire EarlyJoinWholeRows.cell111 EarlyJoinWholeRows.checked111
private theorem tail4_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 9:=join (leaf4_9) (tail4_13 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨28,32,9,4,2,some 8⟩:=entire EarlyJoinWholeRows.cell110 EarlyJoinWholeRows.checked110
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨28,32,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell109 EarlyJoinWholeRows.checked109
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 0:=join (leaf4_0) (tail4_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (0:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
end Research6969.EarlyJoinHighDispatch1Band3
end Z6969Source1093

-- Source: Research6969.EarlyJoinHighDispatch1Band4
section Z6969Source1096
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band4
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (0:Fin 18) ⟨33,40,9,1,129,none⟩:=entire EarlyJoinWholeRows.cell120 EarlyJoinWholeRows.checked120
private theorem tail1_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 129:=leaf1_129
private theorem leaf1_97:Done (0:Fin 18) ⟨33,40,9,1,97,some 128⟩:=entire EarlyJoinWholeRows.cell119 EarlyJoinWholeRows.checked119
private theorem tail1_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,1,65,some 96⟩:=needed ⟨96,by decide⟩
private theorem tail1_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 65:=join (leaf1_65 needed) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨33,40,9,1,0,some 64⟩:=entire EarlyJoinWholeRows.cell118 EarlyJoinWholeRows.checked118
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_129:Done (0:Fin 18) ⟨33,40,9,2,129,none⟩:=entire EarlyJoinWholeRows.cell123 EarlyJoinWholeRows.checked123
private theorem tail2_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 129:=leaf2_129
private theorem leaf2_97:Done (0:Fin 18) ⟨33,40,9,2,97,some 128⟩:=entire EarlyJoinWholeRows.cell122 EarlyJoinWholeRows.checked122
private theorem tail2_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 97:=join (leaf2_97) (tail2_129 needed)
private theorem leaf2_65 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,65,some 96⟩:=needed ⟨107,by decide⟩
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 65:=join (leaf2_65 needed) (tail2_97 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,49,some 64⟩:=needed ⟨106,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,41,some 48⟩:=needed ⟨105,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,33,some 40⟩:=needed ⟨104,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,29,some 32⟩:=needed ⟨103,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,25,some 28⟩:=needed ⟨102,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,21,some 24⟩:=needed ⟨101,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,17,some 20⟩:=needed ⟨100,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,13,some 16⟩:=needed ⟨99,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,9,some 12⟩:=needed ⟨98,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,4,some 8⟩:=needed ⟨97,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨33,40,9,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell121 EarlyJoinWholeRows.checked121
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_257:Done (0:Fin 18) ⟨33,40,9,3,257,none⟩:=entire EarlyJoinWholeRows.cell128 EarlyJoinWholeRows.checked128
private theorem tail3_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 257:=leaf3_257
private theorem leaf3_129:Done (0:Fin 18) ⟨33,40,9,3,129,some 256⟩:=entire EarlyJoinWholeRows.cell127 EarlyJoinWholeRows.checked127
private theorem tail3_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_97:Done (0:Fin 18) ⟨33,40,9,3,97,some 128⟩:=entire EarlyJoinWholeRows.cell126 EarlyJoinWholeRows.checked126
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 97:=join (leaf3_97) (tail3_129 needed)
private theorem leaf3_65 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,65,some 96⟩:=needed ⟨127,by decide⟩
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 65:=join (leaf3_65 needed) (tail3_97 needed)
private theorem leaf3_49 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,49,some 64⟩:=needed ⟨126,by decide⟩
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 49:=join (leaf3_49 needed) (tail3_65 needed)
private theorem leaf3_41 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,41,some 48⟩:=needed ⟨125,by decide⟩
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 41:=join (leaf3_41 needed) (tail3_49 needed)
private theorem leaf3_37 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,37,some 40⟩:=needed ⟨124,by decide⟩
private theorem tail3_37 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 37:=join (leaf3_37 needed) (tail3_41 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,33,some 36⟩:=needed ⟨123,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 33:=join (leaf3_33 needed) (tail3_37 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,29,some 32⟩:=needed ⟨122,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_27 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,27,some 28⟩:=needed ⟨121,by decide⟩
private theorem tail3_27 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,25,some 26⟩:=needed ⟨120,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,23,some 24⟩:=needed ⟨119,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,22,some 22⟩:=needed ⟨118,by decide⟩
private theorem tail3_22 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,21,some 21⟩:=needed ⟨117,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,20,some 20⟩:=needed ⟨116,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,19,some 19⟩:=needed ⟨115,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,18,some 18⟩:=needed ⟨114,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,17,some 17⟩:=needed ⟨113,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,16,some 16⟩:=needed ⟨112,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,15,some 15⟩:=needed ⟨111,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,13,some 14⟩:=needed ⟨110,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,9,some 12⟩:=needed ⟨109,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,4,some 8⟩:=needed ⟨108,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨33,40,9,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell125 EarlyJoinWholeRows.checked125
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨33,40,9,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell124 EarlyJoinWholeRows.checked124
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_257:Done (0:Fin 18) ⟨33,40,9,4,257,none⟩:=entire EarlyJoinWholeRows.cell136 EarlyJoinWholeRows.checked136
private theorem tail4_257 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 257:=leaf4_257
private theorem leaf4_129:Done (0:Fin 18) ⟨33,40,9,4,129,some 256⟩:=power _ 514639 (by decide) EarlyJoinPowerReceipts.power45 (by decide) (by decide) (by decide)
private theorem tail4_129 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_97:Done (0:Fin 18) ⟨33,40,9,4,97,some 128⟩:=entire EarlyJoinWholeRows.cell135 EarlyJoinWholeRows.checked135
private theorem tail4_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 97:=join (leaf4_97) (tail4_129 needed)
private theorem leaf4_65:Done (0:Fin 18) ⟨33,40,9,4,65,some 96⟩:=entire EarlyJoinWholeRows.cell134 EarlyJoinWholeRows.checked134
private theorem tail4_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 65:=join (leaf4_65) (tail4_97 needed)
private theorem leaf4_49:Done (0:Fin 18) ⟨33,40,9,4,49,some 64⟩:=entire EarlyJoinWholeRows.cell133 EarlyJoinWholeRows.checked133
private theorem tail4_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 49:=join (leaf4_49) (tail4_65 needed)
private theorem leaf4_41:Done (0:Fin 18) ⟨33,40,9,4,41,some 48⟩:=entire EarlyJoinWholeRows.cell132 EarlyJoinWholeRows.checked132
private theorem tail4_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 41:=join (leaf4_41) (tail4_49 needed)
private theorem leaf4_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,33,some 40⟩:=needed ⟨133,by decide⟩
private theorem tail4_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 33:=join (leaf4_33 needed) (tail4_41 needed)
private theorem leaf4_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,29,some 32⟩:=needed ⟨132,by decide⟩
private theorem tail4_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 29:=join (leaf4_29 needed) (tail4_33 needed)
private theorem leaf4_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,25,some 28⟩:=needed ⟨131,by decide⟩
private theorem tail4_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 25:=join (leaf4_25 needed) (tail4_29 needed)
private theorem leaf4_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,21,some 24⟩:=needed ⟨130,by decide⟩
private theorem tail4_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 21:=join (leaf4_21 needed) (tail4_25 needed)
private theorem leaf4_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,17,some 20⟩:=needed ⟨129,by decide⟩
private theorem tail4_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 17:=join (leaf4_17 needed) (tail4_21 needed)
private theorem leaf4_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,13,some 16⟩:=needed ⟨128,by decide⟩
private theorem tail4_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 13:=join (leaf4_13 needed) (tail4_17 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨33,40,9,4,9,some 12⟩:=entire EarlyJoinWholeRows.cell131 EarlyJoinWholeRows.checked131
private theorem tail4_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 9:=join (leaf4_9) (tail4_13 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨33,40,9,4,2,some 8⟩:=entire EarlyJoinWholeRows.cell130 EarlyJoinWholeRows.checked130
private theorem tail4_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨33,40,9,4,0,some 1⟩:=entire EarlyJoinWholeRows.cell129 EarlyJoinWholeRows.checked129
private theorem tail4_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 0:=join (leaf4_0) (tail4_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (0:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
end Research6969.EarlyJoinHighDispatch1Band4
end Z6969Source1096

-- Source: Research6969.EarlyJoinHighDispatch1Band5
section Z6969Source1097
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band5
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (0:Fin 18) 41 49 9 a 0:=by
  interval_cases a
  · exact
      join (entire cell137 checked137) <|
      join (needed ⟨134,by decide⟩) <|
      entire cell138 checked138
  · exact
      join (entire cell139 checked139) <|
      join (needed ⟨135,by decide⟩) <|
      join (needed ⟨136,by decide⟩) <|
      join (needed ⟨137,by decide⟩) <|
      join (needed ⟨138,by decide⟩) <|
      join (needed ⟨139,by decide⟩) <|
      join (needed ⟨140,by decide⟩) <|
      join (needed ⟨141,by decide⟩) <|
      join (needed ⟨142,by decide⟩) <|
      join (needed ⟨143,by decide⟩) <|
      join (needed ⟨144,by decide⟩) <|
      join (needed ⟨145,by decide⟩) <|
      join (needed ⟨146,by decide⟩) <|
      entire cell140 checked140
  · exact
      join (entire cell141 checked141) <|
      join (entire cell142 checked142) <|
      join (needed ⟨147,by decide⟩) <|
      join (needed ⟨148,by decide⟩) <|
      join (needed ⟨149,by decide⟩) <|
      join (needed ⟨150,by decide⟩) <|
      join (needed ⟨151,by decide⟩) <|
      join (needed ⟨152,by decide⟩) <|
      join (needed ⟨153,by decide⟩) <|
      join (needed ⟨154,by decide⟩) <|
      join (needed ⟨155,by decide⟩) <|
      join (needed ⟨156,by decide⟩) <|
      join (needed ⟨157,by decide⟩) <|
      join (needed ⟨158,by decide⟩) <|
      join (needed ⟨159,by decide⟩) <|
      join (needed ⟨160,by decide⟩) <|
      join (needed ⟨161,by decide⟩) <|
      join (needed ⟨162,by decide⟩) <|
      join (needed ⟨163,by decide⟩) <|
      join (needed ⟨164,by decide⟩) <|
      join (needed ⟨165,by decide⟩) <|
      join (needed ⟨166,by decide⟩) <|
      join (needed ⟨167,by decide⟩) <|
      join (needed ⟨168,by decide⟩) <|
      join (needed ⟨169,by decide⟩) <|
      join (needed ⟨170,by decide⟩) <|
      join (needed ⟨171,by decide⟩) <|
      entire cell143 checked143
end Research6969.EarlyJoinHighDispatch1Band5
end Z6969Source1097

-- Source: Research6969.EarlyJoinHighDispatch1Band6
section Z6969Source1098
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band6
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_65:Done (0:Fin 18) ⟨50,63,10,1,65,none⟩:=entire EarlyJoinWholeRows.cell145 EarlyJoinWholeRows.checked145
private theorem tail1_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 65:=leaf1_65
private theorem leaf1_49 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,1,49,some 64⟩:=needed ⟨173,by decide⟩
private theorem tail1_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 49:=join (leaf1_49 needed) (tail1_65 needed)
private theorem leaf1_41 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,1,41,some 48⟩:=needed ⟨172,by decide⟩
private theorem tail1_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 41:=join (leaf1_41 needed) (tail1_49 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨50,63,10,1,0,some 40⟩:=entire EarlyJoinWholeRows.cell144 EarlyJoinWholeRows.checked144
private theorem tail1_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_41 needed)
private theorem leaf2_65:Done (0:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinWholeRows.cell147 EarlyJoinWholeRows.checked147
private theorem tail2_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨188,by decide⟩
private theorem tail2_61 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨187,by decide⟩
private theorem tail2_59 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨186,by decide⟩
private theorem tail2_58 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨185,by decide⟩
private theorem tail2_57 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_53 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,53,some 56⟩:=needed ⟨184,by decide⟩
private theorem tail2_53 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_57 needed)
private theorem leaf2_49 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,49,some 52⟩:=needed ⟨183,by decide⟩
private theorem tail2_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_53 needed)
private theorem leaf2_41 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨182,by decide⟩
private theorem tail2_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨181,by decide⟩
private theorem tail2_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨180,by decide⟩
private theorem tail2_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨179,by decide⟩
private theorem tail2_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨178,by decide⟩
private theorem tail2_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨177,by decide⟩
private theorem tail2_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨176,by decide⟩
private theorem tail2_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨175,by decide⟩
private theorem tail2_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨174,by decide⟩
private theorem tail2_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinWholeRows.cell146 EarlyJoinWholeRows.checked146
private theorem tail2_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (0:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinWholeRows.cell150 EarlyJoinWholeRows.checked150
private theorem tail3_97 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (0:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (0:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385979 (by decide) EarlyJoinPowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_39 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,39,some 40⟩:=needed ⟨207,by decide⟩
private theorem tail3_39 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_41 needed)
private theorem leaf3_37 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,37,some 38⟩:=needed ⟨206,by decide⟩
private theorem tail3_37 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_39 needed)
private theorem leaf3_33 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,33,some 36⟩:=needed ⟨205,by decide⟩
private theorem tail3_33 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_37 needed)
private theorem leaf3_31 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨204,by decide⟩
private theorem tail3_31 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_29 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,29,some 30⟩:=needed ⟨203,by decide⟩
private theorem tail3_29 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_31 needed)
private theorem leaf3_27 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,27,some 28⟩:=needed ⟨202,by decide⟩
private theorem tail3_27 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,25,some 26⟩:=needed ⟨201,by decide⟩
private theorem tail3_25 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,23,some 24⟩:=needed ⟨200,by decide⟩
private theorem tail3_23 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨199,by decide⟩
private theorem tail3_22 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨198,by decide⟩
private theorem tail3_21 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨197,by decide⟩
private theorem tail3_20 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨196,by decide⟩
private theorem tail3_19 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨195,by decide⟩
private theorem tail3_18 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨194,by decide⟩
private theorem tail3_17 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨193,by decide⟩
private theorem tail3_16 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨192,by decide⟩
private theorem tail3_15 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,13,some 14⟩:=needed ⟨191,by decide⟩
private theorem tail3_13 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨190,by decide⟩
private theorem tail3_9 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨189,by decide⟩
private theorem tail3_4 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨50,63,10,3,2,some 3⟩:=entire EarlyJoinWholeRows.cell149 EarlyJoinWholeRows.checked149
private theorem tail3_2 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨50,63,10,3,0,some 1⟩:=entire EarlyJoinWholeRows.cell148 EarlyJoinWholeRows.checked148
private theorem tail3_0 (needed:EarlyJoinHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_2 needed)
theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (0:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinHighDispatch1Band6
end Z6969Source1098

-- Source: Research6969.EarlyJoinHighDispatch1Band7
section Z6969Source1099
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatch1Band7
open EarlyJoinNormalRoute EarlyJoinWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
    Tail (0:Fin 18) 64 721 12 a 0:=by
  interval_cases a
  · exact
      join (needed ⟨208,by decide⟩) <|
      join (needed ⟨209,by decide⟩) <|
      join (needed ⟨210,by decide⟩) <|
      join (needed ⟨211,by decide⟩) <|
      join (needed ⟨212,by decide⟩) <|
      join (needed ⟨213,by decide⟩) <|
      join (needed ⟨214,by decide⟩) <|
      join (needed ⟨215,by decide⟩) <|
      join (needed ⟨216,by decide⟩) <|
      join (needed ⟨217,by decide⟩) <|
      join (needed ⟨218,by decide⟩) <|
      join (needed ⟨219,by decide⟩) <|
      join (needed ⟨220,by decide⟩) <|
      entire cell151 checked151
  · exact
      join (needed ⟨221,by decide⟩) <|
      join (needed ⟨222,by decide⟩) <|
      join (needed ⟨223,by decide⟩) <|
      join (needed ⟨224,by decide⟩) <|
      join (needed ⟨225,by decide⟩) <|
      join (needed ⟨226,by decide⟩) <|
      join (needed ⟨227,by decide⟩) <|
      join (needed ⟨228,by decide⟩) <|
      join (needed ⟨229,by decide⟩) <|
      join (needed ⟨230,by decide⟩) <|
      join (needed ⟨231,by decide⟩) <|
      join (needed ⟨232,by decide⟩) <|
      join (needed ⟨233,by decide⟩) <|
      join (needed ⟨234,by decide⟩) <|
      entire cell152 checked152
end Research6969.EarlyJoinHighDispatch1Band7
end Z6969Source1099

-- Source: Research6969.EarlyJoinHighDispatchSeed1
section Z6969Source1100
set_option autoImplicit true
namespace Research6969.EarlyJoinHighDispatchSeed1
open EarlyJoinNormalRoute EarlyJoinHighPackets
open EarlyJoinNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinHighPendingSeed1.Required) (s:State (0:Fin 18)):s.labels.card≤EarlyJoinCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinSpread.lower_bound s.high
  have last:=EarlyJoinOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinSpread.maxGraph b): Tail (0:Fin 18) (Checkpoint.EarlyJoinSpread.grade b) (EarlyJoinOrdinaryComplete.upper (savedMainGrade 0+savedRescueGrade 0) b) (Checkpoint.EarlyJoinSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinHighDispatch1Band0.allDegrees need a p h
    · exact EarlyJoinHighDispatch1Band1.allDegrees need a p h
    · exact EarlyJoinHighDispatch1Band2.allDegrees need a p h
    · exact EarlyJoinHighDispatch1Band3.allDegrees need a p h
    · exact EarlyJoinHighDispatch1Band4.allDegrees need a p h
    · exact EarlyJoinHighDispatch1Band5.allDegrees need a p h
    · exact EarlyJoinHighDispatch1Band6.allDegrees need a p h
    · exact EarlyJoinHighDispatch1Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinHighDispatchSeed1
end Z6969Source1100

-- Source: Research6969.EarlyJoinHighPendingSeed2
section Z6969Source1101
set_option autoImplicit true
namespace Research6969.EarlyJoinHighPendingSeed2
open EarlyJoinNormalRoute
def regions:Array Region:=#[⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,2,29,some 32⟩,⟨23,24,9,3,4,some 8⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 13⟩,⟨23,24,9,3,14,some 14⟩,⟨23,24,9,3,15,some 15⟩,⟨23,24,9,3,16,some 16⟩,⟨23,24,9,3,17,some 20⟩,⟨23,24,9,3,21,some 24⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,2,29,some 32⟩,⟨25,27,9,2,33,some 40⟩,⟨25,27,9,3,4,some 8⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 13⟩,⟨25,27,9,3,14,some 14⟩,⟨25,27,9,3,15,some 15⟩,⟨25,27,9,3,16,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 19⟩,⟨25,27,9,3,20,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨25,27,9,3,25,some 28⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,2,33,some 40⟩,⟨28,32,9,3,4,some 8⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 13⟩,⟨28,32,9,3,14,some 14⟩,⟨28,32,9,3,15,some 15⟩,⟨28,32,9,3,16,some 16⟩,⟨28,32,9,3,17,some 17⟩,⟨28,32,9,3,18,some 18⟩,⟨28,32,9,3,19,some 19⟩,⟨28,32,9,3,20,some 20⟩,⟨28,32,9,3,21,some 21⟩,⟨28,32,9,3,22,some 22⟩,⟨28,32,9,3,23,some 23⟩,⟨28,32,9,3,24,some 24⟩,⟨28,32,9,3,25,some 28⟩,⟨28,32,9,3,29,some 32⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,33,some 40⟩,⟨33,40,9,2,41,some 48⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,2,65,some 96⟩,⟨33,40,9,3,4,some 8⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 13⟩,⟨33,40,9,3,14,some 14⟩,⟨33,40,9,3,15,some 15⟩,⟨33,40,9,3,16,some 16⟩,⟨33,40,9,3,17,some 17⟩,⟨33,40,9,3,18,some 18⟩,⟨33,40,9,3,19,some 19⟩,⟨33,40,9,3,20,some 20⟩,⟨33,40,9,3,21,some 21⟩,⟨33,40,9,3,22,some 22⟩,⟨33,40,9,3,23,some 23⟩,⟨33,40,9,3,24,some 24⟩,⟨33,40,9,3,25,some 25⟩,⟨33,40,9,3,26,some 26⟩,⟨33,40,9,3,27,some 28⟩,⟨33,40,9,3,29,some 30⟩,⟨33,40,9,3,31,some 32⟩,⟨33,40,9,3,33,some 40⟩,⟨33,40,9,3,41,some 48⟩,⟨33,40,9,3,49,some 64⟩,⟨33,40,9,4,17,some 20⟩,⟨33,40,9,4,21,some 24⟩,⟨33,40,9,4,25,some 28⟩,⟨33,40,9,4,29,some 32⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 56⟩,⟨41,49,9,2,57,some 64⟩,⟨41,49,9,2,65,some 96⟩,⟨41,49,9,3,4,some 8⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 13⟩,⟨41,49,9,3,14,some 14⟩,⟨41,49,9,3,15,some 15⟩,⟨41,49,9,3,16,some 16⟩,⟨41,49,9,3,17,some 17⟩,⟨41,49,9,3,18,some 18⟩,⟨41,49,9,3,19,some 19⟩,⟨41,49,9,3,20,some 20⟩,⟨41,49,9,3,21,some 21⟩,⟨41,49,9,3,22,some 22⟩,⟨41,49,9,3,23,some 23⟩,⟨41,49,9,3,24,some 24⟩,⟨41,49,9,3,25,some 25⟩,⟨41,49,9,3,26,some 26⟩,⟨41,49,9,3,27,some 28⟩,⟨41,49,9,3,29,some 30⟩,⟨41,49,9,3,31,some 32⟩,⟨41,49,9,3,33,some 34⟩,⟨41,49,9,3,35,some 36⟩,⟨41,49,9,3,37,some 38⟩,⟨41,49,9,3,39,some 40⟩,⟨41,49,9,3,41,some 44⟩,⟨41,49,9,3,45,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 52⟩,⟨50,63,10,2,53,some 54⟩,⟨50,63,10,2,55,some 55⟩,⟨50,63,10,2,56,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 13⟩,⟨50,63,10,3,14,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 23⟩,⟨50,63,10,3,24,some 24⟩,⟨50,63,10,3,25,some 25⟩,⟨50,63,10,3,26,some 26⟩,⟨50,63,10,3,27,some 28⟩,⟨50,63,10,3,29,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 34⟩,⟨50,63,10,3,35,some 36⟩,⟨50,63,10,3,37,some 38⟩,⟨50,63,10,3,39,some 39⟩,⟨64,722,12,1,0,some 0⟩,⟨64,722,12,1,1,some 1⟩,⟨64,722,12,1,2,some 3⟩,⟨64,722,12,1,4,some 8⟩,⟨64,722,12,1,9,some 12⟩,⟨64,722,12,1,13,some 16⟩,⟨64,722,12,1,17,some 20⟩,⟨64,722,12,1,21,some 24⟩,⟨64,722,12,1,25,some 28⟩,⟨64,722,12,1,29,some 32⟩,⟨64,722,12,1,33,some 40⟩,⟨64,722,12,1,41,some 48⟩,⟨64,722,12,1,49,some 64⟩,⟨64,722,12,2,4,some 8⟩,⟨64,722,12,2,9,some 12⟩,⟨64,722,12,2,13,some 16⟩,⟨64,722,12,2,17,some 20⟩,⟨64,722,12,2,21,some 24⟩,⟨64,722,12,2,25,some 28⟩,⟨64,722,12,2,29,some 32⟩,⟨64,722,12,2,33,some 36⟩,⟨64,722,12,2,37,some 40⟩,⟨64,722,12,2,41,some 44⟩,⟨64,722,12,2,45,some 48⟩,⟨64,722,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (1:Fin 18) (atIndex j)
end Research6969.EarlyJoinHighPendingSeed2
end Z6969Source1101

-- Source: Research6969.EarlyJoinSharedGradeInvoice2
section Z6969Source1102
set_option autoImplicit true
namespace Research6969.EarlyJoinSharedGradeInvoice2
open EarlyJoinNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 22) : Done (1 : Fin 18) r := by
  apply small r 22 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinNormalPacket.NormalCatalogue.seed (1 : Fin 18) = 2 from rfl]
  exact EarlyJoinExtendedBills.bill2
end Research6969.EarlyJoinSharedGradeInvoice2
end Z6969Source1102
