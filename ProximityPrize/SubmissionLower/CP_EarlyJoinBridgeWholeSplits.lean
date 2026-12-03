import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeWholeRows0_7c0c3157233c3fec
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgePairComparison
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeStockRoutes0
section Merged_CP_EarlyJoinBridgeStockRoutes0

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHighPendingSeed1
section Z6969Source1032
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed1
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨22,22,9,1,129,some 256⟩,⟨22,22,9,2,4,some 8⟩,⟨22,22,9,2,9,some 12⟩,⟨22,22,9,2,13,some 16⟩,⟨22,22,9,2,17,some 20⟩,⟨22,22,9,2,21,some 24⟩,⟨22,22,9,2,25,some 28⟩,⟨22,22,9,2,29,some 32⟩,⟨22,22,9,3,4,some 8⟩,⟨22,22,9,3,9,some 12⟩,⟨22,22,9,3,13,some 14⟩,⟨22,22,9,3,15,some 16⟩,⟨22,22,9,3,17,some 20⟩,⟨22,22,9,3,21,some 24⟩,⟨22,22,9,3,513,some 1024⟩,⟨22,22,9,4,513,some 1024⟩,⟨22,22,9,5,1025,some 1536⟩,⟨22,22,9,6,1025,some 1536⟩,⟨23,24,9,1,129,some 256⟩,⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,2,29,some 32⟩,⟨23,24,9,2,33,some 40⟩,⟨23,24,9,3,4,some 8⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 13⟩,⟨23,24,9,3,14,some 14⟩,⟨23,24,9,3,15,some 15⟩,⟨23,24,9,3,16,some 16⟩,⟨23,24,9,3,17,some 17⟩,⟨23,24,9,3,18,some 18⟩,⟨23,24,9,3,19,some 20⟩,⟨23,24,9,3,21,some 24⟩,⟨23,24,9,3,513,some 1024⟩,⟨23,24,9,4,513,some 1024⟩,⟨23,24,9,5,513,some 1024⟩,⟨23,24,9,6,513,some 1024⟩,⟨25,27,9,1,65,some 96⟩,⟨25,27,9,1,129,some 256⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,2,29,some 32⟩,⟨25,27,9,2,33,some 40⟩,⟨25,27,9,3,4,some 8⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 13⟩,⟨25,27,9,3,14,some 14⟩,⟨25,27,9,3,15,some 15⟩,⟨25,27,9,3,16,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 19⟩,⟨25,27,9,3,20,some 20⟩,⟨25,27,9,3,21,some 22⟩,⟨25,27,9,3,23,some 24⟩,⟨25,27,9,3,25,some 28⟩,⟨28,32,9,1,65,some 96⟩,⟨28,32,9,1,129,some 256⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,2,33,some 40⟩,⟨28,32,9,2,41,some 48⟩,⟨28,32,9,2,49,some 64⟩,⟨28,32,9,2,65,some 96⟩,⟨28,32,9,3,4,some 8⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 14⟩,⟨28,32,9,3,15,some 15⟩,⟨28,32,9,3,16,some 16⟩,⟨28,32,9,3,17,some 17⟩,⟨28,32,9,3,18,some 18⟩,⟨28,32,9,3,19,some 19⟩,⟨28,32,9,3,20,some 20⟩,⟨28,32,9,3,21,some 21⟩,⟨28,32,9,3,22,some 22⟩,⟨28,32,9,3,23,some 24⟩,⟨28,32,9,3,25,some 26⟩,⟨28,32,9,3,27,some 28⟩,⟨28,32,9,3,29,some 32⟩,⟨28,32,9,3,33,some 40⟩,⟨28,32,9,4,13,some 16⟩,⟨28,32,9,4,17,some 20⟩,⟨28,32,9,4,21,some 24⟩,⟨33,40,9,1,65,some 96⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,33,some 40⟩,⟨33,40,9,2,41,some 48⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,2,65,some 96⟩,⟨33,40,9,3,4,some 8⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 14⟩,⟨33,40,9,3,15,some 15⟩,⟨33,40,9,3,16,some 16⟩,⟨33,40,9,3,17,some 17⟩,⟨33,40,9,3,18,some 18⟩,⟨33,40,9,3,19,some 19⟩,⟨33,40,9,3,20,some 20⟩,⟨33,40,9,3,21,some 21⟩,⟨33,40,9,3,22,some 22⟩,⟨33,40,9,3,23,some 24⟩,⟨33,40,9,3,25,some 26⟩,⟨33,40,9,3,27,some 28⟩,⟨33,40,9,3,29,some 32⟩,⟨33,40,9,3,33,some 36⟩,⟨33,40,9,3,37,some 40⟩,⟨33,40,9,3,41,some 48⟩,⟨33,40,9,3,49,some 64⟩,⟨33,40,9,3,65,some 96⟩,⟨33,40,9,4,13,some 16⟩,⟨33,40,9,4,17,some 20⟩,⟨33,40,9,4,21,some 24⟩,⟨33,40,9,4,25,some 28⟩,⟨33,40,9,4,29,some 32⟩,⟨33,40,9,4,33,some 40⟩,⟨41,49,9,1,65,some 96⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 56⟩,⟨41,49,9,2,57,some 64⟩,⟨41,49,9,2,65,some 96⟩,⟨41,49,9,3,4,some 8⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 14⟩,⟨41,49,9,3,15,some 15⟩,⟨41,49,9,3,16,some 16⟩,⟨41,49,9,3,17,some 17⟩,⟨41,49,9,3,18,some 18⟩,⟨41,49,9,3,19,some 19⟩,⟨41,49,9,3,20,some 20⟩,⟨41,49,9,3,21,some 21⟩,⟨41,49,9,3,22,some 22⟩,⟨41,49,9,3,23,some 24⟩,⟨41,49,9,3,25,some 26⟩,⟨41,49,9,3,27,some 28⟩,⟨41,49,9,3,29,some 30⟩,⟨41,49,9,3,31,some 32⟩,⟨41,49,9,3,33,some 36⟩,⟨41,49,9,3,37,some 40⟩,⟨41,49,9,3,41,some 42⟩,⟨41,49,9,3,43,some 44⟩,⟨41,49,9,3,45,some 46⟩,⟨41,49,9,3,47,some 48⟩,⟨41,49,9,3,49,some 56⟩,⟨41,49,9,3,57,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,1,41,some 48⟩,⟨50,63,10,1,49,some 64⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 52⟩,⟨50,63,10,2,53,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 24⟩,⟨50,63,10,3,25,some 26⟩,⟨50,63,10,3,27,some 28⟩,⟨50,63,10,3,29,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 36⟩,⟨50,63,10,3,37,some 38⟩,⟨50,63,10,3,39,some 40⟩,⟨64,721,12,1,0,some 0⟩,⟨64,721,12,1,1,some 1⟩,⟨64,721,12,1,2,some 3⟩,⟨64,721,12,1,4,some 8⟩,⟨64,721,12,1,9,some 12⟩,⟨64,721,12,1,13,some 16⟩,⟨64,721,12,1,17,some 20⟩,⟨64,721,12,1,21,some 24⟩,⟨64,721,12,1,25,some 28⟩,⟨64,721,12,1,29,some 32⟩,⟨64,721,12,1,33,some 40⟩,⟨64,721,12,1,41,some 48⟩,⟨64,721,12,1,49,some 64⟩,⟨64,721,12,2,0,some 0⟩,⟨64,721,12,2,1,some 1⟩,⟨64,721,12,2,2,some 3⟩,⟨64,721,12,2,4,some 8⟩,⟨64,721,12,2,9,some 12⟩,⟨64,721,12,2,13,some 16⟩,⟨64,721,12,2,17,some 20⟩,⟨64,721,12,2,21,some 24⟩,⟨64,721,12,2,25,some 28⟩,⟨64,721,12,2,29,some 32⟩,⟨64,721,12,2,33,some 36⟩,⟨64,721,12,2,37,some 40⟩,⟨64,721,12,2,41,some 48⟩,⟨64,721,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (0:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed1
end Z6969Source1032

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band0
section Z6969Source1079
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band0
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_1025:Done (0:Fin 18) ⟨22,22,9,1,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell5 EarlyJoinBridgeWholeRows.checked5
private theorem tail1_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 1025:=leaf1_1025
private theorem leaf1_513:Done (0:Fin 18) ⟨22,22,9,1,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell4 EarlyJoinBridgeWholeRows.checked4
private theorem tail1_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 513:=join (leaf1_513) (tail1_1025 needed)
private theorem leaf1_257:Done (0:Fin 18) ⟨22,22,9,1,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell3 EarlyJoinBridgeWholeRows.checked3
private theorem tail1_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 257:=join (leaf1_257) (tail1_513 needed)
private theorem leaf1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,1,129,some 256⟩:=needed ⟨0,by decide⟩
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨22,22,9,1,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell2 EarlyJoinBridgeWholeRows.checked2
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65:Done (0:Fin 18) ⟨22,22,9,1,65,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell1 EarlyJoinBridgeWholeRows.checked1
private theorem tail1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 65:=join (leaf1_65) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨22,22,9,1,0,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell0 EarlyJoinBridgeWholeRows.checked0
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_2049:Done (0:Fin 18) ⟨22,22,9,2,2049,none⟩:=entire EarlyJoinBridgeWholeRows.cell12 EarlyJoinBridgeWholeRows.checked12
private theorem tail2_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 2049:=leaf2_2049
private theorem leaf2_1025:Done (0:Fin 18) ⟨22,22,9,2,1025,some 2048⟩:=power _ 257277 (by decide) EarlyJoinBridgePowerReceipts.power0 (by decide) (by decide) (by decide)
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 1025:=join (leaf2_1025) (tail2_2049 needed)
private theorem leaf2_513:Done (0:Fin 18) ⟨22,22,9,2,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell11 EarlyJoinBridgeWholeRows.checked11
private theorem tail2_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 513:=join (leaf2_513) (tail2_1025 needed)
private theorem leaf2_257:Done (0:Fin 18) ⟨22,22,9,2,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell10 EarlyJoinBridgeWholeRows.checked10
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 257:=join (leaf2_257) (tail2_513 needed)
private theorem leaf2_97:Done (0:Fin 18) ⟨22,22,9,2,97,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell9 EarlyJoinBridgeWholeRows.checked9
private theorem tail2_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 97:=join (leaf2_97) (tail2_257 needed)
private theorem leaf2_41:Done (0:Fin 18) ⟨22,22,9,2,41,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell8 EarlyJoinBridgeWholeRows.checked8
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 41:=join (leaf2_41) (tail2_97 needed)
private theorem leaf2_33:Done (0:Fin 18) ⟨22,22,9,2,33,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell7 EarlyJoinBridgeWholeRows.checked7
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 33:=join (leaf2_33) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,29,some 32⟩:=needed ⟨7,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,25,some 28⟩:=needed ⟨6,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,21,some 24⟩:=needed ⟨5,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,17,some 20⟩:=needed ⟨4,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,13,some 16⟩:=needed ⟨3,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,9,some 12⟩:=needed ⟨2,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,2,4,some 8⟩:=needed ⟨1,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨22,22,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell6 EarlyJoinBridgeWholeRows.checked6
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_8193:Done (0:Fin 18) ⟨22,22,9,3,8193,none⟩:=entire EarlyJoinBridgeWholeRows.cell18 EarlyJoinBridgeWholeRows.checked18
private theorem tail3_8193 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 8193:=leaf3_8193
private theorem leaf3_4097:Done (0:Fin 18) ⟨22,22,9,3,4097,some 8192⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power3 (by decide) (by decide) (by decide)
private theorem tail3_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 4097:=join (leaf3_4097) (tail3_8193 needed)
private theorem leaf3_2049:Done (0:Fin 18) ⟨22,22,9,3,2049,some 4096⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power2 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (0:Fin 18) ⟨22,22,9,3,1025,some 2048⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power1 (by decide) (by decide) (by decide)
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,513,some 1024⟩:=needed ⟨14,by decide⟩
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 513:=join (leaf3_513 needed) (tail3_1025 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨22,22,9,3,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell17 EarlyJoinBridgeWholeRows.checked17
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_41:Done (0:Fin 18) ⟨22,22,9,3,41,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell16 EarlyJoinBridgeWholeRows.checked16
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 41:=join (leaf3_41) (tail3_129 needed)
private theorem leaf3_25:Done (0:Fin 18) ⟨22,22,9,3,25,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell15 EarlyJoinBridgeWholeRows.checked15
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 25:=join (leaf3_25) (tail3_41 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,21,some 24⟩:=needed ⟨13,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,17,some 20⟩:=needed ⟨12,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,15,some 16⟩:=needed ⟨11,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 15:=join (leaf3_15 needed) (tail3_17 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,13,some 14⟩:=needed ⟨10,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,9,some 12⟩:=needed ⟨9,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,3,4,some 8⟩:=needed ⟨8,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨22,22,9,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell14 EarlyJoinBridgeWholeRows.checked14
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨22,22,9,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell13 EarlyJoinBridgeWholeRows.checked13
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_32769:Done (0:Fin 18) ⟨22,22,9,4,32769,none⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power8 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (0:Fin 18) ⟨22,22,9,4,8193,some 32768⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power7 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (0:Fin 18) ⟨22,22,9,4,4097,some 8192⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power6 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (0:Fin 18) ⟨22,22,9,4,2049,some 4096⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power5 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (0:Fin 18) ⟨22,22,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power4 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,4,513,some 1024⟩:=needed ⟨15,by decide⟩
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 513:=join (leaf4_513 needed) (tail4_1025 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨22,22,9,4,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell22 EarlyJoinBridgeWholeRows.checked22
private theorem tail4_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 129:=join (leaf4_129) (tail4_513 needed)
private theorem leaf4_25:Done (0:Fin 18) ⟨22,22,9,4,25,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell21 EarlyJoinBridgeWholeRows.checked21
private theorem tail4_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 25:=join (leaf4_25) (tail4_129 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨22,22,9,4,2,some 24⟩:=entire EarlyJoinBridgeWholeRows.cell20 EarlyJoinBridgeWholeRows.checked20
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 2:=join (leaf4_2) (tail4_25 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨22,22,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell19 EarlyJoinBridgeWholeRows.checked19
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (0:Fin 18) ⟨22,22,9,5,32769,none⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power13 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (0:Fin 18) ⟨22,22,9,5,8193,some 32768⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power12 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (0:Fin 18) ⟨22,22,9,5,4097,some 8192⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power11 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (0:Fin 18) ⟨22,22,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power10 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1537:Done (0:Fin 18) ⟨22,22,9,5,1537,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power9 (by decide) (by decide) (by decide)
private theorem tail5_1537 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 1537:=join (leaf5_1537) (tail5_2049 needed)
private theorem leaf5_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,5,1025,some 1536⟩:=needed ⟨16,by decide⟩
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 1025:=join (leaf5_1025 needed) (tail5_1537 needed)
private theorem leaf5_513:Done (0:Fin 18) ⟨22,22,9,5,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell26 EarlyJoinBridgeWholeRows.checked26
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (0:Fin 18) ⟨22,22,9,5,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell25 EarlyJoinBridgeWholeRows.checked25
private theorem tail5_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (0:Fin 18) ⟨22,22,9,5,2,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell24 EarlyJoinBridgeWholeRows.checked24
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (0:Fin 18) ⟨22,22,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell23 EarlyJoinBridgeWholeRows.checked23
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (0:Fin 18) ⟨22,22,9,6,32769,none⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power18 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (0:Fin 18) ⟨22,22,9,6,8193,some 32768⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power17 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (0:Fin 18) ⟨22,22,9,6,4097,some 8192⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power16 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (0:Fin 18) ⟨22,22,9,6,2049,some 4096⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power15 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1537:Done (0:Fin 18) ⟨22,22,9,6,1537,some 2048⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power14 (by decide) (by decide) (by decide)
private theorem tail6_1537 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 1537:=join (leaf6_1537) (tail6_2049 needed)
private theorem leaf6_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨22,22,9,6,1025,some 1536⟩:=needed ⟨17,by decide⟩
private theorem tail6_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 1025:=join (leaf6_1025 needed) (tail6_1537 needed)
private theorem leaf6_513:Done (0:Fin 18) ⟨22,22,9,6,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell30 EarlyJoinBridgeWholeRows.checked30
private theorem tail6_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 513:=join (leaf6_513) (tail6_1025 needed)
private theorem leaf6_257:Done (0:Fin 18) ⟨22,22,9,6,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell29 EarlyJoinBridgeWholeRows.checked29
private theorem tail6_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 257:=join (leaf6_257) (tail6_513 needed)
private theorem leaf6_1:Done (0:Fin 18) ⟨22,22,9,6,1,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell28 EarlyJoinBridgeWholeRows.checked28
private theorem tail6_1 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 1:=join (leaf6_1) (tail6_257 needed)
private theorem leaf6_0:Done (0:Fin 18) ⟨22,22,9,6,0,some 0⟩:=entire EarlyJoinBridgeWholeRows.cell27 EarlyJoinBridgeWholeRows.checked27
private theorem tail6_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 22 22 9 6 0:=join (leaf6_0) (tail6_1 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (0:Fin 18) 22 22 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinBridgeHighDispatch1Band0
end Z6969Source1079

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band1
section Z6969Source1087
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band1
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_513:Done (0:Fin 18) ⟨23,24,9,1,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell35 EarlyJoinBridgeWholeRows.checked35
private theorem tail1_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 513:=leaf1_513
private theorem leaf1_257:Done (0:Fin 18) ⟨23,24,9,1,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell34 EarlyJoinBridgeWholeRows.checked34
private theorem tail1_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 257:=join (leaf1_257) (tail1_513 needed)
private theorem leaf1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,1,129,some 256⟩:=needed ⟨18,by decide⟩
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨23,24,9,1,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell33 EarlyJoinBridgeWholeRows.checked33
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65:Done (0:Fin 18) ⟨23,24,9,1,65,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell32 EarlyJoinBridgeWholeRows.checked32
private theorem tail1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 65:=join (leaf1_65) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨23,24,9,1,0,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell31 EarlyJoinBridgeWholeRows.checked31
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_1025:Done (0:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell42 EarlyJoinBridgeWholeRows.checked42
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_513:Done (0:Fin 18) ⟨23,24,9,2,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell41 EarlyJoinBridgeWholeRows.checked41
private theorem tail2_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 513:=join (leaf2_513) (tail2_1025 needed)
private theorem leaf2_257:Done (0:Fin 18) ⟨23,24,9,2,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell40 EarlyJoinBridgeWholeRows.checked40
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_513 needed)
private theorem leaf2_129:Done (0:Fin 18) ⟨23,24,9,2,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell39 EarlyJoinBridgeWholeRows.checked39
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_65:Done (0:Fin 18) ⟨23,24,9,2,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell38 EarlyJoinBridgeWholeRows.checked38
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 65:=join (leaf2_65) (tail2_129 needed)
private theorem leaf2_41:Done (0:Fin 18) ⟨23,24,9,2,41,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell37 EarlyJoinBridgeWholeRows.checked37
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 41:=join (leaf2_41) (tail2_65 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,33,some 40⟩:=needed ⟨26,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,29,some 32⟩:=needed ⟨25,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨24,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,21,some 24⟩:=needed ⟨23,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨22,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨21,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨20,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨19,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell36 EarlyJoinBridgeWholeRows.checked36
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (0:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell50 EarlyJoinBridgeWholeRows.checked50
private theorem tail3_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (0:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (0:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power19 (by decide) (by decide) (by decide)
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=needed ⟨37,by decide⟩
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 513:=join (leaf3_513 needed) (tail3_1025 needed)
private theorem leaf3_257:Done (0:Fin 18) ⟨23,24,9,3,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell49 EarlyJoinBridgeWholeRows.checked49
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨23,24,9,3,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell48 EarlyJoinBridgeWholeRows.checked48
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨23,24,9,3,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell47 EarlyJoinBridgeWholeRows.checked47
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_29:Done (0:Fin 18) ⟨23,24,9,3,29,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell46 EarlyJoinBridgeWholeRows.checked46
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 29:=join (leaf3_29) (tail3_49 needed)
private theorem leaf3_25:Done (0:Fin 18) ⟨23,24,9,3,25,some 28⟩:=entire EarlyJoinBridgeWholeRows.cell45 EarlyJoinBridgeWholeRows.checked45
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 25:=join (leaf3_25) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,21,some 24⟩:=needed ⟨36,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,19,some 20⟩:=needed ⟨35,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 19:=join (leaf3_19 needed) (tail3_21 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,18,some 18⟩:=needed ⟨34,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,17,some 17⟩:=needed ⟨33,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,16,some 16⟩:=needed ⟨32,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,15,some 15⟩:=needed ⟨31,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,14,some 14⟩:=needed ⟨30,by decide⟩
private theorem tail3_14 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,13,some 13⟩:=needed ⟨29,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨28,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,3,4,some 8⟩:=needed ⟨27,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨23,24,9,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell44 EarlyJoinBridgeWholeRows.checked44
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨23,24,9,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell43 EarlyJoinBridgeWholeRows.checked43
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_32769:Done (0:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (0:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (0:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (0:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (0:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,4,513,some 1024⟩:=needed ⟨38,by decide⟩
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 513:=join (leaf4_513 needed) (tail4_1025 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨23,24,9,4,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell55 EarlyJoinBridgeWholeRows.checked55
private theorem tail4_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 129:=join (leaf4_129) (tail4_513 needed)
private theorem leaf4_29:Done (0:Fin 18) ⟨23,24,9,4,29,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell54 EarlyJoinBridgeWholeRows.checked54
private theorem tail4_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 29:=join (leaf4_29) (tail4_129 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨23,24,9,4,9,some 28⟩:=entire EarlyJoinBridgeWholeRows.cell53 EarlyJoinBridgeWholeRows.checked53
private theorem tail4_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 9:=join (leaf4_9) (tail4_29 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨23,24,9,4,2,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell52 EarlyJoinBridgeWholeRows.checked52
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell51 EarlyJoinBridgeWholeRows.checked51
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (0:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (0:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (0:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (0:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (0:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=needed ⟨39,by decide⟩
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 513:=join (leaf5_513 needed) (tail5_1025 needed)
private theorem leaf5_97:Done (0:Fin 18) ⟨23,24,9,5,97,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell58 EarlyJoinBridgeWholeRows.checked58
private theorem tail5_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 97:=join (leaf5_97) (tail5_513 needed)
private theorem leaf5_2:Done (0:Fin 18) ⟨23,24,9,5,2,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell57 EarlyJoinBridgeWholeRows.checked57
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_97 needed)
private theorem leaf5_0:Done (0:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell56 EarlyJoinBridgeWholeRows.checked56
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (0:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (0:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (0:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (0:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (0:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨23,24,9,6,513,some 1024⟩:=needed ⟨40,by decide⟩
private theorem tail6_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 513:=join (leaf6_513 needed) (tail6_1025 needed)
private theorem leaf6_129:Done (0:Fin 18) ⟨23,24,9,6,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell61 EarlyJoinBridgeWholeRows.checked61
private theorem tail6_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 129:=join (leaf6_129) (tail6_513 needed)
private theorem leaf6_1:Done (0:Fin 18) ⟨23,24,9,6,1,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell60 EarlyJoinBridgeWholeRows.checked60
private theorem tail6_1 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 1:=join (leaf6_1) (tail6_129 needed)
private theorem leaf6_0:Done (0:Fin 18) ⟨23,24,9,6,0,some 0⟩:=entire EarlyJoinBridgeWholeRows.cell59 EarlyJoinBridgeWholeRows.checked59
private theorem tail6_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_1 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (0:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinBridgeHighDispatch1Band1
end Z6969Source1087

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band2
section Z6969Source1091
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band2
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_257:Done (0:Fin 18) ⟨25,27,9,1,257,none⟩:=entire EarlyJoinBridgeWholeRows.cell64 EarlyJoinBridgeWholeRows.checked64
private theorem tail1_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 257:=leaf1_257
private theorem leaf1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,1,129,some 256⟩:=needed ⟨42,by decide⟩
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨25,27,9,1,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell63 EarlyJoinBridgeWholeRows.checked63
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,1,65,some 96⟩:=needed ⟨41,by decide⟩
private theorem tail1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 65:=join (leaf1_65 needed) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨25,27,9,1,0,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell62 EarlyJoinBridgeWholeRows.checked62
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_513:Done (0:Fin 18) ⟨25,27,9,2,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell71 EarlyJoinBridgeWholeRows.checked71
private theorem tail2_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 513:=leaf2_513
private theorem leaf2_257:Done (0:Fin 18) ⟨25,27,9,2,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell70 EarlyJoinBridgeWholeRows.checked70
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_513 needed)
private theorem leaf2_129:Done (0:Fin 18) ⟨25,27,9,2,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell69 EarlyJoinBridgeWholeRows.checked69
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_65:Done (0:Fin 18) ⟨25,27,9,2,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell68 EarlyJoinBridgeWholeRows.checked68
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_129 needed)
private theorem leaf2_49:Done (0:Fin 18) ⟨25,27,9,2,49,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell67 EarlyJoinBridgeWholeRows.checked67
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 49:=join (leaf2_49) (tail2_65 needed)
private theorem leaf2_41:Done (0:Fin 18) ⟨25,27,9,2,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell66 EarlyJoinBridgeWholeRows.checked66
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 41:=join (leaf2_41) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,33,some 40⟩:=needed ⟨50,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,29,some 32⟩:=needed ⟨49,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨48,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨47,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨46,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨45,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨44,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨43,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell65 EarlyJoinBridgeWholeRows.checked65
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (0:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell79 EarlyJoinBridgeWholeRows.checked79
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (0:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power36 (by decide) (by decide) (by decide)
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (0:Fin 18) ⟨25,27,9,3,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell78 EarlyJoinBridgeWholeRows.checked78
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨25,27,9,3,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell77 EarlyJoinBridgeWholeRows.checked77
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨25,27,9,3,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell76 EarlyJoinBridgeWholeRows.checked76
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_33:Done (0:Fin 18) ⟨25,27,9,3,33,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell75 EarlyJoinBridgeWholeRows.checked75
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 33:=join (leaf3_33) (tail3_49 needed)
private theorem leaf3_29:Done (0:Fin 18) ⟨25,27,9,3,29,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell74 EarlyJoinBridgeWholeRows.checked74
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 29:=join (leaf3_29) (tail3_33 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,25,some 28⟩:=needed ⟨63,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,23,some 24⟩:=needed ⟨62,by decide⟩
private theorem tail3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,21,some 22⟩:=needed ⟨61,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_23 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,20,some 20⟩:=needed ⟨60,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,19,some 19⟩:=needed ⟨59,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨58,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨57,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,16,some 16⟩:=needed ⟨56,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,15,some 15⟩:=needed ⟨55,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,14,some 14⟩:=needed ⟨54,by decide⟩
private theorem tail3_14 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,13,some 13⟩:=needed ⟨53,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨52,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨25,27,9,3,4,some 8⟩:=needed ⟨51,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨25,27,9,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell73 EarlyJoinBridgeWholeRows.checked73
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨25,27,9,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell72 EarlyJoinBridgeWholeRows.checked72
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_2049:Done (0:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinBridgeWholeRows.cell88 EarlyJoinBridgeWholeRows.checked88
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (0:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (0:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power37 (by decide) (by decide) (by decide)
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (0:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell87 EarlyJoinBridgeWholeRows.checked87
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨25,27,9,4,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell86 EarlyJoinBridgeWholeRows.checked86
private theorem tail4_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_49:Done (0:Fin 18) ⟨25,27,9,4,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell85 EarlyJoinBridgeWholeRows.checked85
private theorem tail4_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 49:=join (leaf4_49) (tail4_129 needed)
private theorem leaf4_21:Done (0:Fin 18) ⟨25,27,9,4,21,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell84 EarlyJoinBridgeWholeRows.checked84
private theorem tail4_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 21:=join (leaf4_21) (tail4_49 needed)
private theorem leaf4_13:Done (0:Fin 18) ⟨25,27,9,4,13,some 20⟩:=entire EarlyJoinBridgeWholeRows.cell83 EarlyJoinBridgeWholeRows.checked83
private theorem tail4_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_21 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨25,27,9,4,9,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell82 EarlyJoinBridgeWholeRows.checked82
private theorem tail4_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 9:=join (leaf4_9) (tail4_13 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨25,27,9,4,2,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell81 EarlyJoinBridgeWholeRows.checked81
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell80 EarlyJoinBridgeWholeRows.checked80
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (0:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell93 EarlyJoinBridgeWholeRows.checked93
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (0:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (0:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (0:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power39 (by decide) (by decide) (by decide)
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_257:Done (0:Fin 18) ⟨25,27,9,5,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell92 EarlyJoinBridgeWholeRows.checked92
private theorem tail5_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 257:=join (leaf5_257) (tail5_513 needed)
private theorem leaf5_65:Done (0:Fin 18) ⟨25,27,9,5,65,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell91 EarlyJoinBridgeWholeRows.checked91
private theorem tail5_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 65:=join (leaf5_65) (tail5_257 needed)
private theorem leaf5_2:Done (0:Fin 18) ⟨25,27,9,5,2,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell90 EarlyJoinBridgeWholeRows.checked90
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_65 needed)
private theorem leaf5_0:Done (0:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell89 EarlyJoinBridgeWholeRows.checked89
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (0:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinBridgeHighDispatch1Band2
end Z6969Source1091

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band3
section Z6969Source1093
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band3
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_257:Done (0:Fin 18) ⟨28,32,9,1,257,none⟩:=entire EarlyJoinBridgeWholeRows.cell96 EarlyJoinBridgeWholeRows.checked96
private theorem tail1_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 257:=leaf1_257
private theorem leaf1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,1,129,some 256⟩:=needed ⟨65,by decide⟩
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 129:=join (leaf1_129 needed) (tail1_257 needed)
private theorem leaf1_97:Done (0:Fin 18) ⟨28,32,9,1,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell95 EarlyJoinBridgeWholeRows.checked95
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,1,65,some 96⟩:=needed ⟨64,by decide⟩
private theorem tail1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 65:=join (leaf1_65 needed) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨28,32,9,1,0,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell94 EarlyJoinBridgeWholeRows.checked94
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_257:Done (0:Fin 18) ⟨28,32,9,2,257,none⟩:=entire EarlyJoinBridgeWholeRows.cell100 EarlyJoinBridgeWholeRows.checked100
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 257:=leaf2_257
private theorem leaf2_129:Done (0:Fin 18) ⟨28,32,9,2,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell99 EarlyJoinBridgeWholeRows.checked99
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_97:Done (0:Fin 18) ⟨28,32,9,2,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell98 EarlyJoinBridgeWholeRows.checked98
private theorem tail2_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 97:=join (leaf2_97) (tail2_129 needed)
private theorem leaf2_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,65,some 96⟩:=needed ⟨76,by decide⟩
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 65:=join (leaf2_65 needed) (tail2_97 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,49,some 64⟩:=needed ⟨75,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,41,some 48⟩:=needed ⟨74,by decide⟩
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,33,some 40⟩:=needed ⟨73,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,29,some 32⟩:=needed ⟨72,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,25,some 28⟩:=needed ⟨71,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,21,some 24⟩:=needed ⟨70,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,17,some 20⟩:=needed ⟨69,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,13,some 16⟩:=needed ⟨68,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,9,some 12⟩:=needed ⟨67,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,2,4,some 8⟩:=needed ⟨66,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨28,32,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell97 EarlyJoinBridgeWholeRows.checked97
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_513:Done (0:Fin 18) ⟨28,32,9,3,513,none⟩:=entire EarlyJoinBridgeWholeRows.cell108 EarlyJoinBridgeWholeRows.checked108
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 513:=leaf3_513
private theorem leaf3_257:Done (0:Fin 18) ⟨28,32,9,3,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell107 EarlyJoinBridgeWholeRows.checked107
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (0:Fin 18) ⟨28,32,9,3,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell106 EarlyJoinBridgeWholeRows.checked106
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_65:Done (0:Fin 18) ⟨28,32,9,3,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell105 EarlyJoinBridgeWholeRows.checked105
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 65:=join (leaf3_65) (tail3_129 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨28,32,9,3,49,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell104 EarlyJoinBridgeWholeRows.checked104
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (0:Fin 18) ⟨28,32,9,3,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell103 EarlyJoinBridgeWholeRows.checked103
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,33,some 40⟩:=needed ⟨92,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 33:=join (leaf3_33 needed) (tail3_41 needed)
private theorem leaf3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,29,some 32⟩:=needed ⟨91,by decide⟩
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_27 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,27,some 28⟩:=needed ⟨90,by decide⟩
private theorem tail3_27 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,25,some 26⟩:=needed ⟨89,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,23,some 24⟩:=needed ⟨88,by decide⟩
private theorem tail3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,22,some 22⟩:=needed ⟨87,by decide⟩
private theorem tail3_22 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,21,some 21⟩:=needed ⟨86,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,20,some 20⟩:=needed ⟨85,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,19,some 19⟩:=needed ⟨84,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,18,some 18⟩:=needed ⟨83,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,17,some 17⟩:=needed ⟨82,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,16,some 16⟩:=needed ⟨81,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,15,some 15⟩:=needed ⟨80,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,13,some 14⟩:=needed ⟨79,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,9,some 12⟩:=needed ⟨78,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,3,4,some 8⟩:=needed ⟨77,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨28,32,9,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell102 EarlyJoinBridgeWholeRows.checked102
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨28,32,9,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell101 EarlyJoinBridgeWholeRows.checked101
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_1025:Done (0:Fin 18) ⟨28,32,9,4,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell117 EarlyJoinBridgeWholeRows.checked117
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 1025:=leaf4_1025
private theorem leaf4_513:Done (0:Fin 18) ⟨28,32,9,4,513,some 1024⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power43 (by decide) (by decide) (by decide)
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (0:Fin 18) ⟨28,32,9,4,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell116 EarlyJoinBridgeWholeRows.checked116
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_129:Done (0:Fin 18) ⟨28,32,9,4,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell115 EarlyJoinBridgeWholeRows.checked115
private theorem tail4_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_65:Done (0:Fin 18) ⟨28,32,9,4,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell114 EarlyJoinBridgeWholeRows.checked114
private theorem tail4_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 65:=join (leaf4_65) (tail4_129 needed)
private theorem leaf4_33:Done (0:Fin 18) ⟨28,32,9,4,33,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell113 EarlyJoinBridgeWholeRows.checked113
private theorem tail4_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 33:=join (leaf4_33) (tail4_65 needed)
private theorem leaf4_25:Done (0:Fin 18) ⟨28,32,9,4,25,some 32⟩:=entire EarlyJoinBridgeWholeRows.cell112 EarlyJoinBridgeWholeRows.checked112
private theorem tail4_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 25:=join (leaf4_25) (tail4_33 needed)
private theorem leaf4_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,4,21,some 24⟩:=needed ⟨95,by decide⟩
private theorem tail4_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 21:=join (leaf4_21 needed) (tail4_25 needed)
private theorem leaf4_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,4,17,some 20⟩:=needed ⟨94,by decide⟩
private theorem tail4_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 17:=join (leaf4_17 needed) (tail4_21 needed)
private theorem leaf4_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨28,32,9,4,13,some 16⟩:=needed ⟨93,by decide⟩
private theorem tail4_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 13:=join (leaf4_13 needed) (tail4_17 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨28,32,9,4,9,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell111 EarlyJoinBridgeWholeRows.checked111
private theorem tail4_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 9:=join (leaf4_9) (tail4_13 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨28,32,9,4,2,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell110 EarlyJoinBridgeWholeRows.checked110
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨28,32,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell109 EarlyJoinBridgeWholeRows.checked109
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 28 32 9 4 0:=join (leaf4_0) (tail4_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (0:Fin 18) 28 32 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
end Research6969.EarlyJoinBridgeHighDispatch1Band3
end Z6969Source1093

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band4
section Z6969Source1096
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band4
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_129:Done (0:Fin 18) ⟨33,40,9,1,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell120 EarlyJoinBridgeWholeRows.checked120
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 129:=leaf1_129
private theorem leaf1_97:Done (0:Fin 18) ⟨33,40,9,1,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell119 EarlyJoinBridgeWholeRows.checked119
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,1,65,some 96⟩:=needed ⟨96,by decide⟩
private theorem tail1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 65:=join (leaf1_65 needed) (tail1_97 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨33,40,9,1,0,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell118 EarlyJoinBridgeWholeRows.checked118
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_129:Done (0:Fin 18) ⟨33,40,9,2,129,none⟩:=entire EarlyJoinBridgeWholeRows.cell123 EarlyJoinBridgeWholeRows.checked123
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 129:=leaf2_129
private theorem leaf2_97:Done (0:Fin 18) ⟨33,40,9,2,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell122 EarlyJoinBridgeWholeRows.checked122
private theorem tail2_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 97:=join (leaf2_97) (tail2_129 needed)
private theorem leaf2_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,65,some 96⟩:=needed ⟨107,by decide⟩
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 65:=join (leaf2_65 needed) (tail2_97 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,49,some 64⟩:=needed ⟨106,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 49:=join (leaf2_49 needed) (tail2_65 needed)
private theorem leaf2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,41,some 48⟩:=needed ⟨105,by decide⟩
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,33,some 40⟩:=needed ⟨104,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,29,some 32⟩:=needed ⟨103,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,25,some 28⟩:=needed ⟨102,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,21,some 24⟩:=needed ⟨101,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,17,some 20⟩:=needed ⟨100,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,13,some 16⟩:=needed ⟨99,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,9,some 12⟩:=needed ⟨98,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,2,4,some 8⟩:=needed ⟨97,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨33,40,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell121 EarlyJoinBridgeWholeRows.checked121
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_257:Done (0:Fin 18) ⟨33,40,9,3,257,none⟩:=entire EarlyJoinBridgeWholeRows.cell128 EarlyJoinBridgeWholeRows.checked128
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 257:=leaf3_257
private theorem leaf3_129:Done (0:Fin 18) ⟨33,40,9,3,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell127 EarlyJoinBridgeWholeRows.checked127
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_97:Done (0:Fin 18) ⟨33,40,9,3,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell126 EarlyJoinBridgeWholeRows.checked126
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 97:=join (leaf3_97) (tail3_129 needed)
private theorem leaf3_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,65,some 96⟩:=needed ⟨127,by decide⟩
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 65:=join (leaf3_65 needed) (tail3_97 needed)
private theorem leaf3_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,49,some 64⟩:=needed ⟨126,by decide⟩
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 49:=join (leaf3_49 needed) (tail3_65 needed)
private theorem leaf3_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,41,some 48⟩:=needed ⟨125,by decide⟩
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 41:=join (leaf3_41 needed) (tail3_49 needed)
private theorem leaf3_37 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,37,some 40⟩:=needed ⟨124,by decide⟩
private theorem tail3_37 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 37:=join (leaf3_37 needed) (tail3_41 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,33,some 36⟩:=needed ⟨123,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 33:=join (leaf3_33 needed) (tail3_37 needed)
private theorem leaf3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,29,some 32⟩:=needed ⟨122,by decide⟩
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 29:=join (leaf3_29 needed) (tail3_33 needed)
private theorem leaf3_27 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,27,some 28⟩:=needed ⟨121,by decide⟩
private theorem tail3_27 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,25,some 26⟩:=needed ⟨120,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,23,some 24⟩:=needed ⟨119,by decide⟩
private theorem tail3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,22,some 22⟩:=needed ⟨118,by decide⟩
private theorem tail3_22 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,21,some 21⟩:=needed ⟨117,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,20,some 20⟩:=needed ⟨116,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,19,some 19⟩:=needed ⟨115,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,18,some 18⟩:=needed ⟨114,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,17,some 17⟩:=needed ⟨113,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,16,some 16⟩:=needed ⟨112,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,15,some 15⟩:=needed ⟨111,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,13,some 14⟩:=needed ⟨110,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,9,some 12⟩:=needed ⟨109,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,3,4,some 8⟩:=needed ⟨108,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨33,40,9,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell125 EarlyJoinBridgeWholeRows.checked125
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨33,40,9,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell124 EarlyJoinBridgeWholeRows.checked124
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_257:Done (0:Fin 18) ⟨33,40,9,4,257,none⟩:=entire EarlyJoinBridgeWholeRows.cell136 EarlyJoinBridgeWholeRows.checked136
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 257:=leaf4_257
private theorem leaf4_129:Done (0:Fin 18) ⟨33,40,9,4,129,some 256⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power45 (by decide) (by decide) (by decide)
private theorem tail4_129 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_97:Done (0:Fin 18) ⟨33,40,9,4,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell135 EarlyJoinBridgeWholeRows.checked135
private theorem tail4_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 97:=join (leaf4_97) (tail4_129 needed)
private theorem leaf4_65:Done (0:Fin 18) ⟨33,40,9,4,65,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell134 EarlyJoinBridgeWholeRows.checked134
private theorem tail4_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 65:=join (leaf4_65) (tail4_97 needed)
private theorem leaf4_49:Done (0:Fin 18) ⟨33,40,9,4,49,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell133 EarlyJoinBridgeWholeRows.checked133
private theorem tail4_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 49:=join (leaf4_49) (tail4_65 needed)
private theorem leaf4_41:Done (0:Fin 18) ⟨33,40,9,4,41,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell132 EarlyJoinBridgeWholeRows.checked132
private theorem tail4_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 41:=join (leaf4_41) (tail4_49 needed)
private theorem leaf4_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,33,some 40⟩:=needed ⟨133,by decide⟩
private theorem tail4_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 33:=join (leaf4_33 needed) (tail4_41 needed)
private theorem leaf4_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,29,some 32⟩:=needed ⟨132,by decide⟩
private theorem tail4_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 29:=join (leaf4_29 needed) (tail4_33 needed)
private theorem leaf4_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,25,some 28⟩:=needed ⟨131,by decide⟩
private theorem tail4_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 25:=join (leaf4_25 needed) (tail4_29 needed)
private theorem leaf4_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,21,some 24⟩:=needed ⟨130,by decide⟩
private theorem tail4_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 21:=join (leaf4_21 needed) (tail4_25 needed)
private theorem leaf4_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,17,some 20⟩:=needed ⟨129,by decide⟩
private theorem tail4_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 17:=join (leaf4_17 needed) (tail4_21 needed)
private theorem leaf4_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨33,40,9,4,13,some 16⟩:=needed ⟨128,by decide⟩
private theorem tail4_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 13:=join (leaf4_13 needed) (tail4_17 needed)
private theorem leaf4_9:Done (0:Fin 18) ⟨33,40,9,4,9,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell131 EarlyJoinBridgeWholeRows.checked131
private theorem tail4_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 9:=join (leaf4_9) (tail4_13 needed)
private theorem leaf4_2:Done (0:Fin 18) ⟨33,40,9,4,2,some 8⟩:=entire EarlyJoinBridgeWholeRows.cell130 EarlyJoinBridgeWholeRows.checked130
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 2:=join (leaf4_2) (tail4_9 needed)
private theorem leaf4_0:Done (0:Fin 18) ⟨33,40,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell129 EarlyJoinBridgeWholeRows.checked129
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 33 40 9 4 0:=join (leaf4_0) (tail4_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
    Tail (0:Fin 18) 33 40 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
end Research6969.EarlyJoinBridgeHighDispatch1Band4
end Z6969Source1096

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band5
section Z6969Source1097
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinBridgeHighDispatch1Band5
end Z6969Source1097

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band6
section Z6969Source1098
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_65:Done (0:Fin 18) ⟨50,63,10,1,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell145 EarlyJoinBridgeWholeRows.checked145
private theorem tail1_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 65:=leaf1_65
private theorem leaf1_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,1,49,some 64⟩:=needed ⟨173,by decide⟩
private theorem tail1_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 49:=join (leaf1_49 needed) (tail1_65 needed)
private theorem leaf1_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,1,41,some 48⟩:=needed ⟨172,by decide⟩
private theorem tail1_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 41:=join (leaf1_41 needed) (tail1_49 needed)
private theorem leaf1_0:Done (0:Fin 18) ⟨50,63,10,1,0,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell144 EarlyJoinBridgeWholeRows.checked144
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_41 needed)
private theorem leaf2_65:Done (0:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell147 EarlyJoinBridgeWholeRows.checked147
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨188,by decide⟩
private theorem tail2_61 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨187,by decide⟩
private theorem tail2_59 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨186,by decide⟩
private theorem tail2_58 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨185,by decide⟩
private theorem tail2_57 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_53 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,53,some 56⟩:=needed ⟨184,by decide⟩
private theorem tail2_53 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_57 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,49,some 52⟩:=needed ⟨183,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_53 needed)
private theorem leaf2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨182,by decide⟩
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨181,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨180,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨179,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨178,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨177,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨176,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨175,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨174,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (0:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell146 EarlyJoinBridgeWholeRows.checked146
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (0:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell150 EarlyJoinBridgeWholeRows.checked150
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (0:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (0:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (0:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_39 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,39,some 40⟩:=needed ⟨207,by decide⟩
private theorem tail3_39 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_41 needed)
private theorem leaf3_37 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,37,some 38⟩:=needed ⟨206,by decide⟩
private theorem tail3_37 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_39 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,33,some 36⟩:=needed ⟨205,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_37 needed)
private theorem leaf3_31 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨204,by decide⟩
private theorem tail3_31 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,29,some 30⟩:=needed ⟨203,by decide⟩
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_31 needed)
private theorem leaf3_27 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,27,some 28⟩:=needed ⟨202,by decide⟩
private theorem tail3_27 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,25,some 26⟩:=needed ⟨201,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_27 needed)
private theorem leaf3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,23,some 24⟩:=needed ⟨200,by decide⟩
private theorem tail3_23 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_25 needed)
private theorem leaf3_22 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨199,by decide⟩
private theorem tail3_22 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨198,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨197,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨196,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨195,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨194,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨193,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨192,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,13,some 14⟩:=needed ⟨191,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_15 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨190,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Done (0:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨189,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (0:Fin 18) ⟨50,63,10,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell149 EarlyJoinBridgeWholeRows.checked149
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (0:Fin 18) ⟨50,63,10,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell148 EarlyJoinBridgeWholeRows.checked148
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed1.Required):Tail (0:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (0:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch1Band6
end Z6969Source1098

-- Source: Research6969.EarlyJoinBridgeHighDispatch1Band7
section Z6969Source1099
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch1Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed1.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinBridgeHighDispatch1Band7
end Z6969Source1099

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed1
section Z6969Source1100
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed1
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed1.Required) (s:State (0:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (0:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 0+savedRescueGrade 0) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch1Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch1Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch1Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch1Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch1Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch1Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch1Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch1Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed1
end Z6969Source1100

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed2
section Z6969Source1101
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed2
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,2,29,some 32⟩,⟨23,24,9,3,4,some 8⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 13⟩,⟨23,24,9,3,14,some 14⟩,⟨23,24,9,3,15,some 15⟩,⟨23,24,9,3,16,some 16⟩,⟨23,24,9,3,17,some 20⟩,⟨23,24,9,3,21,some 24⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,2,29,some 32⟩,⟨25,27,9,2,33,some 40⟩,⟨25,27,9,3,4,some 8⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 13⟩,⟨25,27,9,3,14,some 14⟩,⟨25,27,9,3,15,some 15⟩,⟨25,27,9,3,16,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 19⟩,⟨25,27,9,3,20,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨25,27,9,3,25,some 28⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,2,33,some 40⟩,⟨28,32,9,3,4,some 8⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 13⟩,⟨28,32,9,3,14,some 14⟩,⟨28,32,9,3,15,some 15⟩,⟨28,32,9,3,16,some 16⟩,⟨28,32,9,3,17,some 17⟩,⟨28,32,9,3,18,some 18⟩,⟨28,32,9,3,19,some 19⟩,⟨28,32,9,3,20,some 20⟩,⟨28,32,9,3,21,some 21⟩,⟨28,32,9,3,22,some 22⟩,⟨28,32,9,3,23,some 23⟩,⟨28,32,9,3,24,some 24⟩,⟨28,32,9,3,25,some 28⟩,⟨28,32,9,3,29,some 32⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,33,some 40⟩,⟨33,40,9,2,41,some 48⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,2,65,some 96⟩,⟨33,40,9,3,4,some 8⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 13⟩,⟨33,40,9,3,14,some 14⟩,⟨33,40,9,3,15,some 15⟩,⟨33,40,9,3,16,some 16⟩,⟨33,40,9,3,17,some 17⟩,⟨33,40,9,3,18,some 18⟩,⟨33,40,9,3,19,some 19⟩,⟨33,40,9,3,20,some 20⟩,⟨33,40,9,3,21,some 21⟩,⟨33,40,9,3,22,some 22⟩,⟨33,40,9,3,23,some 23⟩,⟨33,40,9,3,24,some 24⟩,⟨33,40,9,3,25,some 25⟩,⟨33,40,9,3,26,some 26⟩,⟨33,40,9,3,27,some 28⟩,⟨33,40,9,3,29,some 30⟩,⟨33,40,9,3,31,some 32⟩,⟨33,40,9,3,33,some 40⟩,⟨33,40,9,3,41,some 48⟩,⟨33,40,9,3,49,some 64⟩,⟨33,40,9,4,17,some 20⟩,⟨33,40,9,4,21,some 24⟩,⟨33,40,9,4,25,some 28⟩,⟨33,40,9,4,29,some 32⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 56⟩,⟨41,49,9,2,57,some 64⟩,⟨41,49,9,2,65,some 96⟩,⟨41,49,9,3,4,some 8⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 13⟩,⟨41,49,9,3,14,some 14⟩,⟨41,49,9,3,15,some 15⟩,⟨41,49,9,3,16,some 16⟩,⟨41,49,9,3,17,some 17⟩,⟨41,49,9,3,18,some 18⟩,⟨41,49,9,3,19,some 19⟩,⟨41,49,9,3,20,some 20⟩,⟨41,49,9,3,21,some 21⟩,⟨41,49,9,3,22,some 22⟩,⟨41,49,9,3,23,some 23⟩,⟨41,49,9,3,24,some 24⟩,⟨41,49,9,3,25,some 25⟩,⟨41,49,9,3,26,some 26⟩,⟨41,49,9,3,27,some 28⟩,⟨41,49,9,3,29,some 30⟩,⟨41,49,9,3,31,some 32⟩,⟨41,49,9,3,33,some 34⟩,⟨41,49,9,3,35,some 36⟩,⟨41,49,9,3,37,some 38⟩,⟨41,49,9,3,39,some 40⟩,⟨41,49,9,3,41,some 44⟩,⟨41,49,9,3,45,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 48⟩,⟨50,63,10,2,49,some 52⟩,⟨50,63,10,2,53,some 54⟩,⟨50,63,10,2,55,some 55⟩,⟨50,63,10,2,56,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 13⟩,⟨50,63,10,3,14,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 23⟩,⟨50,63,10,3,24,some 24⟩,⟨50,63,10,3,25,some 25⟩,⟨50,63,10,3,26,some 26⟩,⟨50,63,10,3,27,some 28⟩,⟨50,63,10,3,29,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 34⟩,⟨50,63,10,3,35,some 36⟩,⟨50,63,10,3,37,some 38⟩,⟨50,63,10,3,39,some 39⟩,⟨64,722,12,1,0,some 0⟩,⟨64,722,12,1,1,some 1⟩,⟨64,722,12,1,2,some 3⟩,⟨64,722,12,1,4,some 8⟩,⟨64,722,12,1,9,some 12⟩,⟨64,722,12,1,13,some 16⟩,⟨64,722,12,1,17,some 20⟩,⟨64,722,12,1,21,some 24⟩,⟨64,722,12,1,25,some 28⟩,⟨64,722,12,1,29,some 32⟩,⟨64,722,12,1,33,some 40⟩,⟨64,722,12,1,41,some 48⟩,⟨64,722,12,1,49,some 64⟩,⟨64,722,12,2,4,some 8⟩,⟨64,722,12,2,9,some 12⟩,⟨64,722,12,2,13,some 16⟩,⟨64,722,12,2,17,some 20⟩,⟨64,722,12,2,21,some 24⟩,⟨64,722,12,2,25,some 28⟩,⟨64,722,12,2,29,some 32⟩,⟨64,722,12,2,33,some 36⟩,⟨64,722,12,2,37,some 40⟩,⟨64,722,12,2,41,some 44⟩,⟨64,722,12,2,45,some 48⟩,⟨64,722,12,2,49,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (1:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed2
end Z6969Source1101

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice2
section Z6969Source1102
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice2
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 22) : Done (1 : Fin 18) r := by
  apply small r 22 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (1 : Fin 18) = 2 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill2
end Research6969.EarlyJoinBridgeSharedGradeInvoice2
end Z6969Source1102

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band0
section Z6969Source1103
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed2.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (1 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice2.counted _ (by decide : 22 ≤ 22)
end Research6969.EarlyJoinBridgeHighDispatch2Band0
end Z6969Source1103

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band1
section Z6969Source1106
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band1
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_1025:Done (1:Fin 18) ⟨23,24,9,1,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell185 EarlyJoinBridgeWholeRows.checked185
private theorem tail1_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 1025:=leaf1_1025
private theorem leaf1_257:Done (1:Fin 18) ⟨23,24,9,1,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell184 EarlyJoinBridgeWholeRows.checked184
private theorem tail1_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 257:=join (leaf1_257) (tail1_1025 needed)
private theorem leaf1_97:Done (1:Fin 18) ⟨23,24,9,1,97,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell183 EarlyJoinBridgeWholeRows.checked183
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 97:=join (leaf1_97) (tail1_257 needed)
private theorem leaf1_0:Done (1:Fin 18) ⟨23,24,9,1,0,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell182 EarlyJoinBridgeWholeRows.checked182
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 1 0:=join (leaf1_0) (tail1_97 needed)
private theorem leaf2_1025:Done (1:Fin 18) ⟨23,24,9,2,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell191 EarlyJoinBridgeWholeRows.checked191
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (1:Fin 18) ⟨23,24,9,2,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell190 EarlyJoinBridgeWholeRows.checked190
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_129:Done (1:Fin 18) ⟨23,24,9,2,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell189 EarlyJoinBridgeWholeRows.checked189
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_49:Done (1:Fin 18) ⟨23,24,9,2,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell188 EarlyJoinBridgeWholeRows.checked188
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 49:=join (leaf2_49) (tail2_129 needed)
private theorem leaf2_33:Done (1:Fin 18) ⟨23,24,9,2,33,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell187 EarlyJoinBridgeWholeRows.checked187
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 33:=join (leaf2_33) (tail2_49 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,29,some 32⟩:=needed ⟨6,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,25,some 28⟩:=needed ⟨5,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,21,some 24⟩:=needed ⟨4,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,17,some 20⟩:=needed ⟨3,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,13,some 16⟩:=needed ⟨2,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,9,some 12⟩:=needed ⟨1,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,2,4,some 8⟩:=needed ⟨0,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (1:Fin 18) ⟨23,24,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell186 EarlyJoinBridgeWholeRows.checked186
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_4097:Done (1:Fin 18) ⟨23,24,9,3,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell198 EarlyJoinBridgeWholeRows.checked198
private theorem tail3_4097 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 4097:=leaf3_4097
private theorem leaf3_2049:Done (1:Fin 18) ⟨23,24,9,3,2049,some 4096⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power20 (by decide) (by decide) (by decide)
private theorem tail3_2049 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 2049:=join (leaf3_2049) (tail3_4097 needed)
private theorem leaf3_1025:Done (1:Fin 18) ⟨23,24,9,3,1025,some 2048⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power19 (by decide) (by decide) (by decide)
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 1025:=join (leaf3_1025) (tail3_2049 needed)
private theorem leaf3_513:Done (1:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell197 EarlyJoinBridgeWholeRows.checked197
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_129:Done (1:Fin 18) ⟨23,24,9,3,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell196 EarlyJoinBridgeWholeRows.checked196
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 129:=join (leaf3_129) (tail3_513 needed)
private theorem leaf3_49:Done (1:Fin 18) ⟨23,24,9,3,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell195 EarlyJoinBridgeWholeRows.checked195
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_25:Done (1:Fin 18) ⟨23,24,9,3,25,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell194 EarlyJoinBridgeWholeRows.checked194
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 25:=join (leaf3_25) (tail3_49 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,21,some 24⟩:=needed ⟨14,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,17,some 20⟩:=needed ⟨13,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 17:=join (leaf3_17 needed) (tail3_21 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,16,some 16⟩:=needed ⟨12,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,15,some 15⟩:=needed ⟨11,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,14,some 14⟩:=needed ⟨10,by decide⟩
private theorem tail3_14 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,13,some 13⟩:=needed ⟨9,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,9,some 12⟩:=needed ⟨8,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨23,24,9,3,4,some 8⟩:=needed ⟨7,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (1:Fin 18) ⟨23,24,9,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell193 EarlyJoinBridgeWholeRows.checked193
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (1:Fin 18) ⟨23,24,9,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell192 EarlyJoinBridgeWholeRows.checked192
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_32769:Done (1:Fin 18) ⟨23,24,9,4,32769,none⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power25 (by decide) (by decide) (by decide)
private theorem tail4_32769 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 32769:=leaf4_32769
private theorem leaf4_8193:Done (1:Fin 18) ⟨23,24,9,4,8193,some 32768⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power24 (by decide) (by decide) (by decide)
private theorem tail4_8193 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 8193:=join (leaf4_8193) (tail4_32769 needed)
private theorem leaf4_4097:Done (1:Fin 18) ⟨23,24,9,4,4097,some 8192⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power23 (by decide) (by decide) (by decide)
private theorem tail4_4097 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 4097:=join (leaf4_4097) (tail4_8193 needed)
private theorem leaf4_2049:Done (1:Fin 18) ⟨23,24,9,4,2049,some 4096⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power22 (by decide) (by decide) (by decide)
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 2049:=join (leaf4_2049) (tail4_4097 needed)
private theorem leaf4_1025:Done (1:Fin 18) ⟨23,24,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power21 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (1:Fin 18) ⟨23,24,9,4,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell203 EarlyJoinBridgeWholeRows.checked203
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_97:Done (1:Fin 18) ⟨23,24,9,4,97,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell202 EarlyJoinBridgeWholeRows.checked202
private theorem tail4_97 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 97:=join (leaf4_97) (tail4_513 needed)
private theorem leaf4_21:Done (1:Fin 18) ⟨23,24,9,4,21,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell201 EarlyJoinBridgeWholeRows.checked201
private theorem tail4_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 21:=join (leaf4_21) (tail4_97 needed)
private theorem leaf4_2:Done (1:Fin 18) ⟨23,24,9,4,2,some 20⟩:=entire EarlyJoinBridgeWholeRows.cell200 EarlyJoinBridgeWholeRows.checked200
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 2:=join (leaf4_2) (tail4_21 needed)
private theorem leaf4_0:Done (1:Fin 18) ⟨23,24,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell199 EarlyJoinBridgeWholeRows.checked199
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_32769:Done (1:Fin 18) ⟨23,24,9,5,32769,none⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power30 (by decide) (by decide) (by decide)
private theorem tail5_32769 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 32769:=leaf5_32769
private theorem leaf5_8193:Done (1:Fin 18) ⟨23,24,9,5,8193,some 32768⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power29 (by decide) (by decide) (by decide)
private theorem tail5_8193 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 8193:=join (leaf5_8193) (tail5_32769 needed)
private theorem leaf5_4097:Done (1:Fin 18) ⟨23,24,9,5,4097,some 8192⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power28 (by decide) (by decide) (by decide)
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 4097:=join (leaf5_4097) (tail5_8193 needed)
private theorem leaf5_2049:Done (1:Fin 18) ⟨23,24,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power27 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (1:Fin 18) ⟨23,24,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power26 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (1:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell207 EarlyJoinBridgeWholeRows.checked207
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_129:Done (1:Fin 18) ⟨23,24,9,5,129,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell206 EarlyJoinBridgeWholeRows.checked206
private theorem tail5_129 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 129:=join (leaf5_129) (tail5_513 needed)
private theorem leaf5_2:Done (1:Fin 18) ⟨23,24,9,5,2,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell205 EarlyJoinBridgeWholeRows.checked205
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 2:=join (leaf5_2) (tail5_129 needed)
private theorem leaf5_0:Done (1:Fin 18) ⟨23,24,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell204 EarlyJoinBridgeWholeRows.checked204
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 5 0:=join (leaf5_0) (tail5_2 needed)
private theorem leaf6_32769:Done (1:Fin 18) ⟨23,24,9,6,32769,none⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power35 (by decide) (by decide) (by decide)
private theorem tail6_32769 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 32769:=leaf6_32769
private theorem leaf6_8193:Done (1:Fin 18) ⟨23,24,9,6,8193,some 32768⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power34 (by decide) (by decide) (by decide)
private theorem tail6_8193 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 8193:=join (leaf6_8193) (tail6_32769 needed)
private theorem leaf6_4097:Done (1:Fin 18) ⟨23,24,9,6,4097,some 8192⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power33 (by decide) (by decide) (by decide)
private theorem tail6_4097 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 4097:=join (leaf6_4097) (tail6_8193 needed)
private theorem leaf6_2049:Done (1:Fin 18) ⟨23,24,9,6,2049,some 4096⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power32 (by decide) (by decide) (by decide)
private theorem tail6_2049 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 2049:=join (leaf6_2049) (tail6_4097 needed)
private theorem leaf6_1025:Done (1:Fin 18) ⟨23,24,9,6,1025,some 2048⟩:=power _ 771833 (by decide) EarlyJoinBridgePowerReceipts.power31 (by decide) (by decide) (by decide)
private theorem tail6_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 1025:=join (leaf6_1025) (tail6_2049 needed)
private theorem leaf6_513:Done (1:Fin 18) ⟨23,24,9,6,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell211 EarlyJoinBridgeWholeRows.checked211
private theorem tail6_513 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 513:=join (leaf6_513) (tail6_1025 needed)
private theorem leaf6_257:Done (1:Fin 18) ⟨23,24,9,6,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell210 EarlyJoinBridgeWholeRows.checked210
private theorem tail6_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 257:=join (leaf6_257) (tail6_513 needed)
private theorem leaf6_2:Done (1:Fin 18) ⟨23,24,9,6,2,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell209 EarlyJoinBridgeWholeRows.checked209
private theorem tail6_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 2:=join (leaf6_2) (tail6_257 needed)
private theorem leaf6_0:Done (1:Fin 18) ⟨23,24,9,6,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell208 EarlyJoinBridgeWholeRows.checked208
private theorem tail6_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 23 24 9 6 0:=join (leaf6_0) (tail6_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤6):
    Tail (1:Fin 18) 23 24 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
  · exact tail6_0 needed
end Research6969.EarlyJoinBridgeHighDispatch2Band1
end Z6969Source1106

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band2
section Z6969Source1108
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band2
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_257:Done (1:Fin 18) ⟨25,27,9,1,257,none⟩:=entire EarlyJoinBridgeWholeRows.cell215 EarlyJoinBridgeWholeRows.checked215
private theorem tail1_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 257:=leaf1_257
private theorem leaf1_129:Done (1:Fin 18) ⟨25,27,9,1,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell214 EarlyJoinBridgeWholeRows.checked214
private theorem tail1_129 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 129:=join (leaf1_129) (tail1_257 needed)
private theorem leaf1_97:Done (1:Fin 18) ⟨25,27,9,1,97,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell213 EarlyJoinBridgeWholeRows.checked213
private theorem tail1_97 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 97:=join (leaf1_97) (tail1_129 needed)
private theorem leaf1_0:Done (1:Fin 18) ⟨25,27,9,1,0,some 96⟩:=entire EarlyJoinBridgeWholeRows.cell212 EarlyJoinBridgeWholeRows.checked212
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 1 0:=join (leaf1_0) (tail1_97 needed)
private theorem leaf2_1025:Done (1:Fin 18) ⟨25,27,9,2,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell221 EarlyJoinBridgeWholeRows.checked221
private theorem tail2_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 1025:=leaf2_1025
private theorem leaf2_257:Done (1:Fin 18) ⟨25,27,9,2,257,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell220 EarlyJoinBridgeWholeRows.checked220
private theorem tail2_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 257:=join (leaf2_257) (tail2_1025 needed)
private theorem leaf2_129:Done (1:Fin 18) ⟨25,27,9,2,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell219 EarlyJoinBridgeWholeRows.checked219
private theorem tail2_129 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 129:=join (leaf2_129) (tail2_257 needed)
private theorem leaf2_65:Done (1:Fin 18) ⟨25,27,9,2,65,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell218 EarlyJoinBridgeWholeRows.checked218
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 65:=join (leaf2_65) (tail2_129 needed)
private theorem leaf2_41:Done (1:Fin 18) ⟨25,27,9,2,41,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell217 EarlyJoinBridgeWholeRows.checked217
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 41:=join (leaf2_41) (tail2_65 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,33,some 40⟩:=needed ⟨22,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,29,some 32⟩:=needed ⟨21,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,25,some 28⟩:=needed ⟨20,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,21,some 24⟩:=needed ⟨19,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,17,some 20⟩:=needed ⟨18,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,13,some 16⟩:=needed ⟨17,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,9,some 12⟩:=needed ⟨16,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,2,4,some 8⟩:=needed ⟨15,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (1:Fin 18) ⟨25,27,9,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell216 EarlyJoinBridgeWholeRows.checked216
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_1025:Done (1:Fin 18) ⟨25,27,9,3,1025,none⟩:=entire EarlyJoinBridgeWholeRows.cell229 EarlyJoinBridgeWholeRows.checked229
private theorem tail3_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 1025:=leaf3_1025
private theorem leaf3_513:Done (1:Fin 18) ⟨25,27,9,3,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell228 EarlyJoinBridgeWholeRows.checked228
private theorem tail3_513 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 513:=join (leaf3_513) (tail3_1025 needed)
private theorem leaf3_257:Done (1:Fin 18) ⟨25,27,9,3,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell227 EarlyJoinBridgeWholeRows.checked227
private theorem tail3_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 257:=join (leaf3_257) (tail3_513 needed)
private theorem leaf3_129:Done (1:Fin 18) ⟨25,27,9,3,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell226 EarlyJoinBridgeWholeRows.checked226
private theorem tail3_129 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 129:=join (leaf3_129) (tail3_257 needed)
private theorem leaf3_49:Done (1:Fin 18) ⟨25,27,9,3,49,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell225 EarlyJoinBridgeWholeRows.checked225
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 49:=join (leaf3_49) (tail3_129 needed)
private theorem leaf3_29:Done (1:Fin 18) ⟨25,27,9,3,29,some 48⟩:=entire EarlyJoinBridgeWholeRows.cell224 EarlyJoinBridgeWholeRows.checked224
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 29:=join (leaf3_29) (tail3_49 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,25,some 28⟩:=needed ⟨34,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 25:=join (leaf3_25 needed) (tail3_29 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,21,some 24⟩:=needed ⟨33,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 21:=join (leaf3_21 needed) (tail3_25 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,20,some 20⟩:=needed ⟨32,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,19,some 19⟩:=needed ⟨31,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,18,some 18⟩:=needed ⟨30,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,17,some 17⟩:=needed ⟨29,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,16,some 16⟩:=needed ⟨28,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,15,some 15⟩:=needed ⟨27,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,14,some 14⟩:=needed ⟨26,by decide⟩
private theorem tail3_14 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,13,some 13⟩:=needed ⟨25,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,9,some 12⟩:=needed ⟨24,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨25,27,9,3,4,some 8⟩:=needed ⟨23,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (1:Fin 18) ⟨25,27,9,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell223 EarlyJoinBridgeWholeRows.checked223
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (1:Fin 18) ⟨25,27,9,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell222 EarlyJoinBridgeWholeRows.checked222
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 3 0:=join (leaf3_0) (tail3_2 needed)
private theorem leaf4_2049:Done (1:Fin 18) ⟨25,27,9,4,2049,none⟩:=entire EarlyJoinBridgeWholeRows.cell237 EarlyJoinBridgeWholeRows.checked237
private theorem tail4_2049 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 2049:=leaf4_2049
private theorem leaf4_1025:Done (1:Fin 18) ⟨25,27,9,4,1025,some 2048⟩:=power _ 514555 (by decide) EarlyJoinBridgePowerReceipts.power38 (by decide) (by decide) (by decide)
private theorem tail4_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 1025:=join (leaf4_1025) (tail4_2049 needed)
private theorem leaf4_513:Done (1:Fin 18) ⟨25,27,9,4,513,some 1024⟩:=entire EarlyJoinBridgeWholeRows.cell236 EarlyJoinBridgeWholeRows.checked236
private theorem tail4_513 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 513:=join (leaf4_513) (tail4_1025 needed)
private theorem leaf4_257:Done (1:Fin 18) ⟨25,27,9,4,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell235 EarlyJoinBridgeWholeRows.checked235
private theorem tail4_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 257:=join (leaf4_257) (tail4_513 needed)
private theorem leaf4_129:Done (1:Fin 18) ⟨25,27,9,4,129,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell234 EarlyJoinBridgeWholeRows.checked234
private theorem tail4_129 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 129:=join (leaf4_129) (tail4_257 needed)
private theorem leaf4_41:Done (1:Fin 18) ⟨25,27,9,4,41,some 128⟩:=entire EarlyJoinBridgeWholeRows.cell233 EarlyJoinBridgeWholeRows.checked233
private theorem tail4_41 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 41:=join (leaf4_41) (tail4_129 needed)
private theorem leaf4_13:Done (1:Fin 18) ⟨25,27,9,4,13,some 40⟩:=entire EarlyJoinBridgeWholeRows.cell232 EarlyJoinBridgeWholeRows.checked232
private theorem tail4_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 13:=join (leaf4_13) (tail4_41 needed)
private theorem leaf4_2:Done (1:Fin 18) ⟨25,27,9,4,2,some 12⟩:=entire EarlyJoinBridgeWholeRows.cell231 EarlyJoinBridgeWholeRows.checked231
private theorem tail4_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 2:=join (leaf4_2) (tail4_13 needed)
private theorem leaf4_0:Done (1:Fin 18) ⟨25,27,9,4,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell230 EarlyJoinBridgeWholeRows.checked230
private theorem tail4_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 4 0:=join (leaf4_0) (tail4_2 needed)
private theorem leaf5_4097:Done (1:Fin 18) ⟨25,27,9,5,4097,none⟩:=entire EarlyJoinBridgeWholeRows.cell242 EarlyJoinBridgeWholeRows.checked242
private theorem tail5_4097 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 4097:=leaf5_4097
private theorem leaf5_2049:Done (1:Fin 18) ⟨25,27,9,5,2049,some 4096⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power41 (by decide) (by decide) (by decide)
private theorem tail5_2049 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 2049:=join (leaf5_2049) (tail5_4097 needed)
private theorem leaf5_1025:Done (1:Fin 18) ⟨25,27,9,5,1025,some 2048⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power40 (by decide) (by decide) (by decide)
private theorem tail5_1025 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 1025:=join (leaf5_1025) (tail5_2049 needed)
private theorem leaf5_513:Done (1:Fin 18) ⟨25,27,9,5,513,some 1024⟩:=power _ 643194 (by decide) EarlyJoinBridgePowerReceipts.power39 (by decide) (by decide) (by decide)
private theorem tail5_513 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 513:=join (leaf5_513) (tail5_1025 needed)
private theorem leaf5_257:Done (1:Fin 18) ⟨25,27,9,5,257,some 512⟩:=entire EarlyJoinBridgeWholeRows.cell241 EarlyJoinBridgeWholeRows.checked241
private theorem tail5_257 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 257:=join (leaf5_257) (tail5_513 needed)
private theorem leaf5_65:Done (1:Fin 18) ⟨25,27,9,5,65,some 256⟩:=entire EarlyJoinBridgeWholeRows.cell240 EarlyJoinBridgeWholeRows.checked240
private theorem tail5_65 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 65:=join (leaf5_65) (tail5_257 needed)
private theorem leaf5_2:Done (1:Fin 18) ⟨25,27,9,5,2,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell239 EarlyJoinBridgeWholeRows.checked239
private theorem tail5_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 2:=join (leaf5_2) (tail5_65 needed)
private theorem leaf5_0:Done (1:Fin 18) ⟨25,27,9,5,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell238 EarlyJoinBridgeWholeRows.checked238
private theorem tail5_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 25 27 9 5 0:=join (leaf5_0) (tail5_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤5):
    Tail (1:Fin 18) 25 27 9 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
  · exact tail4_0 needed
  · exact tail5_0 needed
end Research6969.EarlyJoinBridgeHighDispatch2Band2
end Z6969Source1108

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band3
section Z6969Source1110
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band3
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinBridgeHighDispatch2Band3
end Z6969Source1110

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band4
section Z6969Source1112
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band4
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤4):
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
end Research6969.EarlyJoinBridgeHighDispatch2Band4
end Z6969Source1112

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band5
section Z6969Source1113
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band5
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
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
end Research6969.EarlyJoinBridgeHighDispatch2Band5
end Z6969Source1113

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band6
section Z6969Source1114
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band6
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
private theorem leaf1_65:Done (1:Fin 18) ⟨50,63,10,1,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell301 EarlyJoinBridgeWholeRows.checked301
private theorem tail1_65 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 1 65:=leaf1_65
private theorem leaf1_0:Done (1:Fin 18) ⟨50,63,10,1,0,some 64⟩:=entire EarlyJoinBridgeWholeRows.cell300 EarlyJoinBridgeWholeRows.checked300
private theorem tail1_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 1 0:=join (leaf1_0) (tail1_65 needed)
private theorem leaf2_65:Done (1:Fin 18) ⟨50,63,10,2,65,none⟩:=entire EarlyJoinBridgeWholeRows.cell303 EarlyJoinBridgeWholeRows.checked303
private theorem tail2_65 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 65:=leaf2_65
private theorem leaf2_61 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,61,some 64⟩:=needed ⟨151,by decide⟩
private theorem tail2_61 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 61:=join (leaf2_61 needed) (tail2_65 needed)
private theorem leaf2_59 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,59,some 60⟩:=needed ⟨150,by decide⟩
private theorem tail2_59 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 59:=join (leaf2_59 needed) (tail2_61 needed)
private theorem leaf2_58 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,58,some 58⟩:=needed ⟨149,by decide⟩
private theorem tail2_58 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 58:=join (leaf2_58 needed) (tail2_59 needed)
private theorem leaf2_57 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,57,some 57⟩:=needed ⟨148,by decide⟩
private theorem tail2_57 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 57:=join (leaf2_57 needed) (tail2_58 needed)
private theorem leaf2_56 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,56,some 56⟩:=needed ⟨147,by decide⟩
private theorem tail2_56 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 56:=join (leaf2_56 needed) (tail2_57 needed)
private theorem leaf2_55 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,55,some 55⟩:=needed ⟨146,by decide⟩
private theorem tail2_55 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 55:=join (leaf2_55 needed) (tail2_56 needed)
private theorem leaf2_53 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,53,some 54⟩:=needed ⟨145,by decide⟩
private theorem tail2_53 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 53:=join (leaf2_53 needed) (tail2_55 needed)
private theorem leaf2_49 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,49,some 52⟩:=needed ⟨144,by decide⟩
private theorem tail2_49 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 49:=join (leaf2_49 needed) (tail2_53 needed)
private theorem leaf2_41 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,41,some 48⟩:=needed ⟨143,by decide⟩
private theorem tail2_41 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 41:=join (leaf2_41 needed) (tail2_49 needed)
private theorem leaf2_33 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,33,some 40⟩:=needed ⟨142,by decide⟩
private theorem tail2_33 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 33:=join (leaf2_33 needed) (tail2_41 needed)
private theorem leaf2_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,29,some 32⟩:=needed ⟨141,by decide⟩
private theorem tail2_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 29:=join (leaf2_29 needed) (tail2_33 needed)
private theorem leaf2_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,25,some 28⟩:=needed ⟨140,by decide⟩
private theorem tail2_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 25:=join (leaf2_25 needed) (tail2_29 needed)
private theorem leaf2_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,21,some 24⟩:=needed ⟨139,by decide⟩
private theorem tail2_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 21:=join (leaf2_21 needed) (tail2_25 needed)
private theorem leaf2_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,17,some 20⟩:=needed ⟨138,by decide⟩
private theorem tail2_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 17:=join (leaf2_17 needed) (tail2_21 needed)
private theorem leaf2_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,13,some 16⟩:=needed ⟨137,by decide⟩
private theorem tail2_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 13:=join (leaf2_13 needed) (tail2_17 needed)
private theorem leaf2_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,9,some 12⟩:=needed ⟨136,by decide⟩
private theorem tail2_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 9:=join (leaf2_9 needed) (tail2_13 needed)
private theorem leaf2_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,2,4,some 8⟩:=needed ⟨135,by decide⟩
private theorem tail2_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 4:=join (leaf2_4 needed) (tail2_9 needed)
private theorem leaf2_0:Done (1:Fin 18) ⟨50,63,10,2,0,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell302 EarlyJoinBridgeWholeRows.checked302
private theorem tail2_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 2 0:=join (leaf2_0) (tail2_4 needed)
private theorem leaf3_97:Done (1:Fin 18) ⟨50,63,10,3,97,none⟩:=entire EarlyJoinBridgeWholeRows.cell306 EarlyJoinBridgeWholeRows.checked306
private theorem tail3_97 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 97:=leaf3_97
private theorem leaf3_65:Done (1:Fin 18) ⟨50,63,10,3,65,some 96⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power49 (by decide) (by decide) (by decide)
private theorem tail3_65 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 65:=join (leaf3_65) (tail3_97 needed)
private theorem leaf3_49:Done (1:Fin 18) ⟨50,63,10,3,49,some 64⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power48 (by decide) (by decide) (by decide)
private theorem tail3_49 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 49:=join (leaf3_49) (tail3_65 needed)
private theorem leaf3_41:Done (1:Fin 18) ⟨50,63,10,3,41,some 48⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power47 (by decide) (by decide) (by decide)
private theorem tail3_41 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 41:=join (leaf3_41) (tail3_49 needed)
private theorem leaf3_40:Done (1:Fin 18) ⟨50,63,10,3,40,some 40⟩:=power _ 385916 (by decide) EarlyJoinBridgePowerReceipts.power46 (by decide) (by decide) (by decide)
private theorem tail3_40 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 40:=join (leaf3_40) (tail3_41 needed)
private theorem leaf3_39 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,39,some 39⟩:=needed ⟨174,by decide⟩
private theorem tail3_39 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 39:=join (leaf3_39 needed) (tail3_40 needed)
private theorem leaf3_37 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,37,some 38⟩:=needed ⟨173,by decide⟩
private theorem tail3_37 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 37:=join (leaf3_37 needed) (tail3_39 needed)
private theorem leaf3_35 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,35,some 36⟩:=needed ⟨172,by decide⟩
private theorem tail3_35 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 35:=join (leaf3_35 needed) (tail3_37 needed)
private theorem leaf3_33 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,33,some 34⟩:=needed ⟨171,by decide⟩
private theorem tail3_33 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 33:=join (leaf3_33 needed) (tail3_35 needed)
private theorem leaf3_31 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,31,some 32⟩:=needed ⟨170,by decide⟩
private theorem tail3_31 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 31:=join (leaf3_31 needed) (tail3_33 needed)
private theorem leaf3_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,29,some 30⟩:=needed ⟨169,by decide⟩
private theorem tail3_29 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 29:=join (leaf3_29 needed) (tail3_31 needed)
private theorem leaf3_27 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,27,some 28⟩:=needed ⟨168,by decide⟩
private theorem tail3_27 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 27:=join (leaf3_27 needed) (tail3_29 needed)
private theorem leaf3_26 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,26,some 26⟩:=needed ⟨167,by decide⟩
private theorem tail3_26 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 26:=join (leaf3_26 needed) (tail3_27 needed)
private theorem leaf3_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,25,some 25⟩:=needed ⟨166,by decide⟩
private theorem tail3_25 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 25:=join (leaf3_25 needed) (tail3_26 needed)
private theorem leaf3_24 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,24,some 24⟩:=needed ⟨165,by decide⟩
private theorem tail3_24 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 24:=join (leaf3_24 needed) (tail3_25 needed)
private theorem leaf3_23 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,23,some 23⟩:=needed ⟨164,by decide⟩
private theorem tail3_23 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 23:=join (leaf3_23 needed) (tail3_24 needed)
private theorem leaf3_22 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,22,some 22⟩:=needed ⟨163,by decide⟩
private theorem tail3_22 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 22:=join (leaf3_22 needed) (tail3_23 needed)
private theorem leaf3_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,21,some 21⟩:=needed ⟨162,by decide⟩
private theorem tail3_21 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 21:=join (leaf3_21 needed) (tail3_22 needed)
private theorem leaf3_20 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,20,some 20⟩:=needed ⟨161,by decide⟩
private theorem tail3_20 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 20:=join (leaf3_20 needed) (tail3_21 needed)
private theorem leaf3_19 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,19,some 19⟩:=needed ⟨160,by decide⟩
private theorem tail3_19 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 19:=join (leaf3_19 needed) (tail3_20 needed)
private theorem leaf3_18 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,18,some 18⟩:=needed ⟨159,by decide⟩
private theorem tail3_18 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 18:=join (leaf3_18 needed) (tail3_19 needed)
private theorem leaf3_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,17,some 17⟩:=needed ⟨158,by decide⟩
private theorem tail3_17 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 17:=join (leaf3_17 needed) (tail3_18 needed)
private theorem leaf3_16 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,16,some 16⟩:=needed ⟨157,by decide⟩
private theorem tail3_16 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 16:=join (leaf3_16 needed) (tail3_17 needed)
private theorem leaf3_15 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,15,some 15⟩:=needed ⟨156,by decide⟩
private theorem tail3_15 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 15:=join (leaf3_15 needed) (tail3_16 needed)
private theorem leaf3_14 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,14,some 14⟩:=needed ⟨155,by decide⟩
private theorem tail3_14 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 14:=join (leaf3_14 needed) (tail3_15 needed)
private theorem leaf3_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,13,some 13⟩:=needed ⟨154,by decide⟩
private theorem tail3_13 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 13:=join (leaf3_13 needed) (tail3_14 needed)
private theorem leaf3_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,9,some 12⟩:=needed ⟨153,by decide⟩
private theorem tail3_9 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 9:=join (leaf3_9 needed) (tail3_13 needed)
private theorem leaf3_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Done (1:Fin 18) ⟨50,63,10,3,4,some 8⟩:=needed ⟨152,by decide⟩
private theorem tail3_4 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 4:=join (leaf3_4 needed) (tail3_9 needed)
private theorem leaf3_2:Done (1:Fin 18) ⟨50,63,10,3,2,some 3⟩:=entire EarlyJoinBridgeWholeRows.cell305 EarlyJoinBridgeWholeRows.checked305
private theorem tail3_2 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 2:=join (leaf3_2) (tail3_4 needed)
private theorem leaf3_0:Done (1:Fin 18) ⟨50,63,10,3,0,some 1⟩:=entire EarlyJoinBridgeWholeRows.cell304 EarlyJoinBridgeWholeRows.checked304
private theorem tail3_0 (needed:EarlyJoinBridgeHighPendingSeed2.Required):Tail (1:Fin 18) 50 63 10 3 0:=join (leaf3_0) (tail3_2 needed)
theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤3):
    Tail (1:Fin 18) 50 63 10 a 0:=by
  interval_cases a
  · exact tail1_0 needed
  · exact tail2_0 needed
  · exact tail3_0 needed
end Research6969.EarlyJoinBridgeHighDispatch2Band6
end Z6969Source1114

-- Source: Research6969.EarlyJoinBridgeHighDispatch2Band7
section Z6969Source1115
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch2Band7
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeWholeRows
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

theorem allDegrees (needed:EarlyJoinBridgeHighPendingSeed2.Required) (a:ℕ) (lo:0<a) (hi:a≤2):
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
end Research6969.EarlyJoinBridgeHighDispatch2Band7
end Z6969Source1115

-- Source: Research6969.EarlyJoinBridgeHighDispatchSeed2
section Z6969Source1116
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatchSeed2
open EarlyJoinBridgeNormalRoute EarlyJoinBridgeHighPackets
open EarlyJoinBridgeNormalPacket.NormalCatalogue
theorem count (need:EarlyJoinBridgeHighPendingSeed2.Required) (s:State (1:Fin 18)):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  let b:=Checkpoint.EarlyJoinBridgeSpread.band s.f.natDegree
  have first:=Checkpoint.EarlyJoinBridgeSpread.lower_bound s.high
  have last:=EarlyJoinBridgeOrdinaryComplete.upper_band s.degree_bound
  have all (b:Fin 8) (a:ℕ) (p:0<a) (h:a≤Checkpoint.EarlyJoinBridgeSpread.maxGraph b): Tail (1:Fin 18) (Checkpoint.EarlyJoinBridgeSpread.grade b) (EarlyJoinBridgeOrdinaryComplete.upper (savedMainGrade 1+savedRescueGrade 1) b) (Checkpoint.EarlyJoinBridgeSpread.content b) a 0:=by
    fin_cases b
    · exact EarlyJoinBridgeHighDispatch2Band0.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch2Band1.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch2Band2.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch2Band3.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch2Band4.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch2Band5.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch2Band6.allDegrees need a p h
    · exact EarlyJoinBridgeHighDispatch2Band7.allDegrees need a p h
  have positive:0<s.graph.graphDegree:=by unfold Research6966.Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact all b s.graph.graphDegree positive s.graphBound s ⟨first,last,rfl,rfl,Nat.zero_le _,by simp⟩
end Research6969.EarlyJoinBridgeHighDispatchSeed2
end Z6969Source1116

-- Source: Research6969.EarlyJoinBridgeHighPendingSeed3
section Z6969Source1117
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighPendingSeed3
open EarlyJoinBridgeNormalRoute
def regions:Array Region:=#[⟨23,24,9,2,4,some 8⟩,⟨23,24,9,2,9,some 12⟩,⟨23,24,9,2,13,some 16⟩,⟨23,24,9,2,17,some 20⟩,⟨23,24,9,2,21,some 22⟩,⟨23,24,9,2,23,some 24⟩,⟨23,24,9,2,25,some 28⟩,⟨23,24,9,2,29,some 32⟩,⟨23,24,9,3,4,some 8⟩,⟨23,24,9,3,9,some 12⟩,⟨23,24,9,3,13,some 14⟩,⟨23,24,9,3,15,some 16⟩,⟨23,24,9,3,17,some 20⟩,⟨25,27,9,2,4,some 8⟩,⟨25,27,9,2,9,some 12⟩,⟨25,27,9,2,13,some 16⟩,⟨25,27,9,2,17,some 20⟩,⟨25,27,9,2,21,some 22⟩,⟨25,27,9,2,23,some 24⟩,⟨25,27,9,2,25,some 28⟩,⟨25,27,9,2,29,some 32⟩,⟨25,27,9,3,4,some 8⟩,⟨25,27,9,3,9,some 12⟩,⟨25,27,9,3,13,some 14⟩,⟨25,27,9,3,15,some 15⟩,⟨25,27,9,3,16,some 16⟩,⟨25,27,9,3,17,some 17⟩,⟨25,27,9,3,18,some 18⟩,⟨25,27,9,3,19,some 20⟩,⟨25,27,9,3,21,some 24⟩,⟨28,32,9,2,4,some 8⟩,⟨28,32,9,2,9,some 12⟩,⟨28,32,9,2,13,some 16⟩,⟨28,32,9,2,17,some 20⟩,⟨28,32,9,2,21,some 22⟩,⟨28,32,9,2,23,some 24⟩,⟨28,32,9,2,25,some 28⟩,⟨28,32,9,2,29,some 32⟩,⟨28,32,9,2,33,some 40⟩,⟨28,32,9,3,4,some 8⟩,⟨28,32,9,3,9,some 12⟩,⟨28,32,9,3,13,some 14⟩,⟨28,32,9,3,15,some 15⟩,⟨28,32,9,3,16,some 16⟩,⟨28,32,9,3,17,some 17⟩,⟨28,32,9,3,18,some 18⟩,⟨28,32,9,3,19,some 19⟩,⟨28,32,9,3,20,some 20⟩,⟨28,32,9,3,21,some 21⟩,⟨28,32,9,3,22,some 22⟩,⟨28,32,9,3,23,some 24⟩,⟨28,32,9,3,25,some 28⟩,⟨33,40,9,2,4,some 8⟩,⟨33,40,9,2,9,some 12⟩,⟨33,40,9,2,13,some 16⟩,⟨33,40,9,2,17,some 20⟩,⟨33,40,9,2,21,some 22⟩,⟨33,40,9,2,23,some 24⟩,⟨33,40,9,2,25,some 28⟩,⟨33,40,9,2,29,some 32⟩,⟨33,40,9,2,33,some 40⟩,⟨33,40,9,2,41,some 48⟩,⟨33,40,9,2,49,some 64⟩,⟨33,40,9,2,65,some 96⟩,⟨33,40,9,3,4,some 8⟩,⟨33,40,9,3,9,some 12⟩,⟨33,40,9,3,13,some 14⟩,⟨33,40,9,3,15,some 15⟩,⟨33,40,9,3,16,some 16⟩,⟨33,40,9,3,17,some 17⟩,⟨33,40,9,3,18,some 18⟩,⟨33,40,9,3,19,some 19⟩,⟨33,40,9,3,20,some 20⟩,⟨33,40,9,3,21,some 21⟩,⟨33,40,9,3,22,some 22⟩,⟨33,40,9,3,23,some 24⟩,⟨33,40,9,3,25,some 26⟩,⟨33,40,9,3,27,some 28⟩,⟨33,40,9,3,29,some 32⟩,⟨33,40,9,3,33,some 40⟩,⟨33,40,9,4,25,some 28⟩,⟨41,49,9,2,4,some 8⟩,⟨41,49,9,2,9,some 12⟩,⟨41,49,9,2,13,some 16⟩,⟨41,49,9,2,17,some 20⟩,⟨41,49,9,2,21,some 22⟩,⟨41,49,9,2,23,some 24⟩,⟨41,49,9,2,25,some 28⟩,⟨41,49,9,2,29,some 32⟩,⟨41,49,9,2,33,some 40⟩,⟨41,49,9,2,41,some 48⟩,⟨41,49,9,2,49,some 64⟩,⟨41,49,9,2,65,some 96⟩,⟨41,49,9,3,4,some 8⟩,⟨41,49,9,3,9,some 12⟩,⟨41,49,9,3,13,some 14⟩,⟨41,49,9,3,15,some 15⟩,⟨41,49,9,3,16,some 16⟩,⟨41,49,9,3,17,some 17⟩,⟨41,49,9,3,18,some 18⟩,⟨41,49,9,3,19,some 19⟩,⟨41,49,9,3,20,some 20⟩,⟨41,49,9,3,21,some 21⟩,⟨41,49,9,3,22,some 22⟩,⟨41,49,9,3,23,some 24⟩,⟨41,49,9,3,25,some 26⟩,⟨41,49,9,3,27,some 28⟩,⟨41,49,9,3,29,some 32⟩,⟨41,49,9,3,33,some 36⟩,⟨41,49,9,3,37,some 40⟩,⟨41,49,9,3,41,some 44⟩,⟨41,49,9,3,45,some 48⟩,⟨41,49,9,3,49,some 64⟩,⟨41,49,9,3,65,some 96⟩,⟨50,63,10,2,4,some 8⟩,⟨50,63,10,2,9,some 12⟩,⟨50,63,10,2,13,some 16⟩,⟨50,63,10,2,17,some 20⟩,⟨50,63,10,2,21,some 22⟩,⟨50,63,10,2,23,some 24⟩,⟨50,63,10,2,25,some 28⟩,⟨50,63,10,2,29,some 32⟩,⟨50,63,10,2,33,some 40⟩,⟨50,63,10,2,41,some 44⟩,⟨50,63,10,2,45,some 48⟩,⟨50,63,10,2,49,some 50⟩,⟨50,63,10,2,51,some 51⟩,⟨50,63,10,2,52,some 52⟩,⟨50,63,10,2,53,some 53⟩,⟨50,63,10,2,54,some 54⟩,⟨50,63,10,2,55,some 55⟩,⟨50,63,10,2,56,some 56⟩,⟨50,63,10,2,57,some 57⟩,⟨50,63,10,2,58,some 58⟩,⟨50,63,10,2,59,some 60⟩,⟨50,63,10,2,61,some 64⟩,⟨50,63,10,3,4,some 8⟩,⟨50,63,10,3,9,some 12⟩,⟨50,63,10,3,13,some 13⟩,⟨50,63,10,3,14,some 14⟩,⟨50,63,10,3,15,some 15⟩,⟨50,63,10,3,16,some 16⟩,⟨50,63,10,3,17,some 17⟩,⟨50,63,10,3,18,some 18⟩,⟨50,63,10,3,19,some 19⟩,⟨50,63,10,3,20,some 20⟩,⟨50,63,10,3,21,some 21⟩,⟨50,63,10,3,22,some 22⟩,⟨50,63,10,3,23,some 23⟩,⟨50,63,10,3,24,some 24⟩,⟨50,63,10,3,25,some 25⟩,⟨50,63,10,3,26,some 26⟩,⟨50,63,10,3,27,some 27⟩,⟨50,63,10,3,28,some 28⟩,⟨50,63,10,3,29,some 29⟩,⟨50,63,10,3,30,some 30⟩,⟨50,63,10,3,31,some 32⟩,⟨50,63,10,3,33,some 33⟩,⟨50,63,10,3,34,some 34⟩,⟨50,63,10,3,35,some 35⟩,⟨50,63,10,3,36,some 36⟩,⟨50,63,10,3,37,some 37⟩,⟨50,63,10,3,38,some 38⟩,⟨50,63,10,3,39,some 39⟩,⟨64,722,12,1,0,some 0⟩,⟨64,722,12,1,1,some 1⟩,⟨64,722,12,1,2,some 3⟩,⟨64,722,12,1,4,some 8⟩,⟨64,722,12,1,9,some 12⟩,⟨64,722,12,1,13,some 16⟩,⟨64,722,12,1,17,some 20⟩,⟨64,722,12,1,21,some 24⟩,⟨64,722,12,1,25,some 28⟩,⟨64,722,12,1,29,some 32⟩,⟨64,722,12,1,33,some 40⟩,⟨64,722,12,1,41,some 48⟩,⟨64,722,12,1,49,some 64⟩,⟨64,722,12,2,4,some 8⟩,⟨64,722,12,2,9,some 12⟩,⟨64,722,12,2,13,some 16⟩,⟨64,722,12,2,17,some 20⟩,⟨64,722,12,2,21,some 22⟩,⟨64,722,12,2,23,some 24⟩,⟨64,722,12,2,25,some 28⟩,⟨64,722,12,2,29,some 32⟩,⟨64,722,12,2,33,some 36⟩,⟨64,722,12,2,37,some 40⟩,⟨64,722,12,2,41,some 44⟩,⟨64,722,12,2,45,some 48⟩,⟨64,722,12,2,49,some 50⟩,⟨64,722,12,2,51,some 51⟩,⟨64,722,12,2,52,some 52⟩]
def atIndex (j:Fin regions.size):Region:=regions[j.val]
def Required:Prop:=∀j:Fin regions.size,Done (2:Fin 18) (atIndex j)
end Research6969.EarlyJoinBridgeHighPendingSeed3
end Z6969Source1117

-- Source: Research6969.EarlyJoinBridgeSharedGradeInvoice3
section Z6969Source1118
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSharedGradeInvoice3
open EarlyJoinBridgeNormalRoute
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem counted (r : Region) (grade : r.gradeHi ≤ 23) : Done (2 : Fin 18) r := by
  apply small r 23 grade (by decide) (by decide +kernel) (by decide +kernel)
  rw [show Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue.seed (2 : Fin 18) = 3 from rfl]
  exact EarlyJoinBridgeExtendedBills.bill3
end Research6969.EarlyJoinBridgeSharedGradeInvoice3
end Z6969Source1118

-- Source: Research6969.EarlyJoinBridgeHighDispatch3Band0
section Z6969Source1119
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHighDispatch3Band0
open EarlyJoinBridgeNormalRoute
theorem allDegrees (_ : EarlyJoinBridgeHighPendingSeed3.Required) (a : ℕ) (_ : 0 < a) (_ : a ≤ 6) :
    Tail (2 : Fin 18) 22 22 9 a 0 :=
  EarlyJoinBridgeSharedGradeInvoice3.counted _ (by decide : 22 ≤ 23)
end Research6969.EarlyJoinBridgeHighDispatch3Band0
end Z6969Source1119

end Merged_CP_EarlyJoinBridgeStockRoutes0

-- merge9 module CP_EarlyJoinBridgeWholeSplits
section Merged_CP_EarlyJoinBridgeWholeSplits

set_option Elab.async false

namespace Research6969.EarlyJoinBridgeWholeRows
open EarlyJoinBridgeCertifiedCell EarlyJoinBridgeMeasuredChoices
def cell675bridge : Row := ⟨25,27,9,4,4,some 28,[test1237],.marked⟩
theorem checked675bridge : cell675bridge.check EarlyJoinBridgeBooks.primary5 EarlyJoinBridgeBooks.rescue5 :=
  EarlyJoinBridgeFastCell.checked (by decide +kernel)
def cell984bridge : Row := ⟨25,27,9,3,1025,some 2048,[test1156],.excluded⟩
theorem checked984bridge : cell984bridge.check EarlyJoinBridgeBooks.primary7 EarlyJoinBridgeBooks.rescue7 :=
  EarlyJoinBridgeFastCell.checked (by decide +kernel)
def cell2113bridge : Row := ⟨50,63,10,3,34,some 48,[test1042],.surface⟩
theorem checked2113bridge : cell2113bridge.check EarlyJoinBridgeBooks.primary14 EarlyJoinBridgeBooks.rescue14 :=
  EarlyJoinBridgeFastCell.checked (by decide +kernel)
end Research6969.EarlyJoinBridgeWholeRows
end Merged_CP_EarlyJoinBridgeWholeSplits
