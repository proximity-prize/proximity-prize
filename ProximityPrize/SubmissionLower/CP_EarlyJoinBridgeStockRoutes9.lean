import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes8
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit1At050
section Z6969Source2598
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route140 1)
theorem case50: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route280 9)
theorem case51: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route280 8)
theorem case52: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route280 7)
theorem case53: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,13,some 13⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route280 6)
theorem case54: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,14,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private theorem allAxes36:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route260 10),
    (EarlyJoinBridgePairReceipts.route260 11),
    (EarlyJoinBridgePairReceipts.route260 12),
    (EarlyJoinBridgePairReceipts.route260 13),
    (EarlyJoinBridgePairReceipts.route260 14),
    (EarlyJoinBridgePairReceipts.route260 15),
    (EarlyJoinBridgePairReceipts.route260 16),
    (EarlyJoinBridgePairReceipts.route260 17),
    (EarlyJoinBridgePairReceipts.route260 18),
    (EarlyJoinBridgePairReceipts.route260 19),
    (EarlyJoinBridgePairReceipts.route280 0),
    (EarlyJoinBridgePairReceipts.route280 1),
    (EarlyJoinBridgePairReceipts.route280 2),
    (EarlyJoinBridgePairReceipts.route280 3),
    (EarlyJoinBridgePairReceipts.route280 4),
    (EarlyJoinBridgePairReceipts.route280 5),
    trivial⟩)
theorem case55: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes36
private theorem allAxes70:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route240 13),
    (EarlyJoinBridgePairReceipts.route240 14),
    (EarlyJoinBridgePairReceipts.route240 15),
    (EarlyJoinBridgePairReceipts.route240 16),
    (EarlyJoinBridgePairReceipts.route240 17),
    (EarlyJoinBridgePairReceipts.route240 18),
    (EarlyJoinBridgePairReceipts.route240 19),
    (EarlyJoinBridgePairReceipts.route260 0),
    (EarlyJoinBridgePairReceipts.route260 1),
    (EarlyJoinBridgePairReceipts.route260 2),
    (EarlyJoinBridgePairReceipts.route260 3),
    (EarlyJoinBridgePairReceipts.route260 4),
    (EarlyJoinBridgePairReceipts.route260 5),
    (EarlyJoinBridgePairReceipts.route260 6),
    (EarlyJoinBridgePairReceipts.route260 7),
    (EarlyJoinBridgePairReceipts.route260 8),
    (EarlyJoinBridgePairReceipts.route260 9),
    trivial⟩)
theorem case56: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes70
private theorem allAxes106:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route220 15),
    (EarlyJoinBridgePairReceipts.route220 16),
    (EarlyJoinBridgePairReceipts.route220 17),
    (EarlyJoinBridgePairReceipts.route220 18),
    (EarlyJoinBridgePairReceipts.route220 19),
    (EarlyJoinBridgePairReceipts.route240 0),
    (EarlyJoinBridgePairReceipts.route240 1),
    (EarlyJoinBridgePairReceipts.route240 2),
    (EarlyJoinBridgePairReceipts.route240 3),
    (EarlyJoinBridgePairReceipts.route240 4),
    (EarlyJoinBridgePairReceipts.route240 5),
    (EarlyJoinBridgePairReceipts.route240 6),
    (EarlyJoinBridgePairReceipts.route240 7),
    (EarlyJoinBridgePairReceipts.route240 8),
    (EarlyJoinBridgePairReceipts.route240 9),
    (EarlyJoinBridgePairReceipts.route240 10),
    (EarlyJoinBridgePairReceipts.route240 11),
    (EarlyJoinBridgePairReceipts.route240 12),
    trivial⟩)
theorem case57: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes106
private theorem allAxes144:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,18,some 18⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinBridgePairReceipts.route200 16),
    (EarlyJoinBridgePairReceipts.route200 17),
    (EarlyJoinBridgePairReceipts.route200 18),
    (EarlyJoinBridgePairReceipts.route200 19),
    (EarlyJoinBridgePairReceipts.route220 0),
    (EarlyJoinBridgePairReceipts.route220 1),
    (EarlyJoinBridgePairReceipts.route220 2),
    (EarlyJoinBridgePairReceipts.route220 3),
    (EarlyJoinBridgePairReceipts.route220 4),
    (EarlyJoinBridgePairReceipts.route220 5),
    (EarlyJoinBridgePairReceipts.route220 6),
    (EarlyJoinBridgePairReceipts.route220 7),
    (EarlyJoinBridgePairReceipts.route220 8),
    (EarlyJoinBridgePairReceipts.route220 9),
    (EarlyJoinBridgePairReceipts.route220 10),
    (EarlyJoinBridgePairReceipts.route220 11),
    (EarlyJoinBridgePairReceipts.route220 12),
    (EarlyJoinBridgePairReceipts.route220 13),
    (EarlyJoinBridgePairReceipts.route220 14),
    trivial⟩)
theorem case58: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ allAxes144
private theorem allAxes184:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route180 16),
    (EarlyJoinBridgePairReceipts.route180 17),
    (EarlyJoinBridgePairReceipts.route180 18),
    (EarlyJoinBridgePairReceipts.route180 19),
    (EarlyJoinBridgePairReceipts.route200 0),
    (EarlyJoinBridgePairReceipts.route200 1),
    (EarlyJoinBridgePairReceipts.route200 2),
    (EarlyJoinBridgePairReceipts.route200 3),
    (EarlyJoinBridgePairReceipts.route200 4),
    (EarlyJoinBridgePairReceipts.route200 5),
    (EarlyJoinBridgePairReceipts.route200 6),
    (EarlyJoinBridgePairReceipts.route200 7),
    (EarlyJoinBridgePairReceipts.route200 8),
    (EarlyJoinBridgePairReceipts.route200 9),
    (EarlyJoinBridgePairReceipts.route200 10),
    (EarlyJoinBridgePairReceipts.route200 11),
    (EarlyJoinBridgePairReceipts.route200 12),
    (EarlyJoinBridgePairReceipts.route200 13),
    (EarlyJoinBridgePairReceipts.route200 14),
    (EarlyJoinBridgePairReceipts.route200 15),
    trivial⟩)
theorem case59: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes184
end Research6969.EarlyJoinBridgeHardFit1At050
end Z6969Source2598

-- Source: Research6969.PairReceipts008
section Z6969Source2599
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows160 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,21,some 22,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,markedAxisWhole⟩]
private theorem paid160 : EarlyJoinBridgeStockPairs.checked rows160 = true := by decide +kernel
theorem route160 (i : Fin 20) : (rows160.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid160 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2599

-- Source: Research6969.PairReceipts015
section Z6969Source2600
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows300 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,25,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,23,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩]
private theorem paid300 : EarlyJoinBridgeStockPairs.checked rows300 = true := by decide +kernel
theorem route300 (i : Fin 20) : (rows300.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid300 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2600

-- Source: Research6969.EarlyJoinBridgeHardFit1At060
section Z6969Source2601
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes41:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route160 15),
    (EarlyJoinBridgePairReceipts.route160 16),
    (EarlyJoinBridgePairReceipts.route160 17),
    (EarlyJoinBridgePairReceipts.route160 18),
    (EarlyJoinBridgePairReceipts.route160 19),
    (EarlyJoinBridgePairReceipts.route180 0),
    (EarlyJoinBridgePairReceipts.route180 1),
    (EarlyJoinBridgePairReceipts.route180 2),
    (EarlyJoinBridgePairReceipts.route180 3),
    (EarlyJoinBridgePairReceipts.route180 4),
    (EarlyJoinBridgePairReceipts.route180 5),
    (EarlyJoinBridgePairReceipts.route180 6),
    (EarlyJoinBridgePairReceipts.route180 7),
    (EarlyJoinBridgePairReceipts.route180 8),
    (EarlyJoinBridgePairReceipts.route180 9),
    (EarlyJoinBridgePairReceipts.route180 10),
    (EarlyJoinBridgePairReceipts.route180 11),
    (EarlyJoinBridgePairReceipts.route180 12),
    (EarlyJoinBridgePairReceipts.route180 13),
    (EarlyJoinBridgePairReceipts.route180 14),
    (EarlyJoinBridgePairReceipts.route180 15),
    trivial⟩)
theorem case60: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes41
private theorem allAxes87:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,21,some 22⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinBridgePairReceipts.route140 12),
    (EarlyJoinBridgePairReceipts.route140 13),
    (EarlyJoinBridgePairReceipts.route140 14),
    (EarlyJoinBridgePairReceipts.route140 15),
    (EarlyJoinBridgePairReceipts.route140 16),
    (EarlyJoinBridgePairReceipts.route140 17),
    (EarlyJoinBridgePairReceipts.route140 18),
    (EarlyJoinBridgePairReceipts.route140 19),
    (EarlyJoinBridgePairReceipts.route160 0),
    (EarlyJoinBridgePairReceipts.route160 1),
    (EarlyJoinBridgePairReceipts.route160 2),
    (EarlyJoinBridgePairReceipts.route160 3),
    (EarlyJoinBridgePairReceipts.route160 4),
    (EarlyJoinBridgePairReceipts.route160 5),
    (EarlyJoinBridgePairReceipts.route160 6),
    (EarlyJoinBridgePairReceipts.route160 7),
    (EarlyJoinBridgePairReceipts.route160 8),
    (EarlyJoinBridgePairReceipts.route160 9),
    (EarlyJoinBridgePairReceipts.route160 10),
    (EarlyJoinBridgePairReceipts.route160 11),
    (EarlyJoinBridgePairReceipts.route160 12),
    (EarlyJoinBridgePairReceipts.route160 13),
    (EarlyJoinBridgePairReceipts.route160 14),
    trivial⟩)
theorem case61: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ allAxes87
private def leaf88 := (EarlyJoinBridgePairReceipts.route140 11)
theorem case62: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf88
private def leaf89 := (EarlyJoinBridgePairReceipts.route140 10)
theorem case63: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf89
private def leaf90 := (EarlyJoinBridgePairReceipts.route280 11)
theorem case64: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,1,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf90
private def leaf91 := (EarlyJoinBridgePairReceipts.route280 10)
theorem case65: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,1,129,some 256⟩:=EarlyJoinBridgePairRoute.start _ leaf91
private def leaf92 := (EarlyJoinBridgePairReceipts.route300 3)
theorem case66: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf92
private def leaf93 := (EarlyJoinBridgePairReceipts.route300 2)
theorem case67: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf93
private def leaf94 := (EarlyJoinBridgePairReceipts.route300 1)
theorem case68: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf94
private def leaf95 := (EarlyJoinBridgePairReceipts.route300 0)
theorem case69: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf95
end Research6969.EarlyJoinBridgeHardFit1At060
end Z6969Source2601

-- Source: Research6969.PairReceipts023
section Z6969Source2602
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows460 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,4,21,some 24,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1270],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,4,17,some 20,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1268],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,4,13,some 16,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1256],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,1,65,some 96,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test7],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨33,40,9,2,65,some 96,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test87],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,0,⟨(.node 8059959167344767),.whole,.impossible,302577⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,0,surfaceWhole⟩]
private theorem paid460 : EarlyJoinBridgeStockPairs.checked rows460 = true := by decide +kernel
theorem route460 (i : Fin 20) : (rows460.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid460 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2602

-- Source: Research6969.EarlyJoinBridgeHardFit1At070
section Z6969Source2603
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route280 19)
theorem case70: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route280 17)
private def leaf2 := (EarlyJoinBridgePairReceipts.route280 18)
private def weight3 := EarlyJoinBridgePairRoute.weight 302577 leaf1 leaf2
theorem case71: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight3
private def leaf4 := (EarlyJoinBridgePairReceipts.route280 16)
theorem case72: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route280 15)
theorem case73: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route280 14)
theorem case74: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route280 13)
theorem case75: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route280 12)
theorem case76: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route460 7)
theorem case77: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route460 6)
theorem case78: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route460 5)
theorem case79: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf11
end Research6969.EarlyJoinBridgeHardFit1At070
end Z6969Source2603

-- Source: Research6969.PairReceipts016
section Z6969Source2604
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows320 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,22,some 22,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,markedAxisWhole⟩]
private theorem paid320 : EarlyJoinBridgeStockPairs.checked rows320 = true := by decide +kernel
theorem route320 (i : Fin 20) : (rows320.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid320 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2604

-- Source: Research6969.PairReceipts017
section Z6969Source2605
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows340 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,21,some 21,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid340 : EarlyJoinBridgeStockPairs.checked rows340 = true := by decide +kernel
theorem route340 (i : Fin 20) : (rows340.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid340 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2605

-- Source: Research6969.PairReceipts018
section Z6969Source2606
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows360 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩]
private theorem paid360 : EarlyJoinBridgeStockPairs.checked rows360 = true := by decide +kernel
theorem route360 (i : Fin 20) : (rows360.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid360 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2606

-- Source: Research6969.PairReceipts019
section Z6969Source2607
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows380 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩]
private theorem paid380 : EarlyJoinBridgeStockPairs.checked rows380 = true := by decide +kernel
theorem route380 (i : Fin 20) : (rows380.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid380 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2607

-- Source: Research6969.PairReceipts020
section Z6969Source2608
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows400 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid400 : EarlyJoinBridgeStockPairs.checked rows400 = true := by decide +kernel
theorem route400 (i : Fin 20) : (rows400.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid400 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2608

-- Source: Research6969.PairReceipts021
section Z6969Source2609
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows420 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩]
private theorem paid420 : EarlyJoinBridgeStockPairs.checked rows420 = true := by decide +kernel
theorem route420 (i : Fin 20) : (rows420.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid420 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2609

-- Source: Research6969.PairReceipts022
section Z6969Source2610
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows440 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩]
private theorem paid440 : EarlyJoinBridgeStockPairs.checked rows440 = true := by decide +kernel
theorem route440 (i : Fin 20) : (rows440.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid440 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2610

-- Source: Research6969.EarlyJoinBridgeHardFit1At080
section Z6969Source2611
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At080
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes31:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route440 9),
    (EarlyJoinBridgePairReceipts.route440 10),
    (EarlyJoinBridgePairReceipts.route440 11),
    (EarlyJoinBridgePairReceipts.route440 12),
    (EarlyJoinBridgePairReceipts.route440 13),
    (EarlyJoinBridgePairReceipts.route440 14),
    (EarlyJoinBridgePairReceipts.route440 15),
    (EarlyJoinBridgePairReceipts.route440 16),
    (EarlyJoinBridgePairReceipts.route440 17),
    (EarlyJoinBridgePairReceipts.route440 18),
    (EarlyJoinBridgePairReceipts.route440 19),
    (EarlyJoinBridgePairReceipts.route460 0),
    (EarlyJoinBridgePairReceipts.route460 1),
    (EarlyJoinBridgePairReceipts.route460 2),
    (EarlyJoinBridgePairReceipts.route460 3),
    (EarlyJoinBridgePairReceipts.route460 4),
    trivial⟩)
theorem case80: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes31
private theorem allAxes65:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route420 12),
    (EarlyJoinBridgePairReceipts.route420 13),
    (EarlyJoinBridgePairReceipts.route420 14),
    (EarlyJoinBridgePairReceipts.route420 15),
    (EarlyJoinBridgePairReceipts.route420 16),
    (EarlyJoinBridgePairReceipts.route420 17),
    (EarlyJoinBridgePairReceipts.route420 18),
    (EarlyJoinBridgePairReceipts.route420 19),
    (EarlyJoinBridgePairReceipts.route440 0),
    (EarlyJoinBridgePairReceipts.route440 1),
    (EarlyJoinBridgePairReceipts.route440 2),
    (EarlyJoinBridgePairReceipts.route440 3),
    (EarlyJoinBridgePairReceipts.route440 4),
    (EarlyJoinBridgePairReceipts.route440 5),
    (EarlyJoinBridgePairReceipts.route440 6),
    (EarlyJoinBridgePairReceipts.route440 7),
    (EarlyJoinBridgePairReceipts.route440 8),
    trivial⟩)
theorem case81: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes65
private theorem allAxes101:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route400 14),
    (EarlyJoinBridgePairReceipts.route400 15),
    (EarlyJoinBridgePairReceipts.route400 16),
    (EarlyJoinBridgePairReceipts.route400 17),
    (EarlyJoinBridgePairReceipts.route400 18),
    (EarlyJoinBridgePairReceipts.route400 19),
    (EarlyJoinBridgePairReceipts.route420 0),
    (EarlyJoinBridgePairReceipts.route420 1),
    (EarlyJoinBridgePairReceipts.route420 2),
    (EarlyJoinBridgePairReceipts.route420 3),
    (EarlyJoinBridgePairReceipts.route420 4),
    (EarlyJoinBridgePairReceipts.route420 5),
    (EarlyJoinBridgePairReceipts.route420 6),
    (EarlyJoinBridgePairReceipts.route420 7),
    (EarlyJoinBridgePairReceipts.route420 8),
    (EarlyJoinBridgePairReceipts.route420 9),
    (EarlyJoinBridgePairReceipts.route420 10),
    (EarlyJoinBridgePairReceipts.route420 11),
    trivial⟩)
theorem case82: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes101
private theorem allAxes139:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,18,some 18⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinBridgePairReceipts.route380 15),
    (EarlyJoinBridgePairReceipts.route380 16),
    (EarlyJoinBridgePairReceipts.route380 17),
    (EarlyJoinBridgePairReceipts.route380 18),
    (EarlyJoinBridgePairReceipts.route380 19),
    (EarlyJoinBridgePairReceipts.route400 0),
    (EarlyJoinBridgePairReceipts.route400 1),
    (EarlyJoinBridgePairReceipts.route400 2),
    (EarlyJoinBridgePairReceipts.route400 3),
    (EarlyJoinBridgePairReceipts.route400 4),
    (EarlyJoinBridgePairReceipts.route400 5),
    (EarlyJoinBridgePairReceipts.route400 6),
    (EarlyJoinBridgePairReceipts.route400 7),
    (EarlyJoinBridgePairReceipts.route400 8),
    (EarlyJoinBridgePairReceipts.route400 9),
    (EarlyJoinBridgePairReceipts.route400 10),
    (EarlyJoinBridgePairReceipts.route400 11),
    (EarlyJoinBridgePairReceipts.route400 12),
    (EarlyJoinBridgePairReceipts.route400 13),
    trivial⟩)
theorem case83: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ allAxes139
private theorem allAxes179:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route360 15),
    (EarlyJoinBridgePairReceipts.route360 16),
    (EarlyJoinBridgePairReceipts.route360 17),
    (EarlyJoinBridgePairReceipts.route360 18),
    (EarlyJoinBridgePairReceipts.route360 19),
    (EarlyJoinBridgePairReceipts.route380 0),
    (EarlyJoinBridgePairReceipts.route380 1),
    (EarlyJoinBridgePairReceipts.route380 2),
    (EarlyJoinBridgePairReceipts.route380 3),
    (EarlyJoinBridgePairReceipts.route380 4),
    (EarlyJoinBridgePairReceipts.route380 5),
    (EarlyJoinBridgePairReceipts.route380 6),
    (EarlyJoinBridgePairReceipts.route380 7),
    (EarlyJoinBridgePairReceipts.route380 8),
    (EarlyJoinBridgePairReceipts.route380 9),
    (EarlyJoinBridgePairReceipts.route380 10),
    (EarlyJoinBridgePairReceipts.route380 11),
    (EarlyJoinBridgePairReceipts.route380 12),
    (EarlyJoinBridgePairReceipts.route380 13),
    (EarlyJoinBridgePairReceipts.route380 14),
    trivial⟩)
theorem case84: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes179
private theorem allAxes221:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route340 14),
    (EarlyJoinBridgePairReceipts.route340 15),
    (EarlyJoinBridgePairReceipts.route340 16),
    (EarlyJoinBridgePairReceipts.route340 17),
    (EarlyJoinBridgePairReceipts.route340 18),
    (EarlyJoinBridgePairReceipts.route340 19),
    (EarlyJoinBridgePairReceipts.route360 0),
    (EarlyJoinBridgePairReceipts.route360 1),
    (EarlyJoinBridgePairReceipts.route360 2),
    (EarlyJoinBridgePairReceipts.route360 3),
    (EarlyJoinBridgePairReceipts.route360 4),
    (EarlyJoinBridgePairReceipts.route360 5),
    (EarlyJoinBridgePairReceipts.route360 6),
    (EarlyJoinBridgePairReceipts.route360 7),
    (EarlyJoinBridgePairReceipts.route360 8),
    (EarlyJoinBridgePairReceipts.route360 9),
    (EarlyJoinBridgePairReceipts.route360 10),
    (EarlyJoinBridgePairReceipts.route360 11),
    (EarlyJoinBridgePairReceipts.route360 12),
    (EarlyJoinBridgePairReceipts.route360 13),
    (EarlyJoinBridgePairReceipts.route360 14),
    trivial⟩)
theorem case85: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes221
private theorem allAxes265:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,21,some 21⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinBridgePairReceipts.route320 12),
    (EarlyJoinBridgePairReceipts.route320 13),
    (EarlyJoinBridgePairReceipts.route320 14),
    (EarlyJoinBridgePairReceipts.route320 15),
    (EarlyJoinBridgePairReceipts.route320 16),
    (EarlyJoinBridgePairReceipts.route320 17),
    (EarlyJoinBridgePairReceipts.route320 18),
    (EarlyJoinBridgePairReceipts.route320 19),
    (EarlyJoinBridgePairReceipts.route340 0),
    (EarlyJoinBridgePairReceipts.route340 1),
    (EarlyJoinBridgePairReceipts.route340 2),
    (EarlyJoinBridgePairReceipts.route340 3),
    (EarlyJoinBridgePairReceipts.route340 4),
    (EarlyJoinBridgePairReceipts.route340 5),
    (EarlyJoinBridgePairReceipts.route340 6),
    (EarlyJoinBridgePairReceipts.route340 7),
    (EarlyJoinBridgePairReceipts.route340 8),
    (EarlyJoinBridgePairReceipts.route340 9),
    (EarlyJoinBridgePairReceipts.route340 10),
    (EarlyJoinBridgePairReceipts.route340 11),
    (EarlyJoinBridgePairReceipts.route340 12),
    (EarlyJoinBridgePairReceipts.route340 13),
    trivial⟩)
theorem case86: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ allAxes265
private theorem allAxes311:EarlyJoinBridgePairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,22,some 22⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinBridgePairReceipts.route300 9),
    (EarlyJoinBridgePairReceipts.route300 10),
    (EarlyJoinBridgePairReceipts.route300 11),
    (EarlyJoinBridgePairReceipts.route300 12),
    (EarlyJoinBridgePairReceipts.route300 13),
    (EarlyJoinBridgePairReceipts.route300 14),
    (EarlyJoinBridgePairReceipts.route300 15),
    (EarlyJoinBridgePairReceipts.route300 16),
    (EarlyJoinBridgePairReceipts.route300 17),
    (EarlyJoinBridgePairReceipts.route300 18),
    (EarlyJoinBridgePairReceipts.route300 19),
    (EarlyJoinBridgePairReceipts.route320 0),
    (EarlyJoinBridgePairReceipts.route320 1),
    (EarlyJoinBridgePairReceipts.route320 2),
    (EarlyJoinBridgePairReceipts.route320 3),
    (EarlyJoinBridgePairReceipts.route320 4),
    (EarlyJoinBridgePairReceipts.route320 5),
    (EarlyJoinBridgePairReceipts.route320 6),
    (EarlyJoinBridgePairReceipts.route320 7),
    (EarlyJoinBridgePairReceipts.route320 8),
    (EarlyJoinBridgePairReceipts.route320 9),
    (EarlyJoinBridgePairReceipts.route320 10),
    (EarlyJoinBridgePairReceipts.route320 11),
    trivial⟩)
theorem case87: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ allAxes311
private def leaf312 := (EarlyJoinBridgePairReceipts.route300 8)
theorem case88: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf312
private def leaf313 := (EarlyJoinBridgePairReceipts.route300 7)
theorem case89: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf313
end Research6969.EarlyJoinBridgeHardFit1At080
end Z6969Source2611

-- Source: Research6969.PairReceipts024
section Z6969Source2612
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows480 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257277,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,65,some 96,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1147],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,49,some 64,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1143],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,41,some 48,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,37,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,33,some 36,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,25,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,23,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test882],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid480 : EarlyJoinBridgeStockPairs.checked rows480 = true := by decide +kernel
theorem route480 (i : Fin 20) : (rows480.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid480 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2612

-- Source: Research6969.EarlyJoinBridgeHardFit1At090
section Z6969Source2613
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route300 6)
theorem case90: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route300 5)
theorem case91: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route300 4)
theorem case92: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route460 10)
theorem case93: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,4,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route460 9)
theorem case94: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,4,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route460 8)
theorem case95: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨28,32,9,4,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route460 11)
theorem case96: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,1,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route480 3)
theorem case97: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route480 2)
theorem case98: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route480 1)
theorem case99: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit1At090
end Z6969Source2613

-- Source: Research6969.PairReceipts031
section Z6969Source2614
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows620 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,4,33,some 40,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1298],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,4,29,some 32,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1285],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,4,21,some 24,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1270],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,4,17,some 20,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1268],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,4,13,some 16,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1256],[]⟩,0,surfaceWhole⟩,
  ⟨⟨41,49,9,1,65,some 96,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test7],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨41,49,9,2,65,some 96,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test86,EarlyJoinBridgeMeasuredChoices.test87],[]⟩,0,markedWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,0,separateWhole⟩]
private theorem paid620 : EarlyJoinBridgeStockPairs.checked rows620 = true := by decide +kernel
theorem route620 (i : Fin 20) : (rows620.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid620 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2614

-- Source: Research6969.EarlyJoinBridgeHardFit1At100
section Z6969Source2615
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit1At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route480 0)
theorem case100: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route460 19)
theorem case101: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route460 17)
private def leaf3 := (EarlyJoinBridgePairReceipts.route460 18)
private def weight4 := EarlyJoinBridgePairRoute.weight 302577 leaf2 leaf3
theorem case102: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight4
private def leaf5 := (EarlyJoinBridgePairReceipts.route460 16)
theorem case103: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route460 15)
theorem case104: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route460 14)
theorem case105: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route460 13)
theorem case106: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route460 12)
theorem case107: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route620 9)
theorem case108: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route620 8)
theorem case109: EarlyJoinBridgeNormalRoute.Done (0:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf11
end Research6969.EarlyJoinBridgeHardFit1At100
end Z6969Source2615

-- Source: Research6969.PairReceipts025
section Z6969Source2616
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows500 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,21,some 21,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩]
private theorem paid500 : EarlyJoinBridgeStockPairs.checked rows500 = true := by decide +kernel
theorem route500 (i : Fin 20) : (rows500.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid500 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2616

-- Source: Research6969.PairReceipts026
section Z6969Source2617
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows520 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩]
private theorem paid520 : EarlyJoinBridgeStockPairs.checked rows520 = true := by decide +kernel
theorem route520 (i : Fin 20) : (rows520.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid520 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2617

-- Source: Research6969.PairReceipts027
section Z6969Source2618
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows540 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩]
private theorem paid540 : EarlyJoinBridgeStockPairs.checked rows540 = true := by decide +kernel
theorem route540 (i : Fin 20) : (rows540.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid540 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2618

-- Source: Research6969.PairReceipts028
section Z6969Source2619
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows560 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩]
private theorem paid560 : EarlyJoinBridgeStockPairs.checked rows560 = true := by decide +kernel
theorem route560 (i : Fin 20) : (rows560.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid560 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2619

-- Source: Research6969.PairReceipts029
section Z6969Source2620
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows580 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid580 : EarlyJoinBridgeStockPairs.checked rows580 = true := by decide +kernel
theorem route580 (i : Fin 20) : (rows580.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid580 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2620

-- Source: Research6969.PairReceipts030
section Z6969Source2621
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows600 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,0,separateWhole⟩]
private theorem paid600 : EarlyJoinBridgeStockPairs.checked rows600 = true := by decide +kernel
theorem route600 (i : Fin 20) : (rows600.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid600 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2621
