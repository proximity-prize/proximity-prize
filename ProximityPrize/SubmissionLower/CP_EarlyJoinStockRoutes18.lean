import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes17
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit1At050
section Z6969Source2598
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route140 1)
theorem case50: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route280 9)
theorem case51: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route280 8)
theorem case52: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route280 7)
theorem case53: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route280 6)
theorem case54: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,14,some 14⟩:=EarlyJoinPairRoute.start _ leaf4
private theorem allAxes36:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route260 10),
    (EarlyJoinPairReceipts.route260 11),
    (EarlyJoinPairReceipts.route260 12),
    (EarlyJoinPairReceipts.route260 13),
    (EarlyJoinPairReceipts.route260 14),
    (EarlyJoinPairReceipts.route260 15),
    (EarlyJoinPairReceipts.route260 16),
    (EarlyJoinPairReceipts.route260 17),
    (EarlyJoinPairReceipts.route260 18),
    (EarlyJoinPairReceipts.route260 19),
    (EarlyJoinPairReceipts.route280 0),
    (EarlyJoinPairReceipts.route280 1),
    (EarlyJoinPairReceipts.route280 2),
    (EarlyJoinPairReceipts.route280 3),
    (EarlyJoinPairReceipts.route280 4),
    (EarlyJoinPairReceipts.route280 5),
    trivial⟩)
theorem case55: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes36
private theorem allAxes70:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route240 13),
    (EarlyJoinPairReceipts.route240 14),
    (EarlyJoinPairReceipts.route240 15),
    (EarlyJoinPairReceipts.route240 16),
    (EarlyJoinPairReceipts.route240 17),
    (EarlyJoinPairReceipts.route240 18),
    (EarlyJoinPairReceipts.route240 19),
    (EarlyJoinPairReceipts.route260 0),
    (EarlyJoinPairReceipts.route260 1),
    (EarlyJoinPairReceipts.route260 2),
    (EarlyJoinPairReceipts.route260 3),
    (EarlyJoinPairReceipts.route260 4),
    (EarlyJoinPairReceipts.route260 5),
    (EarlyJoinPairReceipts.route260 6),
    (EarlyJoinPairReceipts.route260 7),
    (EarlyJoinPairReceipts.route260 8),
    (EarlyJoinPairReceipts.route260 9),
    trivial⟩)
theorem case56: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes70
private theorem allAxes106:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route220 15),
    (EarlyJoinPairReceipts.route220 16),
    (EarlyJoinPairReceipts.route220 17),
    (EarlyJoinPairReceipts.route220 18),
    (EarlyJoinPairReceipts.route220 19),
    (EarlyJoinPairReceipts.route240 0),
    (EarlyJoinPairReceipts.route240 1),
    (EarlyJoinPairReceipts.route240 2),
    (EarlyJoinPairReceipts.route240 3),
    (EarlyJoinPairReceipts.route240 4),
    (EarlyJoinPairReceipts.route240 5),
    (EarlyJoinPairReceipts.route240 6),
    (EarlyJoinPairReceipts.route240 7),
    (EarlyJoinPairReceipts.route240 8),
    (EarlyJoinPairReceipts.route240 9),
    (EarlyJoinPairReceipts.route240 10),
    (EarlyJoinPairReceipts.route240 11),
    (EarlyJoinPairReceipts.route240 12),
    trivial⟩)
theorem case57: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes106
private theorem allAxes144:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route200 16),
    (EarlyJoinPairReceipts.route200 17),
    (EarlyJoinPairReceipts.route200 18),
    (EarlyJoinPairReceipts.route200 19),
    (EarlyJoinPairReceipts.route220 0),
    (EarlyJoinPairReceipts.route220 1),
    (EarlyJoinPairReceipts.route220 2),
    (EarlyJoinPairReceipts.route220 3),
    (EarlyJoinPairReceipts.route220 4),
    (EarlyJoinPairReceipts.route220 5),
    (EarlyJoinPairReceipts.route220 6),
    (EarlyJoinPairReceipts.route220 7),
    (EarlyJoinPairReceipts.route220 8),
    (EarlyJoinPairReceipts.route220 9),
    (EarlyJoinPairReceipts.route220 10),
    (EarlyJoinPairReceipts.route220 11),
    (EarlyJoinPairReceipts.route220 12),
    (EarlyJoinPairReceipts.route220 13),
    (EarlyJoinPairReceipts.route220 14),
    trivial⟩)
theorem case58: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes144
private theorem allAxes184:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route180 16),
    (EarlyJoinPairReceipts.route180 17),
    (EarlyJoinPairReceipts.route180 18),
    (EarlyJoinPairReceipts.route180 19),
    (EarlyJoinPairReceipts.route200 0),
    (EarlyJoinPairReceipts.route200 1),
    (EarlyJoinPairReceipts.route200 2),
    (EarlyJoinPairReceipts.route200 3),
    (EarlyJoinPairReceipts.route200 4),
    (EarlyJoinPairReceipts.route200 5),
    (EarlyJoinPairReceipts.route200 6),
    (EarlyJoinPairReceipts.route200 7),
    (EarlyJoinPairReceipts.route200 8),
    (EarlyJoinPairReceipts.route200 9),
    (EarlyJoinPairReceipts.route200 10),
    (EarlyJoinPairReceipts.route200 11),
    (EarlyJoinPairReceipts.route200 12),
    (EarlyJoinPairReceipts.route200 13),
    (EarlyJoinPairReceipts.route200 14),
    (EarlyJoinPairReceipts.route200 15),
    trivial⟩)
theorem case59: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes184
end Research6969.EarlyJoinHardFit1At050
end Z6969Source2598

-- Source: Research6969.PairReceipts008
section Z6969Source2599
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows160 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,21,some 22,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,22,some 22,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,0,markedAxisWhole⟩]
private theorem paid160 : EarlyJoinStockPairs.checked rows160 = true := by decide +kernel
theorem route160 (i : Fin 20) : (rows160.get i).Done :=
  EarlyJoinStockPairs.doneAt paid160 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2599

-- Source: Research6969.PairReceipts015
section Z6969Source2600
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows300 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,25,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,0,some 0,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,1,some 1,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,2,some 2,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,3,some 3,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,4,some 4,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,5,some 5,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,6,some 6,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,7,some 7,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,8,some 8,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,9,some 9,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,10,some 10,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩]
private theorem paid300 : EarlyJoinStockPairs.checked rows300 = true := by decide +kernel
theorem route300 (i : Fin 20) : (rows300.get i).Done :=
  EarlyJoinStockPairs.doneAt paid300 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2600

-- Source: Research6969.EarlyJoinHardFit1At060
section Z6969Source2601
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes41:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,20,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route160 15),
    (EarlyJoinPairReceipts.route160 16),
    (EarlyJoinPairReceipts.route160 17),
    (EarlyJoinPairReceipts.route160 18),
    (EarlyJoinPairReceipts.route160 19),
    (EarlyJoinPairReceipts.route180 0),
    (EarlyJoinPairReceipts.route180 1),
    (EarlyJoinPairReceipts.route180 2),
    (EarlyJoinPairReceipts.route180 3),
    (EarlyJoinPairReceipts.route180 4),
    (EarlyJoinPairReceipts.route180 5),
    (EarlyJoinPairReceipts.route180 6),
    (EarlyJoinPairReceipts.route180 7),
    (EarlyJoinPairReceipts.route180 8),
    (EarlyJoinPairReceipts.route180 9),
    (EarlyJoinPairReceipts.route180 10),
    (EarlyJoinPairReceipts.route180 11),
    (EarlyJoinPairReceipts.route180 12),
    (EarlyJoinPairReceipts.route180 13),
    (EarlyJoinPairReceipts.route180 14),
    (EarlyJoinPairReceipts.route180 15),
    trivial⟩)
theorem case60: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ allAxes41
private theorem allAxes87:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨25,27,9,3,21,some 22⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinPairReceipts.route140 12),
    (EarlyJoinPairReceipts.route140 13),
    (EarlyJoinPairReceipts.route140 14),
    (EarlyJoinPairReceipts.route140 15),
    (EarlyJoinPairReceipts.route140 16),
    (EarlyJoinPairReceipts.route140 17),
    (EarlyJoinPairReceipts.route140 18),
    (EarlyJoinPairReceipts.route140 19),
    (EarlyJoinPairReceipts.route160 0),
    (EarlyJoinPairReceipts.route160 1),
    (EarlyJoinPairReceipts.route160 2),
    (EarlyJoinPairReceipts.route160 3),
    (EarlyJoinPairReceipts.route160 4),
    (EarlyJoinPairReceipts.route160 5),
    (EarlyJoinPairReceipts.route160 6),
    (EarlyJoinPairReceipts.route160 7),
    (EarlyJoinPairReceipts.route160 8),
    (EarlyJoinPairReceipts.route160 9),
    (EarlyJoinPairReceipts.route160 10),
    (EarlyJoinPairReceipts.route160 11),
    (EarlyJoinPairReceipts.route160 12),
    (EarlyJoinPairReceipts.route160 13),
    (EarlyJoinPairReceipts.route160 14),
    trivial⟩)
theorem case61: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,21,some 22⟩:=EarlyJoinPairRoute.start _ allAxes87
private def leaf88 := (EarlyJoinPairReceipts.route140 11)
theorem case62: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf88
private def leaf89 := (EarlyJoinPairReceipts.route140 10)
theorem case63: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf89
private def leaf90 := (EarlyJoinPairReceipts.route280 11)
theorem case64: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,1,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf90
private def leaf91 := (EarlyJoinPairReceipts.route280 10)
theorem case65: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,1,129,some 256⟩:=EarlyJoinPairRoute.start _ leaf91
private def leaf92 := (EarlyJoinPairReceipts.route300 3)
theorem case66: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf92
private def leaf93 := (EarlyJoinPairReceipts.route300 2)
theorem case67: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf93
private def leaf94 := (EarlyJoinPairReceipts.route300 1)
theorem case68: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf94
private def leaf95 := (EarlyJoinPairReceipts.route300 0)
theorem case69: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf95
end Research6969.EarlyJoinHardFit1At060
end Z6969Source2601

-- Source: Research6969.PairReceipts023
section Z6969Source2602
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows460 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,4,21,some 24,0,none,514639,[EarlyJoinMeasuredChoices.test1270],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,4,17,some 20,0,none,514639,[EarlyJoinMeasuredChoices.test1268],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,4,13,some 16,0,none,514639,[EarlyJoinMeasuredChoices.test1256],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,1,65,some 96,0,none,128659,[EarlyJoinMeasuredChoices.test7],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨33,40,9,2,65,some 96,0,none,257319,[EarlyJoinMeasuredChoices.test87],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,0,⟨(.node 8079402342570558),.whole,.impossible,302619⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,0,surfaceWhole⟩]
private theorem paid460 : EarlyJoinStockPairs.checked rows460 = true := by decide +kernel
theorem route460 (i : Fin 20) : (rows460.get i).Done :=
  EarlyJoinStockPairs.doneAt paid460 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2602

-- Source: Research6969.EarlyJoinHardFit1At070
section Z6969Source2603
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route280 19)
theorem case70: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route280 17)
private def leaf2 := (EarlyJoinPairReceipts.route280 18)
private def weight3 := EarlyJoinPairRoute.weight 302619 leaf1 leaf2
theorem case71: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight3
private def leaf4 := (EarlyJoinPairReceipts.route280 16)
theorem case72: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route280 15)
theorem case73: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route280 14)
theorem case74: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route280 13)
theorem case75: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route280 12)
theorem case76: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,2,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route460 7)
theorem case77: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route460 6)
theorem case78: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route460 5)
theorem case79: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit1At070
end Z6969Source2603

-- Source: Research6969.PairReceipts016
section Z6969Source2604
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows320 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,22,some 22,11,some 11,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,12,some 12,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,13,some 13,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,14,some 14,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,15,some 15,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,16,some 16,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,17,some 17,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,18,some 18,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,19,some 19,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,20,some 20,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,21,some 21,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,22,some 22,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩]
private theorem paid320 : EarlyJoinStockPairs.checked rows320 = true := by decide +kernel
theorem route320 (i : Fin 20) : (rows320.get i).Done :=
  EarlyJoinStockPairs.doneAt paid320 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2604

-- Source: Research6969.PairReceipts017
section Z6969Source2605
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows340 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,21,some 21,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid340 : EarlyJoinStockPairs.checked rows340 = true := by decide +kernel
theorem route340 (i : Fin 20) : (rows340.get i).Done :=
  EarlyJoinStockPairs.doneAt paid340 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2605

-- Source: Research6969.PairReceipts018
section Z6969Source2606
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows360 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩]
private theorem paid360 : EarlyJoinStockPairs.checked rows360 = true := by decide +kernel
theorem route360 (i : Fin 20) : (rows360.get i).Done :=
  EarlyJoinStockPairs.doneAt paid360 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2606

-- Source: Research6969.PairReceipts019
section Z6969Source2607
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows380 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩]
private theorem paid380 : EarlyJoinStockPairs.checked rows380 = true := by decide +kernel
theorem route380 (i : Fin 20) : (rows380.get i).Done :=
  EarlyJoinStockPairs.doneAt paid380 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2607

-- Source: Research6969.PairReceipts020
section Z6969Source2608
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows400 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid400 : EarlyJoinStockPairs.checked rows400 = true := by decide +kernel
theorem route400 (i : Fin 20) : (rows400.get i).Done :=
  EarlyJoinStockPairs.doneAt paid400 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2608

-- Source: Research6969.PairReceipts021
section Z6969Source2609
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows420 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩]
private theorem paid420 : EarlyJoinStockPairs.checked rows420 = true := by decide +kernel
theorem route420 (i : Fin 20) : (rows420.get i).Done :=
  EarlyJoinStockPairs.doneAt paid420 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2609
