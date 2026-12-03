import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes22
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts057
section Z6969Source2660
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1140 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,3,17,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩]
private theorem paid1140 : EarlyJoinStockPairs.checked rows1140 = true := by decide +kernel
theorem route1140 (i : Fin 20) : (rows1140.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1140 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2660

-- Source: Research6969.PairReceipts058
section Z6969Source2661
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1160 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩]
private theorem paid1160 : EarlyJoinStockPairs.checked rows1160 = true := by decide +kernel
theorem route1160 (i : Fin 20) : (rows1160.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1160 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2661

-- Source: Research6969.PairReceipts060
section Z6969Source2662
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1200 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,1,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,2,4,some 8,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,1,markedWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩]
private theorem paid1200 : EarlyJoinStockPairs.checked rows1200 = true := by decide +kernel
theorem route1200 (i : Fin 20) : (rows1200.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1200 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2662

-- Source: Research6969.EarlyJoinHardFit2At010
section Z6969Source2663
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes29:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route1180 1),
    (EarlyJoinPairReceipts.route1180 2),
    (EarlyJoinPairReceipts.route1180 3),
    (EarlyJoinPairReceipts.route1180 4),
    (EarlyJoinPairReceipts.route1180 5),
    (EarlyJoinPairReceipts.route1180 6),
    (EarlyJoinPairReceipts.route1180 7),
    (EarlyJoinPairReceipts.route1180 8),
    (EarlyJoinPairReceipts.route1180 9),
    (EarlyJoinPairReceipts.route1180 10),
    (EarlyJoinPairReceipts.route1180 11),
    (EarlyJoinPairReceipts.route1180 12),
    (EarlyJoinPairReceipts.route1180 13),
    (EarlyJoinPairReceipts.route1180 14),
    (EarlyJoinPairReceipts.route1180 15),
    trivial⟩)
theorem case10: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,14,some 14⟩:=EarlyJoinPairRoute.start _ allAxes29
private theorem allAxes61:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route1160 5),
    (EarlyJoinPairReceipts.route1160 6),
    (EarlyJoinPairReceipts.route1160 7),
    (EarlyJoinPairReceipts.route1160 8),
    (EarlyJoinPairReceipts.route1160 9),
    (EarlyJoinPairReceipts.route1160 10),
    (EarlyJoinPairReceipts.route1160 11),
    (EarlyJoinPairReceipts.route1160 12),
    (EarlyJoinPairReceipts.route1160 13),
    (EarlyJoinPairReceipts.route1160 14),
    (EarlyJoinPairReceipts.route1160 15),
    (EarlyJoinPairReceipts.route1160 16),
    (EarlyJoinPairReceipts.route1160 17),
    (EarlyJoinPairReceipts.route1160 18),
    (EarlyJoinPairReceipts.route1160 19),
    (EarlyJoinPairReceipts.route1180 0),
    trivial⟩)
theorem case11: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes61
private theorem allAxes95:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route1140 8),
    (EarlyJoinPairReceipts.route1140 9),
    (EarlyJoinPairReceipts.route1140 10),
    (EarlyJoinPairReceipts.route1140 11),
    (EarlyJoinPairReceipts.route1140 12),
    (EarlyJoinPairReceipts.route1140 13),
    (EarlyJoinPairReceipts.route1140 14),
    (EarlyJoinPairReceipts.route1140 15),
    (EarlyJoinPairReceipts.route1140 16),
    (EarlyJoinPairReceipts.route1140 17),
    (EarlyJoinPairReceipts.route1140 18),
    (EarlyJoinPairReceipts.route1140 19),
    (EarlyJoinPairReceipts.route1160 0),
    (EarlyJoinPairReceipts.route1160 1),
    (EarlyJoinPairReceipts.route1160 2),
    (EarlyJoinPairReceipts.route1160 3),
    (EarlyJoinPairReceipts.route1160 4),
    trivial⟩)
theorem case12: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes95
private theorem allAxes137:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨23,24,9,3,17,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route1120 7),
    (EarlyJoinPairReceipts.route1120 8),
    (EarlyJoinPairReceipts.route1120 9),
    (EarlyJoinPairReceipts.route1120 10),
    (EarlyJoinPairReceipts.route1120 11),
    (EarlyJoinPairReceipts.route1120 12),
    (EarlyJoinPairReceipts.route1120 13),
    (EarlyJoinPairReceipts.route1120 14),
    (EarlyJoinPairReceipts.route1120 15),
    (EarlyJoinPairReceipts.route1120 16),
    (EarlyJoinPairReceipts.route1120 17),
    (EarlyJoinPairReceipts.route1120 18),
    (EarlyJoinPairReceipts.route1120 19),
    (EarlyJoinPairReceipts.route1140 0),
    (EarlyJoinPairReceipts.route1140 1),
    (EarlyJoinPairReceipts.route1140 2),
    (EarlyJoinPairReceipts.route1140 3),
    (EarlyJoinPairReceipts.route1140 4),
    (EarlyJoinPairReceipts.route1140 5),
    (EarlyJoinPairReceipts.route1140 6),
    (EarlyJoinPairReceipts.route1140 7),
    trivial⟩)
theorem case13: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ allAxes137
private def leaf138 := (EarlyJoinPairReceipts.route1120 6)
theorem case14: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨23,24,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf138
private def leaf139 := (EarlyJoinPairReceipts.route1200 7)
theorem case15: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf139
private def leaf140 := (EarlyJoinPairReceipts.route1200 6)
theorem case16: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf140
private def leaf141 := (EarlyJoinPairReceipts.route1200 5)
theorem case17: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf141
private def leaf142 := (EarlyJoinPairReceipts.route1200 4)
theorem case18: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf142
private def leaf143 := (EarlyJoinPairReceipts.route1200 3)
theorem case19: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf143
end Research6969.EarlyJoinHardFit2At010
end Z6969Source2663

-- Source: Research6969.PairReceipts063
section Z6969Source2664
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1260 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩]
private theorem paid1260 : EarlyJoinStockPairs.checked rows1260 = true := by decide +kernel
theorem route1260 (i : Fin 20) : (rows1260.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1260 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2664

-- Source: Research6969.PairReceipts064
section Z6969Source2665
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1280 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid1280 : EarlyJoinStockPairs.checked rows1280 = true := by decide +kernel
theorem route1280 (i : Fin 20) : (rows1280.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1280 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2665

-- Source: Research6969.PairReceipts065
section Z6969Source2666
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1300 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩]
private theorem paid1300 : EarlyJoinStockPairs.checked rows1300 = true := by decide +kernel
theorem route1300 (i : Fin 20) : (rows1300.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1300 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2666

-- Source: Research6969.PairReceipts066
section Z6969Source2667
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1320 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,14,some 14,0,some 0,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,1,some 1,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,2,some 2,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,3,some 3,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,4,some 4,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,5,some 5,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,6,some 6,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,7,some 7,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,8,some 8,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,9,some 9,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,10,some 10,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,11,some 11,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,12,some 12,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,13,some 13,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,14,some 14,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,13,some 13,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨25,27,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩]
private theorem paid1320 : EarlyJoinStockPairs.checked rows1320 = true := by decide +kernel
theorem route1320 (i : Fin 20) : (rows1320.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1320 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2667

-- Source: Research6969.EarlyJoinHardFit2At020
section Z6969Source2668
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1200 1)
private def leaf1 := (EarlyJoinPairReceipts.route1200 2)
private def weight2 := EarlyJoinPairRoute.weight 302619 leaf0 leaf1
theorem case20: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route1200 0)
theorem case21: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1180 19)
theorem case22: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1320 17)
theorem case23: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1320 16)
theorem case24: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1320 15)
theorem case25: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf7
private theorem allAxes37:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route1320 0),
    (EarlyJoinPairReceipts.route1320 1),
    (EarlyJoinPairReceipts.route1320 2),
    (EarlyJoinPairReceipts.route1320 3),
    (EarlyJoinPairReceipts.route1320 4),
    (EarlyJoinPairReceipts.route1320 5),
    (EarlyJoinPairReceipts.route1320 6),
    (EarlyJoinPairReceipts.route1320 7),
    (EarlyJoinPairReceipts.route1320 8),
    (EarlyJoinPairReceipts.route1320 9),
    (EarlyJoinPairReceipts.route1320 10),
    (EarlyJoinPairReceipts.route1320 11),
    (EarlyJoinPairReceipts.route1320 12),
    (EarlyJoinPairReceipts.route1320 13),
    (EarlyJoinPairReceipts.route1320 14),
    trivial⟩)
theorem case26: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,14,some 14⟩:=EarlyJoinPairRoute.start _ allAxes37
private theorem allAxes69:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route1300 4),
    (EarlyJoinPairReceipts.route1300 5),
    (EarlyJoinPairReceipts.route1300 6),
    (EarlyJoinPairReceipts.route1300 7),
    (EarlyJoinPairReceipts.route1300 8),
    (EarlyJoinPairReceipts.route1300 9),
    (EarlyJoinPairReceipts.route1300 10),
    (EarlyJoinPairReceipts.route1300 11),
    (EarlyJoinPairReceipts.route1300 12),
    (EarlyJoinPairReceipts.route1300 13),
    (EarlyJoinPairReceipts.route1300 14),
    (EarlyJoinPairReceipts.route1300 15),
    (EarlyJoinPairReceipts.route1300 16),
    (EarlyJoinPairReceipts.route1300 17),
    (EarlyJoinPairReceipts.route1300 18),
    (EarlyJoinPairReceipts.route1300 19),
    trivial⟩)
theorem case27: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes69
private theorem allAxes103:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route1280 7),
    (EarlyJoinPairReceipts.route1280 8),
    (EarlyJoinPairReceipts.route1280 9),
    (EarlyJoinPairReceipts.route1280 10),
    (EarlyJoinPairReceipts.route1280 11),
    (EarlyJoinPairReceipts.route1280 12),
    (EarlyJoinPairReceipts.route1280 13),
    (EarlyJoinPairReceipts.route1280 14),
    (EarlyJoinPairReceipts.route1280 15),
    (EarlyJoinPairReceipts.route1280 16),
    (EarlyJoinPairReceipts.route1280 17),
    (EarlyJoinPairReceipts.route1280 18),
    (EarlyJoinPairReceipts.route1280 19),
    (EarlyJoinPairReceipts.route1300 0),
    (EarlyJoinPairReceipts.route1300 1),
    (EarlyJoinPairReceipts.route1300 2),
    (EarlyJoinPairReceipts.route1300 3),
    trivial⟩)
theorem case28: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes103
private theorem allAxes139:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route1260 9),
    (EarlyJoinPairReceipts.route1260 10),
    (EarlyJoinPairReceipts.route1260 11),
    (EarlyJoinPairReceipts.route1260 12),
    (EarlyJoinPairReceipts.route1260 13),
    (EarlyJoinPairReceipts.route1260 14),
    (EarlyJoinPairReceipts.route1260 15),
    (EarlyJoinPairReceipts.route1260 16),
    (EarlyJoinPairReceipts.route1260 17),
    (EarlyJoinPairReceipts.route1260 18),
    (EarlyJoinPairReceipts.route1260 19),
    (EarlyJoinPairReceipts.route1280 0),
    (EarlyJoinPairReceipts.route1280 1),
    (EarlyJoinPairReceipts.route1280 2),
    (EarlyJoinPairReceipts.route1280 3),
    (EarlyJoinPairReceipts.route1280 4),
    (EarlyJoinPairReceipts.route1280 5),
    (EarlyJoinPairReceipts.route1280 6),
    trivial⟩)
theorem case29: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes139
end Research6969.EarlyJoinHardFit2At020
end Z6969Source2668

-- Source: Research6969.PairReceipts061
section Z6969Source2669
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1220 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1220 : EarlyJoinStockPairs.checked rows1220 = true := by decide +kernel
theorem route1220 (i : Fin 20) : (rows1220.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1220 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2669

-- Source: Research6969.PairReceipts062
section Z6969Source2670
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1240 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1240 : EarlyJoinStockPairs.checked rows1240 = true := by decide +kernel
theorem route1240 (i : Fin 20) : (rows1240.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1240 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2670

-- Source: Research6969.PairReceipts067
section Z6969Source2671
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1340 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,1,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,1,markedWhole⟩,
  ⟨⟨28,32,9,3,24,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,23,some 23,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,0,some 0,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,1,some 1,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,2,some 2,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,3,some 3,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,4,some 4,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,5,some 5,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,6,some 6,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,7,some 7,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,8,some 8,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,9,some 9,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1340 : EarlyJoinStockPairs.checked rows1340 = true := by decide +kernel
theorem route1340 (i : Fin 20) : (rows1340.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1340 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2671
