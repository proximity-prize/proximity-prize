import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes11
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinBridgeHardFit2At030
section Z6969Source2672
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes37:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,18,some 18⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinBridgePairReceipts.route1240 10),
    (EarlyJoinBridgePairReceipts.route1240 11),
    (EarlyJoinBridgePairReceipts.route1240 12),
    (EarlyJoinBridgePairReceipts.route1240 13),
    (EarlyJoinBridgePairReceipts.route1240 14),
    (EarlyJoinBridgePairReceipts.route1240 15),
    (EarlyJoinBridgePairReceipts.route1240 16),
    (EarlyJoinBridgePairReceipts.route1240 17),
    (EarlyJoinBridgePairReceipts.route1240 18),
    (EarlyJoinBridgePairReceipts.route1240 19),
    (EarlyJoinBridgePairReceipts.route1260 0),
    (EarlyJoinBridgePairReceipts.route1260 1),
    (EarlyJoinBridgePairReceipts.route1260 2),
    (EarlyJoinBridgePairReceipts.route1260 3),
    (EarlyJoinBridgePairReceipts.route1260 4),
    (EarlyJoinBridgePairReceipts.route1260 5),
    (EarlyJoinBridgePairReceipts.route1260 6),
    (EarlyJoinBridgePairReceipts.route1260 7),
    (EarlyJoinBridgePairReceipts.route1260 8),
    trivial⟩)
theorem case30: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ allAxes37
private theorem allAxes77:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route1220 10),
    (EarlyJoinBridgePairReceipts.route1220 11),
    (EarlyJoinBridgePairReceipts.route1220 12),
    (EarlyJoinBridgePairReceipts.route1220 13),
    (EarlyJoinBridgePairReceipts.route1220 14),
    (EarlyJoinBridgePairReceipts.route1220 15),
    (EarlyJoinBridgePairReceipts.route1220 16),
    (EarlyJoinBridgePairReceipts.route1220 17),
    (EarlyJoinBridgePairReceipts.route1220 18),
    (EarlyJoinBridgePairReceipts.route1220 19),
    (EarlyJoinBridgePairReceipts.route1240 0),
    (EarlyJoinBridgePairReceipts.route1240 1),
    (EarlyJoinBridgePairReceipts.route1240 2),
    (EarlyJoinBridgePairReceipts.route1240 3),
    (EarlyJoinBridgePairReceipts.route1240 4),
    (EarlyJoinBridgePairReceipts.route1240 5),
    (EarlyJoinBridgePairReceipts.route1240 6),
    (EarlyJoinBridgePairReceipts.route1240 7),
    (EarlyJoinBridgePairReceipts.route1240 8),
    (EarlyJoinBridgePairReceipts.route1240 9),
    trivial⟩)
theorem case31: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes77
private theorem allAxes119:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route1200 9),
    (EarlyJoinBridgePairReceipts.route1200 10),
    (EarlyJoinBridgePairReceipts.route1200 11),
    (EarlyJoinBridgePairReceipts.route1200 12),
    (EarlyJoinBridgePairReceipts.route1200 13),
    (EarlyJoinBridgePairReceipts.route1200 14),
    (EarlyJoinBridgePairReceipts.route1200 15),
    (EarlyJoinBridgePairReceipts.route1200 16),
    (EarlyJoinBridgePairReceipts.route1200 17),
    (EarlyJoinBridgePairReceipts.route1200 18),
    (EarlyJoinBridgePairReceipts.route1200 19),
    (EarlyJoinBridgePairReceipts.route1220 0),
    (EarlyJoinBridgePairReceipts.route1220 1),
    (EarlyJoinBridgePairReceipts.route1220 2),
    (EarlyJoinBridgePairReceipts.route1220 3),
    (EarlyJoinBridgePairReceipts.route1220 4),
    (EarlyJoinBridgePairReceipts.route1220 5),
    (EarlyJoinBridgePairReceipts.route1220 6),
    (EarlyJoinBridgePairReceipts.route1220 7),
    (EarlyJoinBridgePairReceipts.route1220 8),
    (EarlyJoinBridgePairReceipts.route1220 9),
    trivial⟩)
theorem case32: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes119
private theorem leaf120:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,21,some 24⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5169 EarlyJoinBridgePairReceipts.check5169 (by decide) (none)
theorem case33: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf120
private def leaf121 := (EarlyJoinBridgePairReceipts.route1200 8)
theorem case34: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf121
private def leaf122 := (EarlyJoinBridgePairReceipts.route1340 6)
theorem case35: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf122
private def leaf123 := (EarlyJoinBridgePairReceipts.route1340 5)
theorem case36: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf123
private def leaf124 := (EarlyJoinBridgePairReceipts.route1340 4)
theorem case37: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf124
private def leaf125 := (EarlyJoinBridgePairReceipts.route1340 3)
theorem case38: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf125
private def leaf126 := (EarlyJoinBridgePairReceipts.route1340 2)
theorem case39: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf126
end Research6969.EarlyJoinBridgeHardFit2At030
end Z6969Source2672

-- Source: Research6969.PairReceipts072
section Z6969Source2673
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1440 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩]
private theorem paid1440 : EarlyJoinBridgeStockPairs.checked rows1440 = true := by decide +kernel
theorem route1440 (i : Fin 20) : (rows1440.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1440 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2673

-- Source: Research6969.PairReceipts073
section Z6969Source2674
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1460 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1460 : EarlyJoinBridgeStockPairs.checked rows1460 = true := by decide +kernel
theorem route1460 (i : Fin 20) : (rows1460.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1460 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2674

-- Source: Research6969.PairReceipts074
section Z6969Source2675
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1480 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1480 : EarlyJoinBridgeStockPairs.checked rows1480 = true := by decide +kernel
theorem route1480 (i : Fin 20) : (rows1480.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1480 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2675

-- Source: Research6969.PairReceipts075
section Z6969Source2676
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1500 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩]
private theorem paid1500 : EarlyJoinBridgeStockPairs.checked rows1500 = true := by decide +kernel
theorem route1500 (i : Fin 20) : (rows1500.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1500 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2676

-- Source: Research6969.PairReceipts076
section Z6969Source2677
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1520 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,14,some 14,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,13,some 13,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,65,some 96,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test87],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,2,49,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,1,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,49,some 64,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1143],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,3,41,some 48,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,3,31,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1005],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,29,some 30,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,1,surfaceWhole⟩]
private theorem paid1520 : EarlyJoinBridgeStockPairs.checked rows1520 = true := by decide +kernel
theorem route1520 (i : Fin 20) : (rows1520.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1520 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2677

-- Source: Research6969.EarlyJoinBridgeHardFit2At040
section Z6969Source2678
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1340 0)
private def leaf1 := (EarlyJoinBridgePairReceipts.route1340 1)
private def weight2 := EarlyJoinBridgePairRoute.weight 302577 leaf0 leaf1
theorem case40: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1320 19)
theorem case41: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1320 18)
theorem case42: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1520 3)
theorem case43: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1520 2)
theorem case44: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1520 1)
theorem case45: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,13,some 13⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private theorem allAxes37:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route1500 6),
    (EarlyJoinBridgePairReceipts.route1500 7),
    (EarlyJoinBridgePairReceipts.route1500 8),
    (EarlyJoinBridgePairReceipts.route1500 9),
    (EarlyJoinBridgePairReceipts.route1500 10),
    (EarlyJoinBridgePairReceipts.route1500 11),
    (EarlyJoinBridgePairReceipts.route1500 12),
    (EarlyJoinBridgePairReceipts.route1500 13),
    (EarlyJoinBridgePairReceipts.route1500 14),
    (EarlyJoinBridgePairReceipts.route1500 15),
    (EarlyJoinBridgePairReceipts.route1500 16),
    (EarlyJoinBridgePairReceipts.route1500 17),
    (EarlyJoinBridgePairReceipts.route1500 18),
    (EarlyJoinBridgePairReceipts.route1500 19),
    (EarlyJoinBridgePairReceipts.route1520 0),
    trivial⟩)
theorem case46: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,14,some 14⟩:=EarlyJoinBridgePairRoute.start _ allAxes37
private theorem allAxes69:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route1480 10),
    (EarlyJoinBridgePairReceipts.route1480 11),
    (EarlyJoinBridgePairReceipts.route1480 12),
    (EarlyJoinBridgePairReceipts.route1480 13),
    (EarlyJoinBridgePairReceipts.route1480 14),
    (EarlyJoinBridgePairReceipts.route1480 15),
    (EarlyJoinBridgePairReceipts.route1480 16),
    (EarlyJoinBridgePairReceipts.route1480 17),
    (EarlyJoinBridgePairReceipts.route1480 18),
    (EarlyJoinBridgePairReceipts.route1480 19),
    (EarlyJoinBridgePairReceipts.route1500 0),
    (EarlyJoinBridgePairReceipts.route1500 1),
    (EarlyJoinBridgePairReceipts.route1500 2),
    (EarlyJoinBridgePairReceipts.route1500 3),
    (EarlyJoinBridgePairReceipts.route1500 4),
    (EarlyJoinBridgePairReceipts.route1500 5),
    trivial⟩)
theorem case47: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes69
private theorem allAxes103:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route1460 13),
    (EarlyJoinBridgePairReceipts.route1460 14),
    (EarlyJoinBridgePairReceipts.route1460 15),
    (EarlyJoinBridgePairReceipts.route1460 16),
    (EarlyJoinBridgePairReceipts.route1460 17),
    (EarlyJoinBridgePairReceipts.route1460 18),
    (EarlyJoinBridgePairReceipts.route1460 19),
    (EarlyJoinBridgePairReceipts.route1480 0),
    (EarlyJoinBridgePairReceipts.route1480 1),
    (EarlyJoinBridgePairReceipts.route1480 2),
    (EarlyJoinBridgePairReceipts.route1480 3),
    (EarlyJoinBridgePairReceipts.route1480 4),
    (EarlyJoinBridgePairReceipts.route1480 5),
    (EarlyJoinBridgePairReceipts.route1480 6),
    (EarlyJoinBridgePairReceipts.route1480 7),
    (EarlyJoinBridgePairReceipts.route1480 8),
    (EarlyJoinBridgePairReceipts.route1480 9),
    trivial⟩)
theorem case48: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes103
private theorem allAxes139:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route1440 15),
    (EarlyJoinBridgePairReceipts.route1440 16),
    (EarlyJoinBridgePairReceipts.route1440 17),
    (EarlyJoinBridgePairReceipts.route1440 18),
    (EarlyJoinBridgePairReceipts.route1440 19),
    (EarlyJoinBridgePairReceipts.route1460 0),
    (EarlyJoinBridgePairReceipts.route1460 1),
    (EarlyJoinBridgePairReceipts.route1460 2),
    (EarlyJoinBridgePairReceipts.route1460 3),
    (EarlyJoinBridgePairReceipts.route1460 4),
    (EarlyJoinBridgePairReceipts.route1460 5),
    (EarlyJoinBridgePairReceipts.route1460 6),
    (EarlyJoinBridgePairReceipts.route1460 7),
    (EarlyJoinBridgePairReceipts.route1460 8),
    (EarlyJoinBridgePairReceipts.route1460 9),
    (EarlyJoinBridgePairReceipts.route1460 10),
    (EarlyJoinBridgePairReceipts.route1460 11),
    (EarlyJoinBridgePairReceipts.route1460 12),
    trivial⟩)
theorem case49: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes139
end Research6969.EarlyJoinBridgeHardFit2At040
end Z6969Source2678

-- Source: Research6969.PairReceipts068
section Z6969Source2679
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1360 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,22,some 22,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1843]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1360 : EarlyJoinBridgeStockPairs.checked rows1360 = true := by decide +kernel
theorem route1360 (i : Fin 20) : (rows1360.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1360 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2679

-- Source: Research6969.PairReceipts069
section Z6969Source2680
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1380 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,21,some 21,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩]
private theorem paid1380 : EarlyJoinBridgeStockPairs.checked rows1380 = true := by decide +kernel
theorem route1380 (i : Fin 20) : (rows1380.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1380 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2680

-- Source: Research6969.PairReceipts070
section Z6969Source2681
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1400 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩]
private theorem paid1400 : EarlyJoinBridgeStockPairs.checked rows1400 = true := by decide +kernel
theorem route1400 (i : Fin 20) : (rows1400.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1400 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2681

-- Source: Research6969.PairReceipts071
section Z6969Source2682
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1420 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩]
private theorem paid1420 : EarlyJoinBridgeStockPairs.checked rows1420 = true := by decide +kernel
theorem route1420 (i : Fin 20) : (rows1420.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1420 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2682

-- Source: Research6969.EarlyJoinBridgeHardFit2At050
section Z6969Source2683
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes37:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,18,some 18⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinBridgePairReceipts.route1420 16),
    (EarlyJoinBridgePairReceipts.route1420 17),
    (EarlyJoinBridgePairReceipts.route1420 18),
    (EarlyJoinBridgePairReceipts.route1420 19),
    (EarlyJoinBridgePairReceipts.route1440 0),
    (EarlyJoinBridgePairReceipts.route1440 1),
    (EarlyJoinBridgePairReceipts.route1440 2),
    (EarlyJoinBridgePairReceipts.route1440 3),
    (EarlyJoinBridgePairReceipts.route1440 4),
    (EarlyJoinBridgePairReceipts.route1440 5),
    (EarlyJoinBridgePairReceipts.route1440 6),
    (EarlyJoinBridgePairReceipts.route1440 7),
    (EarlyJoinBridgePairReceipts.route1440 8),
    (EarlyJoinBridgePairReceipts.route1440 9),
    (EarlyJoinBridgePairReceipts.route1440 10),
    (EarlyJoinBridgePairReceipts.route1440 11),
    (EarlyJoinBridgePairReceipts.route1440 12),
    (EarlyJoinBridgePairReceipts.route1440 13),
    (EarlyJoinBridgePairReceipts.route1440 14),
    trivial⟩)
theorem case50: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ allAxes37
private theorem allAxes77:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route1400 16),
    (EarlyJoinBridgePairReceipts.route1400 17),
    (EarlyJoinBridgePairReceipts.route1400 18),
    (EarlyJoinBridgePairReceipts.route1400 19),
    (EarlyJoinBridgePairReceipts.route1420 0),
    (EarlyJoinBridgePairReceipts.route1420 1),
    (EarlyJoinBridgePairReceipts.route1420 2),
    (EarlyJoinBridgePairReceipts.route1420 3),
    (EarlyJoinBridgePairReceipts.route1420 4),
    (EarlyJoinBridgePairReceipts.route1420 5),
    (EarlyJoinBridgePairReceipts.route1420 6),
    (EarlyJoinBridgePairReceipts.route1420 7),
    (EarlyJoinBridgePairReceipts.route1420 8),
    (EarlyJoinBridgePairReceipts.route1420 9),
    (EarlyJoinBridgePairReceipts.route1420 10),
    (EarlyJoinBridgePairReceipts.route1420 11),
    (EarlyJoinBridgePairReceipts.route1420 12),
    (EarlyJoinBridgePairReceipts.route1420 13),
    (EarlyJoinBridgePairReceipts.route1420 14),
    (EarlyJoinBridgePairReceipts.route1420 15),
    trivial⟩)
theorem case51: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes77
private theorem allAxes119:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route1380 15),
    (EarlyJoinBridgePairReceipts.route1380 16),
    (EarlyJoinBridgePairReceipts.route1380 17),
    (EarlyJoinBridgePairReceipts.route1380 18),
    (EarlyJoinBridgePairReceipts.route1380 19),
    (EarlyJoinBridgePairReceipts.route1400 0),
    (EarlyJoinBridgePairReceipts.route1400 1),
    (EarlyJoinBridgePairReceipts.route1400 2),
    (EarlyJoinBridgePairReceipts.route1400 3),
    (EarlyJoinBridgePairReceipts.route1400 4),
    (EarlyJoinBridgePairReceipts.route1400 5),
    (EarlyJoinBridgePairReceipts.route1400 6),
    (EarlyJoinBridgePairReceipts.route1400 7),
    (EarlyJoinBridgePairReceipts.route1400 8),
    (EarlyJoinBridgePairReceipts.route1400 9),
    (EarlyJoinBridgePairReceipts.route1400 10),
    (EarlyJoinBridgePairReceipts.route1400 11),
    (EarlyJoinBridgePairReceipts.route1400 12),
    (EarlyJoinBridgePairReceipts.route1400 13),
    (EarlyJoinBridgePairReceipts.route1400 14),
    (EarlyJoinBridgePairReceipts.route1400 15),
    trivial⟩)
theorem case52: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes119
private theorem allAxes163:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,21,some 21⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinBridgePairReceipts.route1360 13),
    (EarlyJoinBridgePairReceipts.route1360 14),
    (EarlyJoinBridgePairReceipts.route1360 15),
    (EarlyJoinBridgePairReceipts.route1360 16),
    (EarlyJoinBridgePairReceipts.route1360 17),
    (EarlyJoinBridgePairReceipts.route1360 18),
    (EarlyJoinBridgePairReceipts.route1360 19),
    (EarlyJoinBridgePairReceipts.route1380 0),
    (EarlyJoinBridgePairReceipts.route1380 1),
    (EarlyJoinBridgePairReceipts.route1380 2),
    (EarlyJoinBridgePairReceipts.route1380 3),
    (EarlyJoinBridgePairReceipts.route1380 4),
    (EarlyJoinBridgePairReceipts.route1380 5),
    (EarlyJoinBridgePairReceipts.route1380 6),
    (EarlyJoinBridgePairReceipts.route1380 7),
    (EarlyJoinBridgePairReceipts.route1380 8),
    (EarlyJoinBridgePairReceipts.route1380 9),
    (EarlyJoinBridgePairReceipts.route1380 10),
    (EarlyJoinBridgePairReceipts.route1380 11),
    (EarlyJoinBridgePairReceipts.route1380 12),
    (EarlyJoinBridgePairReceipts.route1380 13),
    (EarlyJoinBridgePairReceipts.route1380 14),
    trivial⟩)
theorem case53: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ allAxes163
private theorem allAxes209:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,22,some 22⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinBridgePairReceipts.route1340 10),
    (EarlyJoinBridgePairReceipts.route1340 11),
    (EarlyJoinBridgePairReceipts.route1340 12),
    (EarlyJoinBridgePairReceipts.route1340 13),
    (EarlyJoinBridgePairReceipts.route1340 14),
    (EarlyJoinBridgePairReceipts.route1340 15),
    (EarlyJoinBridgePairReceipts.route1340 16),
    (EarlyJoinBridgePairReceipts.route1340 17),
    (EarlyJoinBridgePairReceipts.route1340 18),
    (EarlyJoinBridgePairReceipts.route1340 19),
    (EarlyJoinBridgePairReceipts.route1360 0),
    (EarlyJoinBridgePairReceipts.route1360 1),
    (EarlyJoinBridgePairReceipts.route1360 2),
    (EarlyJoinBridgePairReceipts.route1360 3),
    (EarlyJoinBridgePairReceipts.route1360 4),
    (EarlyJoinBridgePairReceipts.route1360 5),
    (EarlyJoinBridgePairReceipts.route1360 6),
    (EarlyJoinBridgePairReceipts.route1360 7),
    (EarlyJoinBridgePairReceipts.route1360 8),
    (EarlyJoinBridgePairReceipts.route1360 9),
    (EarlyJoinBridgePairReceipts.route1360 10),
    (EarlyJoinBridgePairReceipts.route1360 11),
    (EarlyJoinBridgePairReceipts.route1360 12),
    trivial⟩)
theorem case54: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ allAxes209
private def leaf210 := (EarlyJoinBridgePairReceipts.route1340 9)
theorem case55: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,23,some 23⟩:=EarlyJoinBridgePairRoute.start _ leaf210
private def leaf211 := (EarlyJoinBridgePairReceipts.route1340 8)
theorem case56: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,24,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf211
private theorem leaf212:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,25,some 28⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5170 EarlyJoinBridgePairReceipts.check5170 (by decide) (none)
theorem case57: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf212
private def leaf213 := (EarlyJoinBridgePairReceipts.route1340 7)
theorem case58: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf213
private def leaf214 := (EarlyJoinBridgePairReceipts.route1520 15)
theorem case59: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf214
end Research6969.EarlyJoinBridgeHardFit2At050
end Z6969Source2683

-- Source: Research6969.EarlyJoinBridgeHardFit2At060
section Z6969Source2684
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1520 14)
theorem case60: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1520 13)
theorem case61: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1520 12)
theorem case62: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1520 11)
theorem case63: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1520 9)
private def leaf5 := (EarlyJoinBridgePairReceipts.route1520 10)
private def weight6 := EarlyJoinBridgePairRoute.weight 302577 leaf4 leaf5
theorem case64: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1520 8)
theorem case65: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1520 7)
theorem case66: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1520 6)
theorem case67: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route1520 5)
theorem case68: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route1520 4)
theorem case69: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf11
end Research6969.EarlyJoinBridgeHardFit2At060
end Z6969Source2684

-- Source: Research6969.PairReceipts079
section Z6969Source2685
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1580 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,21,some 21,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1580 : EarlyJoinBridgeStockPairs.checked rows1580 = true := by decide +kernel
theorem route1580 (i : Fin 20) : (rows1580.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1580 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2685

-- Source: Research6969.PairReceipts080
section Z6969Source2686
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1600 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩]
private theorem paid1600 : EarlyJoinBridgeStockPairs.checked rows1600 = true := by decide +kernel
theorem route1600 (i : Fin 20) : (rows1600.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1600 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2686

-- Source: Research6969.PairReceipts081
section Z6969Source2687
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1620 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩]
private theorem paid1620 : EarlyJoinBridgeStockPairs.checked rows1620 = true := by decide +kernel
theorem route1620 (i : Fin 20) : (rows1620.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1620 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2687

-- Source: Research6969.PairReceipts082
section Z6969Source2688
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1640 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1640 : EarlyJoinBridgeStockPairs.checked rows1640 = true := by decide +kernel
theorem route1640 (i : Fin 20) : (rows1640.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1640 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2688

-- Source: Research6969.PairReceipts083
section Z6969Source2689
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1660 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩]
private theorem paid1660 : EarlyJoinBridgeStockPairs.checked rows1660 = true := by decide +kernel
theorem route1660 (i : Fin 20) : (rows1660.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1660 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2689

-- Source: Research6969.PairReceipts084
section Z6969Source2690
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1680 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩]
private theorem paid1680 : EarlyJoinBridgeStockPairs.checked rows1680 = true := by decide +kernel
theorem route1680 (i : Fin 20) : (rows1680.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1680 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2690

-- Source: Research6969.PairReceipts085
section Z6969Source2691
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1700 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,14,some 14,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,13,some 13,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,4,29,some 32,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1285],[]⟩,1,markedIntersection⟩]
private theorem paid1700 : EarlyJoinBridgeStockPairs.checked rows1700 = true := by decide +kernel
theorem route1700 (i : Fin 20) : (rows1700.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1700 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2691

-- Source: Research6969.EarlyJoinBridgeHardFit2At070
section Z6969Source2692
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1700 18)
theorem case70: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1700 17)
theorem case71: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1700 16)
theorem case72: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,13,some 13⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private theorem allAxes32:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route1700 1),
    (EarlyJoinBridgePairReceipts.route1700 2),
    (EarlyJoinBridgePairReceipts.route1700 3),
    (EarlyJoinBridgePairReceipts.route1700 4),
    (EarlyJoinBridgePairReceipts.route1700 5),
    (EarlyJoinBridgePairReceipts.route1700 6),
    (EarlyJoinBridgePairReceipts.route1700 7),
    (EarlyJoinBridgePairReceipts.route1700 8),
    (EarlyJoinBridgePairReceipts.route1700 9),
    (EarlyJoinBridgePairReceipts.route1700 10),
    (EarlyJoinBridgePairReceipts.route1700 11),
    (EarlyJoinBridgePairReceipts.route1700 12),
    (EarlyJoinBridgePairReceipts.route1700 13),
    (EarlyJoinBridgePairReceipts.route1700 14),
    (EarlyJoinBridgePairReceipts.route1700 15),
    trivial⟩)
theorem case73: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,14,some 14⟩:=EarlyJoinBridgePairRoute.start _ allAxes32
private theorem allAxes64:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route1680 5),
    (EarlyJoinBridgePairReceipts.route1680 6),
    (EarlyJoinBridgePairReceipts.route1680 7),
    (EarlyJoinBridgePairReceipts.route1680 8),
    (EarlyJoinBridgePairReceipts.route1680 9),
    (EarlyJoinBridgePairReceipts.route1680 10),
    (EarlyJoinBridgePairReceipts.route1680 11),
    (EarlyJoinBridgePairReceipts.route1680 12),
    (EarlyJoinBridgePairReceipts.route1680 13),
    (EarlyJoinBridgePairReceipts.route1680 14),
    (EarlyJoinBridgePairReceipts.route1680 15),
    (EarlyJoinBridgePairReceipts.route1680 16),
    (EarlyJoinBridgePairReceipts.route1680 17),
    (EarlyJoinBridgePairReceipts.route1680 18),
    (EarlyJoinBridgePairReceipts.route1680 19),
    (EarlyJoinBridgePairReceipts.route1700 0),
    trivial⟩)
theorem case74: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes64
private theorem allAxes98:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route1660 8),
    (EarlyJoinBridgePairReceipts.route1660 9),
    (EarlyJoinBridgePairReceipts.route1660 10),
    (EarlyJoinBridgePairReceipts.route1660 11),
    (EarlyJoinBridgePairReceipts.route1660 12),
    (EarlyJoinBridgePairReceipts.route1660 13),
    (EarlyJoinBridgePairReceipts.route1660 14),
    (EarlyJoinBridgePairReceipts.route1660 15),
    (EarlyJoinBridgePairReceipts.route1660 16),
    (EarlyJoinBridgePairReceipts.route1660 17),
    (EarlyJoinBridgePairReceipts.route1660 18),
    (EarlyJoinBridgePairReceipts.route1660 19),
    (EarlyJoinBridgePairReceipts.route1680 0),
    (EarlyJoinBridgePairReceipts.route1680 1),
    (EarlyJoinBridgePairReceipts.route1680 2),
    (EarlyJoinBridgePairReceipts.route1680 3),
    (EarlyJoinBridgePairReceipts.route1680 4),
    trivial⟩)
theorem case75: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes98
private theorem allAxes134:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route1640 10),
    (EarlyJoinBridgePairReceipts.route1640 11),
    (EarlyJoinBridgePairReceipts.route1640 12),
    (EarlyJoinBridgePairReceipts.route1640 13),
    (EarlyJoinBridgePairReceipts.route1640 14),
    (EarlyJoinBridgePairReceipts.route1640 15),
    (EarlyJoinBridgePairReceipts.route1640 16),
    (EarlyJoinBridgePairReceipts.route1640 17),
    (EarlyJoinBridgePairReceipts.route1640 18),
    (EarlyJoinBridgePairReceipts.route1640 19),
    (EarlyJoinBridgePairReceipts.route1660 0),
    (EarlyJoinBridgePairReceipts.route1660 1),
    (EarlyJoinBridgePairReceipts.route1660 2),
    (EarlyJoinBridgePairReceipts.route1660 3),
    (EarlyJoinBridgePairReceipts.route1660 4),
    (EarlyJoinBridgePairReceipts.route1660 5),
    (EarlyJoinBridgePairReceipts.route1660 6),
    (EarlyJoinBridgePairReceipts.route1660 7),
    trivial⟩)
theorem case76: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes134
private theorem allAxes172:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,18,some 18⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinBridgePairReceipts.route1620 11),
    (EarlyJoinBridgePairReceipts.route1620 12),
    (EarlyJoinBridgePairReceipts.route1620 13),
    (EarlyJoinBridgePairReceipts.route1620 14),
    (EarlyJoinBridgePairReceipts.route1620 15),
    (EarlyJoinBridgePairReceipts.route1620 16),
    (EarlyJoinBridgePairReceipts.route1620 17),
    (EarlyJoinBridgePairReceipts.route1620 18),
    (EarlyJoinBridgePairReceipts.route1620 19),
    (EarlyJoinBridgePairReceipts.route1640 0),
    (EarlyJoinBridgePairReceipts.route1640 1),
    (EarlyJoinBridgePairReceipts.route1640 2),
    (EarlyJoinBridgePairReceipts.route1640 3),
    (EarlyJoinBridgePairReceipts.route1640 4),
    (EarlyJoinBridgePairReceipts.route1640 5),
    (EarlyJoinBridgePairReceipts.route1640 6),
    (EarlyJoinBridgePairReceipts.route1640 7),
    (EarlyJoinBridgePairReceipts.route1640 8),
    (EarlyJoinBridgePairReceipts.route1640 9),
    trivial⟩)
theorem case77: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ allAxes172
private theorem allAxes212:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route1600 11),
    (EarlyJoinBridgePairReceipts.route1600 12),
    (EarlyJoinBridgePairReceipts.route1600 13),
    (EarlyJoinBridgePairReceipts.route1600 14),
    (EarlyJoinBridgePairReceipts.route1600 15),
    (EarlyJoinBridgePairReceipts.route1600 16),
    (EarlyJoinBridgePairReceipts.route1600 17),
    (EarlyJoinBridgePairReceipts.route1600 18),
    (EarlyJoinBridgePairReceipts.route1600 19),
    (EarlyJoinBridgePairReceipts.route1620 0),
    (EarlyJoinBridgePairReceipts.route1620 1),
    (EarlyJoinBridgePairReceipts.route1620 2),
    (EarlyJoinBridgePairReceipts.route1620 3),
    (EarlyJoinBridgePairReceipts.route1620 4),
    (EarlyJoinBridgePairReceipts.route1620 5),
    (EarlyJoinBridgePairReceipts.route1620 6),
    (EarlyJoinBridgePairReceipts.route1620 7),
    (EarlyJoinBridgePairReceipts.route1620 8),
    (EarlyJoinBridgePairReceipts.route1620 9),
    (EarlyJoinBridgePairReceipts.route1620 10),
    trivial⟩)
theorem case78: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes212
private theorem allAxes254:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route1580 10),
    (EarlyJoinBridgePairReceipts.route1580 11),
    (EarlyJoinBridgePairReceipts.route1580 12),
    (EarlyJoinBridgePairReceipts.route1580 13),
    (EarlyJoinBridgePairReceipts.route1580 14),
    (EarlyJoinBridgePairReceipts.route1580 15),
    (EarlyJoinBridgePairReceipts.route1580 16),
    (EarlyJoinBridgePairReceipts.route1580 17),
    (EarlyJoinBridgePairReceipts.route1580 18),
    (EarlyJoinBridgePairReceipts.route1580 19),
    (EarlyJoinBridgePairReceipts.route1600 0),
    (EarlyJoinBridgePairReceipts.route1600 1),
    (EarlyJoinBridgePairReceipts.route1600 2),
    (EarlyJoinBridgePairReceipts.route1600 3),
    (EarlyJoinBridgePairReceipts.route1600 4),
    (EarlyJoinBridgePairReceipts.route1600 5),
    (EarlyJoinBridgePairReceipts.route1600 6),
    (EarlyJoinBridgePairReceipts.route1600 7),
    (EarlyJoinBridgePairReceipts.route1600 8),
    (EarlyJoinBridgePairReceipts.route1600 9),
    (EarlyJoinBridgePairReceipts.route1600 10),
    trivial⟩)
theorem case79: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes254
end Research6969.EarlyJoinBridgeHardFit2At070
end Z6969Source2692

-- Source: Research6969.PairReceipts077
section Z6969Source2693
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1540 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,26,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test939],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,25,some 25,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,24,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,23,some 23,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩]
private theorem paid1540 : EarlyJoinBridgeStockPairs.checked rows1540 = true := by decide +kernel
theorem route1540 (i : Fin 20) : (rows1540.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1540 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2693

-- Source: Research6969.PairReceipts078
section Z6969Source2694
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1560 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,3,22,some 22,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1843]⟩,1,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,markedAxisWhole⟩]
private theorem paid1560 : EarlyJoinBridgeStockPairs.checked rows1560 = true := by decide +kernel
theorem route1560 (i : Fin 20) : (rows1560.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1560 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2694

-- Source: Research6969.EarlyJoinBridgeHardFit2At080
section Z6969Source2695
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At080
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes43:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,21,some 21⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinBridgePairReceipts.route1560 8),
    (EarlyJoinBridgePairReceipts.route1560 9),
    (EarlyJoinBridgePairReceipts.route1560 10),
    (EarlyJoinBridgePairReceipts.route1560 11),
    (EarlyJoinBridgePairReceipts.route1560 12),
    (EarlyJoinBridgePairReceipts.route1560 13),
    (EarlyJoinBridgePairReceipts.route1560 14),
    (EarlyJoinBridgePairReceipts.route1560 15),
    (EarlyJoinBridgePairReceipts.route1560 16),
    (EarlyJoinBridgePairReceipts.route1560 17),
    (EarlyJoinBridgePairReceipts.route1560 18),
    (EarlyJoinBridgePairReceipts.route1560 19),
    (EarlyJoinBridgePairReceipts.route1580 0),
    (EarlyJoinBridgePairReceipts.route1580 1),
    (EarlyJoinBridgePairReceipts.route1580 2),
    (EarlyJoinBridgePairReceipts.route1580 3),
    (EarlyJoinBridgePairReceipts.route1580 4),
    (EarlyJoinBridgePairReceipts.route1580 5),
    (EarlyJoinBridgePairReceipts.route1580 6),
    (EarlyJoinBridgePairReceipts.route1580 7),
    (EarlyJoinBridgePairReceipts.route1580 8),
    (EarlyJoinBridgePairReceipts.route1580 9),
    trivial⟩)
theorem case80: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ allAxes43
private theorem allAxes89:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,22,some 22⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinBridgePairReceipts.route1540 5),
    (EarlyJoinBridgePairReceipts.route1540 6),
    (EarlyJoinBridgePairReceipts.route1540 7),
    (EarlyJoinBridgePairReceipts.route1540 8),
    (EarlyJoinBridgePairReceipts.route1540 9),
    (EarlyJoinBridgePairReceipts.route1540 10),
    (EarlyJoinBridgePairReceipts.route1540 11),
    (EarlyJoinBridgePairReceipts.route1540 12),
    (EarlyJoinBridgePairReceipts.route1540 13),
    (EarlyJoinBridgePairReceipts.route1540 14),
    (EarlyJoinBridgePairReceipts.route1540 15),
    (EarlyJoinBridgePairReceipts.route1540 16),
    (EarlyJoinBridgePairReceipts.route1540 17),
    (EarlyJoinBridgePairReceipts.route1540 18),
    (EarlyJoinBridgePairReceipts.route1540 19),
    (EarlyJoinBridgePairReceipts.route1560 0),
    (EarlyJoinBridgePairReceipts.route1560 1),
    (EarlyJoinBridgePairReceipts.route1560 2),
    (EarlyJoinBridgePairReceipts.route1560 3),
    (EarlyJoinBridgePairReceipts.route1560 4),
    (EarlyJoinBridgePairReceipts.route1560 5),
    (EarlyJoinBridgePairReceipts.route1560 6),
    (EarlyJoinBridgePairReceipts.route1560 7),
    trivial⟩)
theorem case81: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ allAxes89
private def leaf90 := (EarlyJoinBridgePairReceipts.route1540 4)
theorem case82: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,23,some 23⟩:=EarlyJoinBridgePairRoute.start _ leaf90
private def leaf91 := (EarlyJoinBridgePairReceipts.route1540 3)
theorem case83: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,24,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf91
private def leaf92 := (EarlyJoinBridgePairReceipts.route1540 2)
theorem case84: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,25,some 25⟩:=EarlyJoinBridgePairRoute.start _ leaf92
private def leaf93 := (EarlyJoinBridgePairReceipts.route1540 1)
theorem case85: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,26,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf93
private def leaf94 := (EarlyJoinBridgePairReceipts.route1540 0)
theorem case86: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf94
private def leaf95 := (EarlyJoinBridgePairReceipts.route1520 19)
theorem case87: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,29,some 30⟩:=EarlyJoinBridgePairRoute.start _ leaf95
private def leaf96 := (EarlyJoinBridgePairReceipts.route1520 18)
theorem case88: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,31,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf96
private theorem leaf97:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨33,40,9,3,33,some 40⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5171 EarlyJoinBridgePairReceipts.check5171 (by decide) (none)
theorem case89: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf97
end Research6969.EarlyJoinBridgeHardFit2At080
end Z6969Source2695
