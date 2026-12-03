import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes23
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit2At030
section Z6969Source2672
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes37:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route1240 10),
    (EarlyJoinPairReceipts.route1240 11),
    (EarlyJoinPairReceipts.route1240 12),
    (EarlyJoinPairReceipts.route1240 13),
    (EarlyJoinPairReceipts.route1240 14),
    (EarlyJoinPairReceipts.route1240 15),
    (EarlyJoinPairReceipts.route1240 16),
    (EarlyJoinPairReceipts.route1240 17),
    (EarlyJoinPairReceipts.route1240 18),
    (EarlyJoinPairReceipts.route1240 19),
    (EarlyJoinPairReceipts.route1260 0),
    (EarlyJoinPairReceipts.route1260 1),
    (EarlyJoinPairReceipts.route1260 2),
    (EarlyJoinPairReceipts.route1260 3),
    (EarlyJoinPairReceipts.route1260 4),
    (EarlyJoinPairReceipts.route1260 5),
    (EarlyJoinPairReceipts.route1260 6),
    (EarlyJoinPairReceipts.route1260 7),
    (EarlyJoinPairReceipts.route1260 8),
    trivial⟩)
theorem case30: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes37
private theorem allAxes77:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route1220 10),
    (EarlyJoinPairReceipts.route1220 11),
    (EarlyJoinPairReceipts.route1220 12),
    (EarlyJoinPairReceipts.route1220 13),
    (EarlyJoinPairReceipts.route1220 14),
    (EarlyJoinPairReceipts.route1220 15),
    (EarlyJoinPairReceipts.route1220 16),
    (EarlyJoinPairReceipts.route1220 17),
    (EarlyJoinPairReceipts.route1220 18),
    (EarlyJoinPairReceipts.route1220 19),
    (EarlyJoinPairReceipts.route1240 0),
    (EarlyJoinPairReceipts.route1240 1),
    (EarlyJoinPairReceipts.route1240 2),
    (EarlyJoinPairReceipts.route1240 3),
    (EarlyJoinPairReceipts.route1240 4),
    (EarlyJoinPairReceipts.route1240 5),
    (EarlyJoinPairReceipts.route1240 6),
    (EarlyJoinPairReceipts.route1240 7),
    (EarlyJoinPairReceipts.route1240 8),
    (EarlyJoinPairReceipts.route1240 9),
    trivial⟩)
theorem case31: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes77
private theorem allAxes119:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,20,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route1200 9),
    (EarlyJoinPairReceipts.route1200 10),
    (EarlyJoinPairReceipts.route1200 11),
    (EarlyJoinPairReceipts.route1200 12),
    (EarlyJoinPairReceipts.route1200 13),
    (EarlyJoinPairReceipts.route1200 14),
    (EarlyJoinPairReceipts.route1200 15),
    (EarlyJoinPairReceipts.route1200 16),
    (EarlyJoinPairReceipts.route1200 17),
    (EarlyJoinPairReceipts.route1200 18),
    (EarlyJoinPairReceipts.route1200 19),
    (EarlyJoinPairReceipts.route1220 0),
    (EarlyJoinPairReceipts.route1220 1),
    (EarlyJoinPairReceipts.route1220 2),
    (EarlyJoinPairReceipts.route1220 3),
    (EarlyJoinPairReceipts.route1220 4),
    (EarlyJoinPairReceipts.route1220 5),
    (EarlyJoinPairReceipts.route1220 6),
    (EarlyJoinPairReceipts.route1220 7),
    (EarlyJoinPairReceipts.route1220 8),
    (EarlyJoinPairReceipts.route1220 9),
    trivial⟩)
theorem case32: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ allAxes119
private theorem leaf120:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨25,27,9,3,21,some 24⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5169 EarlyJoinPairReceipts.check5169 (by decide) (none)
theorem case33: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf120
private def leaf121 := (EarlyJoinPairReceipts.route1200 8)
theorem case34: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨25,27,9,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf121
private def leaf122 := (EarlyJoinPairReceipts.route1340 6)
theorem case35: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf122
private def leaf123 := (EarlyJoinPairReceipts.route1340 5)
theorem case36: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf123
private def leaf124 := (EarlyJoinPairReceipts.route1340 4)
theorem case37: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf124
private def leaf125 := (EarlyJoinPairReceipts.route1340 3)
theorem case38: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf125
private def leaf126 := (EarlyJoinPairReceipts.route1340 2)
theorem case39: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf126
end Research6969.EarlyJoinHardFit2At030
end Z6969Source2672

-- Source: Research6969.PairReceipts072
section Z6969Source2673
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1440 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩]
private theorem paid1440 : EarlyJoinStockPairs.checked rows1440 = true := by decide +kernel
theorem route1440 (i : Fin 20) : (rows1440.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1440 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2673

-- Source: Research6969.PairReceipts073
section Z6969Source2674
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1460 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1460 : EarlyJoinStockPairs.checked rows1460 = true := by decide +kernel
theorem route1460 (i : Fin 20) : (rows1460.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1460 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2674

-- Source: Research6969.PairReceipts074
section Z6969Source2675
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1480 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩]
private theorem paid1480 : EarlyJoinStockPairs.checked rows1480 = true := by decide +kernel
theorem route1480 (i : Fin 20) : (rows1480.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1480 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2675

-- Source: Research6969.PairReceipts075
section Z6969Source2676
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1500 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,0,some 0,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,1,some 1,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,2,some 2,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,3,some 3,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,4,some 4,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,5,some 5,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,6,some 6,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,7,some 7,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,8,some 8,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,9,some 9,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,10,some 10,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,11,some 11,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,12,some 12,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,14,some 14,13,some 13,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩]
private theorem paid1500 : EarlyJoinStockPairs.checked rows1500 = true := by decide +kernel
theorem route1500 (i : Fin 20) : (rows1500.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1500 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2676

-- Source: Research6969.PairReceipts076
section Z6969Source2677
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1520 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,14,some 14,14,some 14,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,13,some 13,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨28,32,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,65,some 96,0,none,257319,[EarlyJoinMeasuredChoices.test87],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,1,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,49,some 64,0,none,385979,[EarlyJoinMeasuredChoices.test1143],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,3,41,some 48,0,none,385979,[EarlyJoinMeasuredChoices.test1133],[]⟩,1,markedWhole⟩,
  ⟨⟨33,40,9,3,31,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test1005],[]⟩,1,surfaceWhole⟩,
  ⟨⟨33,40,9,3,29,some 30,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,1,surfaceWhole⟩]
private theorem paid1520 : EarlyJoinStockPairs.checked rows1520 = true := by decide +kernel
theorem route1520 (i : Fin 20) : (rows1520.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1520 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2677

-- Source: Research6969.EarlyJoinHardFit2At040
section Z6969Source2678
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1340 0)
private def leaf1 := (EarlyJoinPairReceipts.route1340 1)
private def weight2 := EarlyJoinPairRoute.weight 302619 leaf0 leaf1
theorem case40: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route1320 19)
theorem case41: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1320 18)
theorem case42: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1520 3)
theorem case43: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1520 2)
theorem case44: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1520 1)
theorem case45: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf7
private theorem allAxes37:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route1500 6),
    (EarlyJoinPairReceipts.route1500 7),
    (EarlyJoinPairReceipts.route1500 8),
    (EarlyJoinPairReceipts.route1500 9),
    (EarlyJoinPairReceipts.route1500 10),
    (EarlyJoinPairReceipts.route1500 11),
    (EarlyJoinPairReceipts.route1500 12),
    (EarlyJoinPairReceipts.route1500 13),
    (EarlyJoinPairReceipts.route1500 14),
    (EarlyJoinPairReceipts.route1500 15),
    (EarlyJoinPairReceipts.route1500 16),
    (EarlyJoinPairReceipts.route1500 17),
    (EarlyJoinPairReceipts.route1500 18),
    (EarlyJoinPairReceipts.route1500 19),
    (EarlyJoinPairReceipts.route1520 0),
    trivial⟩)
theorem case46: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,14,some 14⟩:=EarlyJoinPairRoute.start _ allAxes37
private theorem allAxes69:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route1480 10),
    (EarlyJoinPairReceipts.route1480 11),
    (EarlyJoinPairReceipts.route1480 12),
    (EarlyJoinPairReceipts.route1480 13),
    (EarlyJoinPairReceipts.route1480 14),
    (EarlyJoinPairReceipts.route1480 15),
    (EarlyJoinPairReceipts.route1480 16),
    (EarlyJoinPairReceipts.route1480 17),
    (EarlyJoinPairReceipts.route1480 18),
    (EarlyJoinPairReceipts.route1480 19),
    (EarlyJoinPairReceipts.route1500 0),
    (EarlyJoinPairReceipts.route1500 1),
    (EarlyJoinPairReceipts.route1500 2),
    (EarlyJoinPairReceipts.route1500 3),
    (EarlyJoinPairReceipts.route1500 4),
    (EarlyJoinPairReceipts.route1500 5),
    trivial⟩)
theorem case47: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes69
private theorem allAxes103:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route1460 13),
    (EarlyJoinPairReceipts.route1460 14),
    (EarlyJoinPairReceipts.route1460 15),
    (EarlyJoinPairReceipts.route1460 16),
    (EarlyJoinPairReceipts.route1460 17),
    (EarlyJoinPairReceipts.route1460 18),
    (EarlyJoinPairReceipts.route1460 19),
    (EarlyJoinPairReceipts.route1480 0),
    (EarlyJoinPairReceipts.route1480 1),
    (EarlyJoinPairReceipts.route1480 2),
    (EarlyJoinPairReceipts.route1480 3),
    (EarlyJoinPairReceipts.route1480 4),
    (EarlyJoinPairReceipts.route1480 5),
    (EarlyJoinPairReceipts.route1480 6),
    (EarlyJoinPairReceipts.route1480 7),
    (EarlyJoinPairReceipts.route1480 8),
    (EarlyJoinPairReceipts.route1480 9),
    trivial⟩)
theorem case48: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes103
private theorem allAxes139:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route1440 15),
    (EarlyJoinPairReceipts.route1440 16),
    (EarlyJoinPairReceipts.route1440 17),
    (EarlyJoinPairReceipts.route1440 18),
    (EarlyJoinPairReceipts.route1440 19),
    (EarlyJoinPairReceipts.route1460 0),
    (EarlyJoinPairReceipts.route1460 1),
    (EarlyJoinPairReceipts.route1460 2),
    (EarlyJoinPairReceipts.route1460 3),
    (EarlyJoinPairReceipts.route1460 4),
    (EarlyJoinPairReceipts.route1460 5),
    (EarlyJoinPairReceipts.route1460 6),
    (EarlyJoinPairReceipts.route1460 7),
    (EarlyJoinPairReceipts.route1460 8),
    (EarlyJoinPairReceipts.route1460 9),
    (EarlyJoinPairReceipts.route1460 10),
    (EarlyJoinPairReceipts.route1460 11),
    (EarlyJoinPairReceipts.route1460 12),
    trivial⟩)
theorem case49: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes139
end Research6969.EarlyJoinHardFit2At040
end Z6969Source2678

-- Source: Research6969.PairReceipts068
section Z6969Source2679
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1360 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,22,some 22,10,some 10,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,11,some 11,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,12,some 12,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,13,some 13,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,14,some 14,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,15,some 15,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,16,some 16,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,17,some 17,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,18,some 18,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,19,some 19,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,20,some 20,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,21,some 21,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,22,some 22,22,some 22,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1843]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1360 : EarlyJoinStockPairs.checked rows1360 = true := by decide +kernel
theorem route1360 (i : Fin 20) : (rows1360.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1360 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2679

-- Source: Research6969.PairReceipts069
section Z6969Source2680
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1380 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,21,some 21,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,21,some 21,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩]
private theorem paid1380 : EarlyJoinStockPairs.checked rows1380 = true := by decide +kernel
theorem route1380 (i : Fin 20) : (rows1380.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1380 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2680

-- Source: Research6969.PairReceipts070
section Z6969Source2681
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1400 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩]
private theorem paid1400 : EarlyJoinStockPairs.checked rows1400 = true := by decide +kernel
theorem route1400 (i : Fin 20) : (rows1400.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1400 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2681

-- Source: Research6969.PairReceipts071
section Z6969Source2682
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1420 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨28,32,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩]
private theorem paid1420 : EarlyJoinStockPairs.checked rows1420 = true := by decide +kernel
theorem route1420 (i : Fin 20) : (rows1420.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1420 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2682

-- Source: Research6969.EarlyJoinHardFit2At050
section Z6969Source2683
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes37:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route1420 16),
    (EarlyJoinPairReceipts.route1420 17),
    (EarlyJoinPairReceipts.route1420 18),
    (EarlyJoinPairReceipts.route1420 19),
    (EarlyJoinPairReceipts.route1440 0),
    (EarlyJoinPairReceipts.route1440 1),
    (EarlyJoinPairReceipts.route1440 2),
    (EarlyJoinPairReceipts.route1440 3),
    (EarlyJoinPairReceipts.route1440 4),
    (EarlyJoinPairReceipts.route1440 5),
    (EarlyJoinPairReceipts.route1440 6),
    (EarlyJoinPairReceipts.route1440 7),
    (EarlyJoinPairReceipts.route1440 8),
    (EarlyJoinPairReceipts.route1440 9),
    (EarlyJoinPairReceipts.route1440 10),
    (EarlyJoinPairReceipts.route1440 11),
    (EarlyJoinPairReceipts.route1440 12),
    (EarlyJoinPairReceipts.route1440 13),
    (EarlyJoinPairReceipts.route1440 14),
    trivial⟩)
theorem case50: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes37
private theorem allAxes77:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route1400 16),
    (EarlyJoinPairReceipts.route1400 17),
    (EarlyJoinPairReceipts.route1400 18),
    (EarlyJoinPairReceipts.route1400 19),
    (EarlyJoinPairReceipts.route1420 0),
    (EarlyJoinPairReceipts.route1420 1),
    (EarlyJoinPairReceipts.route1420 2),
    (EarlyJoinPairReceipts.route1420 3),
    (EarlyJoinPairReceipts.route1420 4),
    (EarlyJoinPairReceipts.route1420 5),
    (EarlyJoinPairReceipts.route1420 6),
    (EarlyJoinPairReceipts.route1420 7),
    (EarlyJoinPairReceipts.route1420 8),
    (EarlyJoinPairReceipts.route1420 9),
    (EarlyJoinPairReceipts.route1420 10),
    (EarlyJoinPairReceipts.route1420 11),
    (EarlyJoinPairReceipts.route1420 12),
    (EarlyJoinPairReceipts.route1420 13),
    (EarlyJoinPairReceipts.route1420 14),
    (EarlyJoinPairReceipts.route1420 15),
    trivial⟩)
theorem case51: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes77
private theorem allAxes119:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,20,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route1380 15),
    (EarlyJoinPairReceipts.route1380 16),
    (EarlyJoinPairReceipts.route1380 17),
    (EarlyJoinPairReceipts.route1380 18),
    (EarlyJoinPairReceipts.route1380 19),
    (EarlyJoinPairReceipts.route1400 0),
    (EarlyJoinPairReceipts.route1400 1),
    (EarlyJoinPairReceipts.route1400 2),
    (EarlyJoinPairReceipts.route1400 3),
    (EarlyJoinPairReceipts.route1400 4),
    (EarlyJoinPairReceipts.route1400 5),
    (EarlyJoinPairReceipts.route1400 6),
    (EarlyJoinPairReceipts.route1400 7),
    (EarlyJoinPairReceipts.route1400 8),
    (EarlyJoinPairReceipts.route1400 9),
    (EarlyJoinPairReceipts.route1400 10),
    (EarlyJoinPairReceipts.route1400 11),
    (EarlyJoinPairReceipts.route1400 12),
    (EarlyJoinPairReceipts.route1400 13),
    (EarlyJoinPairReceipts.route1400 14),
    (EarlyJoinPairReceipts.route1400 15),
    trivial⟩)
theorem case52: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ allAxes119
private theorem allAxes163:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,21,some 21⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinPairReceipts.route1360 13),
    (EarlyJoinPairReceipts.route1360 14),
    (EarlyJoinPairReceipts.route1360 15),
    (EarlyJoinPairReceipts.route1360 16),
    (EarlyJoinPairReceipts.route1360 17),
    (EarlyJoinPairReceipts.route1360 18),
    (EarlyJoinPairReceipts.route1360 19),
    (EarlyJoinPairReceipts.route1380 0),
    (EarlyJoinPairReceipts.route1380 1),
    (EarlyJoinPairReceipts.route1380 2),
    (EarlyJoinPairReceipts.route1380 3),
    (EarlyJoinPairReceipts.route1380 4),
    (EarlyJoinPairReceipts.route1380 5),
    (EarlyJoinPairReceipts.route1380 6),
    (EarlyJoinPairReceipts.route1380 7),
    (EarlyJoinPairReceipts.route1380 8),
    (EarlyJoinPairReceipts.route1380 9),
    (EarlyJoinPairReceipts.route1380 10),
    (EarlyJoinPairReceipts.route1380 11),
    (EarlyJoinPairReceipts.route1380 12),
    (EarlyJoinPairReceipts.route1380 13),
    (EarlyJoinPairReceipts.route1380 14),
    trivial⟩)
theorem case53: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,21,some 21⟩:=EarlyJoinPairRoute.start _ allAxes163
private theorem allAxes209:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,22,some 22⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinPairReceipts.route1340 10),
    (EarlyJoinPairReceipts.route1340 11),
    (EarlyJoinPairReceipts.route1340 12),
    (EarlyJoinPairReceipts.route1340 13),
    (EarlyJoinPairReceipts.route1340 14),
    (EarlyJoinPairReceipts.route1340 15),
    (EarlyJoinPairReceipts.route1340 16),
    (EarlyJoinPairReceipts.route1340 17),
    (EarlyJoinPairReceipts.route1340 18),
    (EarlyJoinPairReceipts.route1340 19),
    (EarlyJoinPairReceipts.route1360 0),
    (EarlyJoinPairReceipts.route1360 1),
    (EarlyJoinPairReceipts.route1360 2),
    (EarlyJoinPairReceipts.route1360 3),
    (EarlyJoinPairReceipts.route1360 4),
    (EarlyJoinPairReceipts.route1360 5),
    (EarlyJoinPairReceipts.route1360 6),
    (EarlyJoinPairReceipts.route1360 7),
    (EarlyJoinPairReceipts.route1360 8),
    (EarlyJoinPairReceipts.route1360 9),
    (EarlyJoinPairReceipts.route1360 10),
    (EarlyJoinPairReceipts.route1360 11),
    (EarlyJoinPairReceipts.route1360 12),
    trivial⟩)
theorem case54: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,22,some 22⟩:=EarlyJoinPairRoute.start _ allAxes209
private def leaf210 := (EarlyJoinPairReceipts.route1340 9)
theorem case55: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,23,some 23⟩:=EarlyJoinPairRoute.start _ leaf210
private def leaf211 := (EarlyJoinPairReceipts.route1340 8)
theorem case56: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,24,some 24⟩:=EarlyJoinPairRoute.start _ leaf211
private theorem leaf212:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨28,32,9,3,25,some 28⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5170 EarlyJoinPairReceipts.check5170 (by decide) (none)
theorem case57: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf212
private def leaf213 := (EarlyJoinPairReceipts.route1340 7)
theorem case58: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨28,32,9,3,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf213
private def leaf214 := (EarlyJoinPairReceipts.route1520 15)
theorem case59: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf214
end Research6969.EarlyJoinHardFit2At050
end Z6969Source2683
