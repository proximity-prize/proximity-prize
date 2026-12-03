import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes16
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts003
section Z6969Source2586
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows60 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,0,markedWhole⟩,
  ⟨⟨23,24,9,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,0,markedWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩]
private theorem paid60 : EarlyJoinStockPairs.checked rows60 = true := by decide +kernel
theorem route60 (i : Fin 20) : (rows60.get i).Done :=
  EarlyJoinStockPairs.doneAt paid60 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2586

-- Source: Research6969.PairReceipts004
section Z6969Source2587
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows80 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩]
private theorem paid80 : EarlyJoinStockPairs.checked rows80 = true := by decide +kernel
theorem route80 (i : Fin 20) : (rows80.get i).Done :=
  EarlyJoinStockPairs.doneAt paid80 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2587

-- Source: Research6969.PairReceipts005
section Z6969Source2588
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows100 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨23,24,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨23,24,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,0,markedAxisWhole⟩]
private theorem paid100 : EarlyJoinStockPairs.checked rows100 = true := by decide +kernel
theorem route100 (i : Fin 20) : (rows100.get i).Done :=
  EarlyJoinStockPairs.doneAt paid100 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2588

-- Source: Research6969.EarlyJoinHardFit1At030
section Z6969Source2589
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route120 12)
theorem case30: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,14,some 14⟩:=EarlyJoinPairRoute.start _ leaf0
private theorem allAxes32:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨23,24,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route100 16),
    (EarlyJoinPairReceipts.route100 17),
    (EarlyJoinPairReceipts.route100 18),
    (EarlyJoinPairReceipts.route100 19),
    (EarlyJoinPairReceipts.route120 0),
    (EarlyJoinPairReceipts.route120 1),
    (EarlyJoinPairReceipts.route120 2),
    (EarlyJoinPairReceipts.route120 3),
    (EarlyJoinPairReceipts.route120 4),
    (EarlyJoinPairReceipts.route120 5),
    (EarlyJoinPairReceipts.route120 6),
    (EarlyJoinPairReceipts.route120 7),
    (EarlyJoinPairReceipts.route120 8),
    (EarlyJoinPairReceipts.route120 9),
    (EarlyJoinPairReceipts.route120 10),
    (EarlyJoinPairReceipts.route120 11),
    trivial⟩)
theorem case31: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes32
private theorem allAxes66:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨23,24,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route80 19),
    (EarlyJoinPairReceipts.route100 0),
    (EarlyJoinPairReceipts.route100 1),
    (EarlyJoinPairReceipts.route100 2),
    (EarlyJoinPairReceipts.route100 3),
    (EarlyJoinPairReceipts.route100 4),
    (EarlyJoinPairReceipts.route100 5),
    (EarlyJoinPairReceipts.route100 6),
    (EarlyJoinPairReceipts.route100 7),
    (EarlyJoinPairReceipts.route100 8),
    (EarlyJoinPairReceipts.route100 9),
    (EarlyJoinPairReceipts.route100 10),
    (EarlyJoinPairReceipts.route100 11),
    (EarlyJoinPairReceipts.route100 12),
    (EarlyJoinPairReceipts.route100 13),
    (EarlyJoinPairReceipts.route100 14),
    (EarlyJoinPairReceipts.route100 15),
    trivial⟩)
theorem case32: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes66
private theorem allAxes102:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨23,24,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route80 1),
    (EarlyJoinPairReceipts.route80 2),
    (EarlyJoinPairReceipts.route80 3),
    (EarlyJoinPairReceipts.route80 4),
    (EarlyJoinPairReceipts.route80 5),
    (EarlyJoinPairReceipts.route80 6),
    (EarlyJoinPairReceipts.route80 7),
    (EarlyJoinPairReceipts.route80 8),
    (EarlyJoinPairReceipts.route80 9),
    (EarlyJoinPairReceipts.route80 10),
    (EarlyJoinPairReceipts.route80 11),
    (EarlyJoinPairReceipts.route80 12),
    (EarlyJoinPairReceipts.route80 13),
    (EarlyJoinPairReceipts.route80 14),
    (EarlyJoinPairReceipts.route80 15),
    (EarlyJoinPairReceipts.route80 16),
    (EarlyJoinPairReceipts.route80 17),
    (EarlyJoinPairReceipts.route80 18),
    trivial⟩)
theorem case33: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes102
private theorem allAxes140:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨23,24,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route60 2),
    (EarlyJoinPairReceipts.route60 3),
    (EarlyJoinPairReceipts.route60 4),
    (EarlyJoinPairReceipts.route60 5),
    (EarlyJoinPairReceipts.route60 6),
    (EarlyJoinPairReceipts.route60 7),
    (EarlyJoinPairReceipts.route60 8),
    (EarlyJoinPairReceipts.route60 9),
    (EarlyJoinPairReceipts.route60 10),
    (EarlyJoinPairReceipts.route60 11),
    (EarlyJoinPairReceipts.route60 12),
    (EarlyJoinPairReceipts.route60 13),
    (EarlyJoinPairReceipts.route60 14),
    (EarlyJoinPairReceipts.route60 15),
    (EarlyJoinPairReceipts.route60 16),
    (EarlyJoinPairReceipts.route60 17),
    (EarlyJoinPairReceipts.route60 18),
    (EarlyJoinPairReceipts.route60 19),
    (EarlyJoinPairReceipts.route80 0),
    trivial⟩)
theorem case34: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes140
private def leaf141 := (EarlyJoinPairReceipts.route60 1)
theorem case35: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf141
private def leaf142 := (EarlyJoinPairReceipts.route60 0)
theorem case36: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf142
private def leaf143 := (EarlyJoinPairReceipts.route40 19)
theorem case37: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,3,513,some 1024⟩:=EarlyJoinPairRoute.start _ leaf143
private def leaf144 := (EarlyJoinPairReceipts.route120 16)
theorem case38: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,4,513,some 1024⟩:=EarlyJoinPairRoute.start _ leaf144
private def leaf145 := (EarlyJoinPairReceipts.route120 17)
theorem case39: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,5,513,some 1024⟩:=EarlyJoinPairRoute.start _ leaf145
end Research6969.EarlyJoinHardFit1At030
end Z6969Source2589

-- Source: Research6969.PairReceipts007
section Z6969Source2590
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows140 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,1,65,some 96,0,none,128659,[EarlyJoinMeasuredChoices.test7],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨25,27,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,0,markedWhole⟩,
  ⟨⟨25,27,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,0,⟨(.node 8079402342570558),.whole,.impossible,302619⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,2,4,some 8,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,0,markedWhole⟩,
  ⟨⟨25,27,9,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,0,markedWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,21,some 22,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩]
private theorem paid140 : EarlyJoinStockPairs.checked rows140 = true := by decide +kernel
theorem route140 (i : Fin 20) : (rows140.get i).Done :=
  EarlyJoinStockPairs.doneAt paid140 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2590

-- Source: Research6969.EarlyJoinHardFit1At040
section Z6969Source2591
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route120 18)
theorem case40: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨23,24,9,6,513,some 1024⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route140 0)
theorem case41: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,1,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route120 19)
theorem case42: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,1,129,some 256⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route140 9)
theorem case43: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route140 8)
theorem case44: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route140 7)
theorem case45: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route140 6)
theorem case46: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route140 5)
theorem case47: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route140 3)
private def leaf9 := (EarlyJoinPairReceipts.route140 4)
private def weight10 := EarlyJoinPairRoute.weight 302619 leaf8 leaf9
theorem case48: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight10
private def leaf11 := (EarlyJoinPairReceipts.route140 2)
theorem case49: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨25,27,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit1At040
end Z6969Source2591

-- Source: Research6969.PairReceipts009
section Z6969Source2592
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows180 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩]
private theorem paid180 : EarlyJoinStockPairs.checked rows180 = true := by decide +kernel
theorem route180 (i : Fin 20) : (rows180.get i).Done :=
  EarlyJoinStockPairs.doneAt paid180 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2592

-- Source: Research6969.PairReceipts010
section Z6969Source2593
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows200 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩]
private theorem paid200 : EarlyJoinStockPairs.checked rows200 = true := by decide +kernel
theorem route200 (i : Fin 20) : (rows200.get i).Done :=
  EarlyJoinStockPairs.doneAt paid200 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2593

-- Source: Research6969.PairReceipts011
section Z6969Source2594
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows220 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩]
private theorem paid220 : EarlyJoinStockPairs.checked rows220 = true := by decide +kernel
theorem route220 (i : Fin 20) : (rows220.get i).Done :=
  EarlyJoinStockPairs.doneAt paid220 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2594

-- Source: Research6969.PairReceipts012
section Z6969Source2595
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows240 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩]
private theorem paid240 : EarlyJoinStockPairs.checked rows240 = true := by decide +kernel
theorem route240 (i : Fin 20) : (rows240.get i).Done :=
  EarlyJoinStockPairs.doneAt paid240 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2595

-- Source: Research6969.PairReceipts013
section Z6969Source2596
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows260 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩]
private theorem paid260 : EarlyJoinStockPairs.checked rows260 = true := by decide +kernel
theorem route260 (i : Fin 20) : (rows260.get i).Done :=
  EarlyJoinStockPairs.doneAt paid260 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2596

-- Source: Research6969.PairReceipts014
section Z6969Source2597
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows280 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨25,27,9,3,14,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test785],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,3,13,some 13,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,0,surfaceWhole⟩,
  ⟨⟨25,27,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,1,129,some 256,0,none,128659,[EarlyJoinMeasuredChoices.test11],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,1,65,some 96,0,none,128659,[EarlyJoinMeasuredChoices.test7],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨28,32,9,2,65,some 96,0,none,257319,[EarlyJoinMeasuredChoices.test87],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,0,markedWhole⟩,
  ⟨⟨28,32,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,0,⟨(.node 8079402342570558),.whole,.impossible,302619⟩⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,0,surfaceWhole⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,0,surfaceWhole⟩]
private theorem paid280 : EarlyJoinStockPairs.checked rows280 = true := by decide +kernel
theorem route280 (i : Fin 20) : (rows280.get i).Done :=
  EarlyJoinStockPairs.doneAt paid280 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2597
