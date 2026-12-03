import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes18
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts022
section Z6969Source2610
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows440 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,0,markedAxisWhole⟩,
  ⟨⟨28,32,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩]
private theorem paid440 : EarlyJoinStockPairs.checked rows440 = true := by decide +kernel
theorem route440 (i : Fin 20) : (rows440.get i).Done :=
  EarlyJoinStockPairs.doneAt paid440 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2610

-- Source: Research6969.EarlyJoinHardFit1At080
section Z6969Source2611
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At080
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes31:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,15,some 15⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinPairReceipts.route440 9),
    (EarlyJoinPairReceipts.route440 10),
    (EarlyJoinPairReceipts.route440 11),
    (EarlyJoinPairReceipts.route440 12),
    (EarlyJoinPairReceipts.route440 13),
    (EarlyJoinPairReceipts.route440 14),
    (EarlyJoinPairReceipts.route440 15),
    (EarlyJoinPairReceipts.route440 16),
    (EarlyJoinPairReceipts.route440 17),
    (EarlyJoinPairReceipts.route440 18),
    (EarlyJoinPairReceipts.route440 19),
    (EarlyJoinPairReceipts.route460 0),
    (EarlyJoinPairReceipts.route460 1),
    (EarlyJoinPairReceipts.route460 2),
    (EarlyJoinPairReceipts.route460 3),
    (EarlyJoinPairReceipts.route460 4),
    trivial⟩)
theorem case80: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ allAxes31
private theorem allAxes65:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route420 12),
    (EarlyJoinPairReceipts.route420 13),
    (EarlyJoinPairReceipts.route420 14),
    (EarlyJoinPairReceipts.route420 15),
    (EarlyJoinPairReceipts.route420 16),
    (EarlyJoinPairReceipts.route420 17),
    (EarlyJoinPairReceipts.route420 18),
    (EarlyJoinPairReceipts.route420 19),
    (EarlyJoinPairReceipts.route440 0),
    (EarlyJoinPairReceipts.route440 1),
    (EarlyJoinPairReceipts.route440 2),
    (EarlyJoinPairReceipts.route440 3),
    (EarlyJoinPairReceipts.route440 4),
    (EarlyJoinPairReceipts.route440 5),
    (EarlyJoinPairReceipts.route440 6),
    (EarlyJoinPairReceipts.route440 7),
    (EarlyJoinPairReceipts.route440 8),
    trivial⟩)
theorem case81: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes65
private theorem allAxes101:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route400 14),
    (EarlyJoinPairReceipts.route400 15),
    (EarlyJoinPairReceipts.route400 16),
    (EarlyJoinPairReceipts.route400 17),
    (EarlyJoinPairReceipts.route400 18),
    (EarlyJoinPairReceipts.route400 19),
    (EarlyJoinPairReceipts.route420 0),
    (EarlyJoinPairReceipts.route420 1),
    (EarlyJoinPairReceipts.route420 2),
    (EarlyJoinPairReceipts.route420 3),
    (EarlyJoinPairReceipts.route420 4),
    (EarlyJoinPairReceipts.route420 5),
    (EarlyJoinPairReceipts.route420 6),
    (EarlyJoinPairReceipts.route420 7),
    (EarlyJoinPairReceipts.route420 8),
    (EarlyJoinPairReceipts.route420 9),
    (EarlyJoinPairReceipts.route420 10),
    (EarlyJoinPairReceipts.route420 11),
    trivial⟩)
theorem case82: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes101
private theorem allAxes139:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,18,some 18⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinPairReceipts.route380 15),
    (EarlyJoinPairReceipts.route380 16),
    (EarlyJoinPairReceipts.route380 17),
    (EarlyJoinPairReceipts.route380 18),
    (EarlyJoinPairReceipts.route380 19),
    (EarlyJoinPairReceipts.route400 0),
    (EarlyJoinPairReceipts.route400 1),
    (EarlyJoinPairReceipts.route400 2),
    (EarlyJoinPairReceipts.route400 3),
    (EarlyJoinPairReceipts.route400 4),
    (EarlyJoinPairReceipts.route400 5),
    (EarlyJoinPairReceipts.route400 6),
    (EarlyJoinPairReceipts.route400 7),
    (EarlyJoinPairReceipts.route400 8),
    (EarlyJoinPairReceipts.route400 9),
    (EarlyJoinPairReceipts.route400 10),
    (EarlyJoinPairReceipts.route400 11),
    (EarlyJoinPairReceipts.route400 12),
    (EarlyJoinPairReceipts.route400 13),
    trivial⟩)
theorem case83: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ allAxes139
private theorem allAxes179:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route360 15),
    (EarlyJoinPairReceipts.route360 16),
    (EarlyJoinPairReceipts.route360 17),
    (EarlyJoinPairReceipts.route360 18),
    (EarlyJoinPairReceipts.route360 19),
    (EarlyJoinPairReceipts.route380 0),
    (EarlyJoinPairReceipts.route380 1),
    (EarlyJoinPairReceipts.route380 2),
    (EarlyJoinPairReceipts.route380 3),
    (EarlyJoinPairReceipts.route380 4),
    (EarlyJoinPairReceipts.route380 5),
    (EarlyJoinPairReceipts.route380 6),
    (EarlyJoinPairReceipts.route380 7),
    (EarlyJoinPairReceipts.route380 8),
    (EarlyJoinPairReceipts.route380 9),
    (EarlyJoinPairReceipts.route380 10),
    (EarlyJoinPairReceipts.route380 11),
    (EarlyJoinPairReceipts.route380 12),
    (EarlyJoinPairReceipts.route380 13),
    (EarlyJoinPairReceipts.route380 14),
    trivial⟩)
theorem case84: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes179
private theorem allAxes221:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,20,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route340 14),
    (EarlyJoinPairReceipts.route340 15),
    (EarlyJoinPairReceipts.route340 16),
    (EarlyJoinPairReceipts.route340 17),
    (EarlyJoinPairReceipts.route340 18),
    (EarlyJoinPairReceipts.route340 19),
    (EarlyJoinPairReceipts.route360 0),
    (EarlyJoinPairReceipts.route360 1),
    (EarlyJoinPairReceipts.route360 2),
    (EarlyJoinPairReceipts.route360 3),
    (EarlyJoinPairReceipts.route360 4),
    (EarlyJoinPairReceipts.route360 5),
    (EarlyJoinPairReceipts.route360 6),
    (EarlyJoinPairReceipts.route360 7),
    (EarlyJoinPairReceipts.route360 8),
    (EarlyJoinPairReceipts.route360 9),
    (EarlyJoinPairReceipts.route360 10),
    (EarlyJoinPairReceipts.route360 11),
    (EarlyJoinPairReceipts.route360 12),
    (EarlyJoinPairReceipts.route360 13),
    (EarlyJoinPairReceipts.route360 14),
    trivial⟩)
theorem case85: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ allAxes221
private theorem allAxes265:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,21,some 21⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinPairReceipts.route320 12),
    (EarlyJoinPairReceipts.route320 13),
    (EarlyJoinPairReceipts.route320 14),
    (EarlyJoinPairReceipts.route320 15),
    (EarlyJoinPairReceipts.route320 16),
    (EarlyJoinPairReceipts.route320 17),
    (EarlyJoinPairReceipts.route320 18),
    (EarlyJoinPairReceipts.route320 19),
    (EarlyJoinPairReceipts.route340 0),
    (EarlyJoinPairReceipts.route340 1),
    (EarlyJoinPairReceipts.route340 2),
    (EarlyJoinPairReceipts.route340 3),
    (EarlyJoinPairReceipts.route340 4),
    (EarlyJoinPairReceipts.route340 5),
    (EarlyJoinPairReceipts.route340 6),
    (EarlyJoinPairReceipts.route340 7),
    (EarlyJoinPairReceipts.route340 8),
    (EarlyJoinPairReceipts.route340 9),
    (EarlyJoinPairReceipts.route340 10),
    (EarlyJoinPairReceipts.route340 11),
    (EarlyJoinPairReceipts.route340 12),
    (EarlyJoinPairReceipts.route340 13),
    trivial⟩)
theorem case86: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,21,some 21⟩:=EarlyJoinPairRoute.start _ allAxes265
private theorem allAxes311:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨28,32,9,3,22,some 22⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinPairReceipts.route300 9),
    (EarlyJoinPairReceipts.route300 10),
    (EarlyJoinPairReceipts.route300 11),
    (EarlyJoinPairReceipts.route300 12),
    (EarlyJoinPairReceipts.route300 13),
    (EarlyJoinPairReceipts.route300 14),
    (EarlyJoinPairReceipts.route300 15),
    (EarlyJoinPairReceipts.route300 16),
    (EarlyJoinPairReceipts.route300 17),
    (EarlyJoinPairReceipts.route300 18),
    (EarlyJoinPairReceipts.route300 19),
    (EarlyJoinPairReceipts.route320 0),
    (EarlyJoinPairReceipts.route320 1),
    (EarlyJoinPairReceipts.route320 2),
    (EarlyJoinPairReceipts.route320 3),
    (EarlyJoinPairReceipts.route320 4),
    (EarlyJoinPairReceipts.route320 5),
    (EarlyJoinPairReceipts.route320 6),
    (EarlyJoinPairReceipts.route320 7),
    (EarlyJoinPairReceipts.route320 8),
    (EarlyJoinPairReceipts.route320 9),
    (EarlyJoinPairReceipts.route320 10),
    (EarlyJoinPairReceipts.route320 11),
    trivial⟩)
theorem case87: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,22,some 22⟩:=EarlyJoinPairRoute.start _ allAxes311
private def leaf312 := (EarlyJoinPairReceipts.route300 8)
theorem case88: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf312
private def leaf313 := (EarlyJoinPairReceipts.route300 7)
theorem case89: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,25,some 26⟩:=EarlyJoinPairRoute.start _ leaf313
end Research6969.EarlyJoinHardFit1At080
end Z6969Source2611

-- Source: Research6969.PairReceipts024
section Z6969Source2612
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows480 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,65,some 96,0,none,385979,[EarlyJoinMeasuredChoices.test1147],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,49,some 64,0,none,385979,[EarlyJoinMeasuredChoices.test1143],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,41,some 48,0,none,385979,[EarlyJoinMeasuredChoices.test1133],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,37,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1079],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,3,33,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,25,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,22,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test882],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid480 : EarlyJoinStockPairs.checked rows480 = true := by decide +kernel
theorem route480 (i : Fin 20) : (rows480.get i).Done :=
  EarlyJoinStockPairs.doneAt paid480 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2612

-- Source: Research6969.EarlyJoinHardFit1At090
section Z6969Source2613
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route300 6)
theorem case90: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,27,some 28⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route300 5)
theorem case91: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route300 4)
theorem case92: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route460 10)
theorem case93: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,4,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route460 9)
theorem case94: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,4,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route460 8)
theorem case95: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨28,32,9,4,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route460 11)
theorem case96: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,1,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route480 3)
theorem case97: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route480 2)
theorem case98: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route480 1)
theorem case99: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit1At090
end Z6969Source2613

-- Source: Research6969.PairReceipts031
section Z6969Source2614
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows620 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,15,some 15,9,some 9,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,10,some 10,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,11,some 11,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,12,some 12,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,4,33,some 40,0,none,514639,[EarlyJoinMeasuredChoices.test1298],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,4,29,some 32,0,none,514639,[EarlyJoinMeasuredChoices.test1285],[]⟩,0,markedWhole⟩,
  ⟨⟨33,40,9,4,21,some 24,0,none,514639,[EarlyJoinMeasuredChoices.test1270],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,4,17,some 20,0,none,514639,[EarlyJoinMeasuredChoices.test1268],[]⟩,0,surfaceWhole⟩,
  ⟨⟨33,40,9,4,13,some 16,0,none,514639,[EarlyJoinMeasuredChoices.test1256],[]⟩,0,surfaceWhole⟩,
  ⟨⟨41,49,9,1,65,some 96,0,none,128659,[EarlyJoinMeasuredChoices.test7],[]⟩,0,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨41,49,9,2,65,some 96,0,none,257319,[EarlyJoinMeasuredChoices.test86,EarlyJoinMeasuredChoices.test87],[]⟩,0,markedWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,0,some 0,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,1,some 1,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,2,some 2,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,0,separateWhole⟩]
private theorem paid620 : EarlyJoinStockPairs.checked rows620 = true := by decide +kernel
theorem route620 (i : Fin 20) : (rows620.get i).Done :=
  EarlyJoinStockPairs.doneAt paid620 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2614

-- Source: Research6969.EarlyJoinHardFit1At100
section Z6969Source2615
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route480 0)
theorem case100: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route460 19)
theorem case101: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route460 17)
private def leaf3 := (EarlyJoinPairReceipts.route460 18)
private def weight4 := EarlyJoinPairRoute.weight 302619 leaf2 leaf3
theorem case102: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight4
private def leaf5 := (EarlyJoinPairReceipts.route460 16)
theorem case103: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route460 15)
theorem case104: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route460 14)
theorem case105: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route460 13)
theorem case106: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route460 12)
theorem case107: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,2,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route620 9)
theorem case108: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route620 8)
theorem case109: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit1At100
end Z6969Source2615

-- Source: Research6969.PairReceipts025
section Z6969Source2616
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows500 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,21,some 21,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,21,some 21,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩]
private theorem paid500 : EarlyJoinStockPairs.checked rows500 = true := by decide +kernel
theorem route500 (i : Fin 20) : (rows500.get i).Done :=
  EarlyJoinStockPairs.doneAt paid500 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2616

-- Source: Research6969.PairReceipts026
section Z6969Source2617
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows520 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩]
private theorem paid520 : EarlyJoinStockPairs.checked rows520 = true := by decide +kernel
theorem route520 (i : Fin 20) : (rows520.get i).Done :=
  EarlyJoinStockPairs.doneAt paid520 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2617

-- Source: Research6969.PairReceipts027
section Z6969Source2618
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows540 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩]
private theorem paid540 : EarlyJoinStockPairs.checked rows540 = true := by decide +kernel
theorem route540 (i : Fin 20) : (rows540.get i).Done :=
  EarlyJoinStockPairs.doneAt paid540 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2618

-- Source: Research6969.PairReceipts028
section Z6969Source2619
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows560 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,13,some 13,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,14,some 14,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,15,some 15,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,16,some 16,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,17,some 17,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,18,some 18,18,some 18,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩]
private theorem paid560 : EarlyJoinStockPairs.checked rows560 = true := by decide +kernel
theorem route560 (i : Fin 20) : (rows560.get i).Done :=
  EarlyJoinStockPairs.doneAt paid560 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2619

-- Source: Research6969.PairReceipts029
section Z6969Source2620
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows580 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩]
private theorem paid580 : EarlyJoinStockPairs.checked rows580 = true := by decide +kernel
theorem route580 (i : Fin 20) : (rows580.get i).Done :=
  EarlyJoinStockPairs.doneAt paid580 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2620

-- Source: Research6969.PairReceipts030
section Z6969Source2621
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows600 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,0,some 0,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,1,some 1,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,2,some 2,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,3,some 3,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,4,some 4,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,5,some 5,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,6,some 6,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,7,some 7,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨33,40,9,3,15,some 15,8,some 8,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩]
private theorem paid600 : EarlyJoinStockPairs.checked rows600 = true := by decide +kernel
theorem route600 (i : Fin 20) : (rows600.get i).Done :=
  EarlyJoinStockPairs.doneAt paid600 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2621
