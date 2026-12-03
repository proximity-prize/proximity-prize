import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes20
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts041
section Z6969Source2636
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows820 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,21,some 21,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,0,surfaceWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩]
private theorem paid820 : EarlyJoinStockPairs.checked rows820 = true := by decide +kernel
theorem route820 (i : Fin 20) : (rows820.get i).Done :=
  EarlyJoinStockPairs.doneAt paid820 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2636

-- Source: Research6969.PairReceipts042
section Z6969Source2637
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows840 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩]
private theorem paid840 : EarlyJoinStockPairs.checked rows840 = true := by decide +kernel
theorem route840 (i : Fin 20) : (rows840.get i).Done :=
  EarlyJoinStockPairs.doneAt paid840 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2637

-- Source: Research6969.PairReceipts043
section Z6969Source2638
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows860 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test831],[]⟩,0,surfaceWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩]
private theorem paid860 : EarlyJoinStockPairs.checked rows860 = true := by decide +kernel
theorem route860 (i : Fin 20) : (rows860.get i).Done :=
  EarlyJoinStockPairs.doneAt paid860 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2638

-- Source: Research6969.EarlyJoinHardFit1At150
section Z6969Source2639
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At150
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route880 18)
theorem case150: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,15,some 15⟩:=EarlyJoinPairRoute.start _ leaf0
private theorem allAxes34:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,16,some 16⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinPairReceipts.route880 1),
    (EarlyJoinPairReceipts.route880 2),
    (EarlyJoinPairReceipts.route880 3),
    (EarlyJoinPairReceipts.route880 4),
    (EarlyJoinPairReceipts.route880 5),
    (EarlyJoinPairReceipts.route880 6),
    (EarlyJoinPairReceipts.route880 7),
    (EarlyJoinPairReceipts.route880 8),
    (EarlyJoinPairReceipts.route880 9),
    (EarlyJoinPairReceipts.route880 10),
    (EarlyJoinPairReceipts.route880 11),
    (EarlyJoinPairReceipts.route880 12),
    (EarlyJoinPairReceipts.route880 13),
    (EarlyJoinPairReceipts.route880 14),
    (EarlyJoinPairReceipts.route880 15),
    (EarlyJoinPairReceipts.route880 16),
    (EarlyJoinPairReceipts.route880 17),
    trivial⟩)
theorem case151: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,16,some 16⟩:=EarlyJoinPairRoute.start _ allAxes34
private theorem allAxes70:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route860 3),
    (EarlyJoinPairReceipts.route860 4),
    (EarlyJoinPairReceipts.route860 5),
    (EarlyJoinPairReceipts.route860 6),
    (EarlyJoinPairReceipts.route860 7),
    (EarlyJoinPairReceipts.route860 8),
    (EarlyJoinPairReceipts.route860 9),
    (EarlyJoinPairReceipts.route860 10),
    (EarlyJoinPairReceipts.route860 11),
    (EarlyJoinPairReceipts.route860 12),
    (EarlyJoinPairReceipts.route860 13),
    (EarlyJoinPairReceipts.route860 14),
    (EarlyJoinPairReceipts.route860 15),
    (EarlyJoinPairReceipts.route860 16),
    (EarlyJoinPairReceipts.route860 17),
    (EarlyJoinPairReceipts.route860 18),
    (EarlyJoinPairReceipts.route860 19),
    (EarlyJoinPairReceipts.route880 0),
    trivial⟩)
theorem case152: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes70
private def leaf71 := (EarlyJoinPairReceipts.route860 2)
theorem case153: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,18,some 18⟩:=EarlyJoinPairRoute.start _ leaf71
private theorem allAxes111:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route840 2),
    (EarlyJoinPairReceipts.route840 3),
    (EarlyJoinPairReceipts.route840 4),
    (EarlyJoinPairReceipts.route840 5),
    (EarlyJoinPairReceipts.route840 6),
    (EarlyJoinPairReceipts.route840 7),
    (EarlyJoinPairReceipts.route840 8),
    (EarlyJoinPairReceipts.route840 9),
    (EarlyJoinPairReceipts.route840 10),
    (EarlyJoinPairReceipts.route840 11),
    (EarlyJoinPairReceipts.route840 12),
    (EarlyJoinPairReceipts.route840 13),
    (EarlyJoinPairReceipts.route840 14),
    (EarlyJoinPairReceipts.route840 15),
    (EarlyJoinPairReceipts.route840 16),
    (EarlyJoinPairReceipts.route840 17),
    (EarlyJoinPairReceipts.route840 18),
    (EarlyJoinPairReceipts.route840 19),
    (EarlyJoinPairReceipts.route860 0),
    (EarlyJoinPairReceipts.route860 1),
    trivial⟩)
theorem case154: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes111
private theorem allAxes153:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,20,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route820 1),
    (EarlyJoinPairReceipts.route820 2),
    (EarlyJoinPairReceipts.route820 3),
    (EarlyJoinPairReceipts.route820 4),
    (EarlyJoinPairReceipts.route820 5),
    (EarlyJoinPairReceipts.route820 6),
    (EarlyJoinPairReceipts.route820 7),
    (EarlyJoinPairReceipts.route820 8),
    (EarlyJoinPairReceipts.route820 9),
    (EarlyJoinPairReceipts.route820 10),
    (EarlyJoinPairReceipts.route820 11),
    (EarlyJoinPairReceipts.route820 12),
    (EarlyJoinPairReceipts.route820 13),
    (EarlyJoinPairReceipts.route820 14),
    (EarlyJoinPairReceipts.route820 15),
    (EarlyJoinPairReceipts.route820 16),
    (EarlyJoinPairReceipts.route820 17),
    (EarlyJoinPairReceipts.route820 18),
    (EarlyJoinPairReceipts.route820 19),
    (EarlyJoinPairReceipts.route840 0),
    (EarlyJoinPairReceipts.route840 1),
    trivial⟩)
theorem case155: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,20,some 20⟩:=EarlyJoinPairRoute.start _ allAxes153
private def leaf154 := (EarlyJoinPairReceipts.route820 0)
theorem case156: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,21,some 21⟩:=EarlyJoinPairRoute.start _ leaf154
private def leaf155 := (EarlyJoinPairReceipts.route800 10)
theorem case157: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,22,some 22⟩:=EarlyJoinPairRoute.start _ leaf155
private def leaf156 := (EarlyJoinPairReceipts.route800 9)
theorem case158: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf156
private def leaf157 := (EarlyJoinPairReceipts.route800 8)
theorem case159: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,25,some 26⟩:=EarlyJoinPairRoute.start _ leaf157
end Research6969.EarlyJoinHardFit1At150
end Z6969Source2639

-- Source: Research6969.PairReceipts036
section Z6969Source2640
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows720 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,47,some 48,6,some 6,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,7,some 7,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,8,some 8,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,9,some 9,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,10,some 10,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,11,some 11,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1832]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,12,some 12,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,13,some 13,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,14,some 14,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,15,some 15,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,16,some 16,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,17,some 17,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,18,some 18,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,19,some 19,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,20,some 20,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,21,some 21,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,22,some 22,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,23,some 23,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1844]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,24,some 24,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1845]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,25,some 25,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩,0,markedAxisWhole⟩]
private theorem paid720 : EarlyJoinStockPairs.checked rows720 = true := by decide +kernel
theorem route720 (i : Fin 20) : (rows720.get i).Done :=
  EarlyJoinStockPairs.doneAt paid720 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2640

-- Source: Research6969.PairReceipts037
section Z6969Source2641
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows740 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,47,some 48,26,some 26,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1847]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,27,some 27,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1848]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,28,some 28,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,29,some 29,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,30,some 30,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,31,some 31,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1852]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,32,some 32,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1853]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,33,some 33,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1854]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,34,some 34,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,35,some 35,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,36,some 36,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,47,some 48,37,some 37,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩,0,markedAxisWhole⟩]
private theorem paid740 : EarlyJoinStockPairs.checked rows740 = true := by decide +kernel
theorem route740 (i : Fin 12) : (rows740.get i).Done :=
  EarlyJoinStockPairs.doneAt paid740 i

def cell752:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,38,some 38,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859]⟩
theorem check752:(cell752.cap (0:Fin 18)).grade<cell752.lowerGrade-cell752.off:=by decide +kernel
def cell753:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,39,some 39,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check753:(cell753.cap (0:Fin 18)).grade<cell753.lowerGrade-cell753.off:=by decide +kernel
def cell754:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,40,some 40,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check754:(cell754.cap (0:Fin 18)).grade<cell754.lowerGrade-cell754.off:=by decide +kernel
def cell755:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,41,some 41,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check755:(cell755.cap (0:Fin 18)).grade<cell755.lowerGrade-cell755.off:=by decide +kernel
def cell756:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,42,some 42,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check756:(cell756.cap (0:Fin 18)).grade<cell756.lowerGrade-cell756.off:=by decide +kernel
def cell757:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,43,some 43,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check757:(cell757.cap (0:Fin 18)).grade<cell757.lowerGrade-cell757.off:=by decide +kernel
def cell758:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,44,some 44,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check758:(cell758.cap (0:Fin 18)).grade<cell758.lowerGrade-cell758.off:=by decide +kernel
def cell759:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,45,some 45,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check759:(cell759.cap (0:Fin 18)).grade<cell759.lowerGrade-cell759.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2641

-- Source: Research6969.PairReceipts038
section Z6969Source2642
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell760:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,46,some 46,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check760:(cell760.cap (0:Fin 18)).grade<cell760.lowerGrade-cell760.off:=by decide +kernel
def cell761:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,47,some 47,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check761:(cell761.cap (0:Fin 18)).grade<cell761.lowerGrade-cell761.off:=by decide +kernel
def cell762:EarlyJoinPairCell.Row:=⟨41,49,9,3,47,some 48,48,some 48,385979,[EarlyJoinMeasuredChoices.test1141],[EarlyJoinAxisChoices.test1859,EarlyJoinAxisChoices.test1860]⟩
theorem check762:(cell762.cap (0:Fin 18)).grade<cell762.lowerGrade-cell762.off:=by decide +kernel
private def rows763 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 46,0,some 0,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1821]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,1,some 1,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1822]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,2,some 2,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1823]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,3,some 3,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1824]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,4,some 4,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1825]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,5,some 5,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1826]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,6,some 6,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1827]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,7,some 7,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1828]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,8,some 8,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1829]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,9,some 9,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1830]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,10,some 10,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1831]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,11,some 11,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1832]⟩,0,separateWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,12,some 12,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1833]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,13,some 13,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1834]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,14,some 14,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1835]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,15,some 15,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1836]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,16,some 16,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1837]⟩,0,markedAxisWhole⟩]
private theorem paid763 : EarlyJoinStockPairs.checked rows763 = true := by decide +kernel
theorem route763 (i : Fin 17) : (rows763.get i).Done :=
  EarlyJoinStockPairs.doneAt paid763 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2642

-- Source: Research6969.PairReceipts039
section Z6969Source2643
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows780 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,45,some 46,17,some 17,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1838]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,18,some 18,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1839]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,19,some 19,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1840]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,20,some 20,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1841]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,21,some 21,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1842]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,22,some 22,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1843]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,23,some 23,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1844]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,24,some 24,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1845]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,25,some 25,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,26,some 26,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1847]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,27,some 27,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,28,some 28,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,29,some 29,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,30,some 30,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,31,some 31,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1852]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,32,some 32,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1853]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,33,some 33,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,34,some 34,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,35,some 35,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩,0,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,45,some 46,36,some 36,385979,[EarlyJoinMeasuredChoices.test1139],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩,0,markedAxisWhole⟩]
private theorem paid780 : EarlyJoinStockPairs.checked rows780 = true := by decide +kernel
theorem route780 (i : Fin 20) : (rows780.get i).Done :=
  EarlyJoinStockPairs.doneAt paid780 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2643

-- Source: Research6969.EarlyJoinHardFit1At160
section Z6969Source2644
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At160
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route800 7)
theorem case160: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,27,some 28⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route800 6)
theorem case161: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,29,some 30⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route800 5)
theorem case162: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,31,some 32⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route800 4)
theorem case163: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route800 3)
theorem case164: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,37,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route800 2)
theorem case165: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,41,some 42⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route800 1)
theorem case166: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,43,some 44⟩:=EarlyJoinPairRoute.start _ leaf6
private theorem allAxes100:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,45,some 46⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 46 ⟨
    (EarlyJoinPairReceipts.route763 0),
    (EarlyJoinPairReceipts.route763 1),
    (EarlyJoinPairReceipts.route763 2),
    (EarlyJoinPairReceipts.route763 3),
    (EarlyJoinPairReceipts.route763 4),
    (EarlyJoinPairReceipts.route763 5),
    (EarlyJoinPairReceipts.route763 6),
    (EarlyJoinPairReceipts.route763 7),
    (EarlyJoinPairReceipts.route763 8),
    (EarlyJoinPairReceipts.route763 9),
    (EarlyJoinPairReceipts.route763 10),
    (EarlyJoinPairReceipts.route763 11),
    (EarlyJoinPairReceipts.route763 12),
    (EarlyJoinPairReceipts.route763 13),
    (EarlyJoinPairReceipts.route763 14),
    (EarlyJoinPairReceipts.route763 15),
    (EarlyJoinPairReceipts.route763 16),
    (EarlyJoinPairReceipts.route780 0),
    (EarlyJoinPairReceipts.route780 1),
    (EarlyJoinPairReceipts.route780 2),
    (EarlyJoinPairReceipts.route780 3),
    (EarlyJoinPairReceipts.route780 4),
    (EarlyJoinPairReceipts.route780 5),
    (EarlyJoinPairReceipts.route780 6),
    (EarlyJoinPairReceipts.route780 7),
    (EarlyJoinPairReceipts.route780 8),
    (EarlyJoinPairReceipts.route780 9),
    (EarlyJoinPairReceipts.route780 10),
    (EarlyJoinPairReceipts.route780 11),
    (EarlyJoinPairReceipts.route780 12),
    (EarlyJoinPairReceipts.route780 13),
    (EarlyJoinPairReceipts.route780 14),
    (EarlyJoinPairReceipts.route780 15),
    (EarlyJoinPairReceipts.route780 16),
    (EarlyJoinPairReceipts.route780 17),
    (EarlyJoinPairReceipts.route780 18),
    (EarlyJoinPairReceipts.route780 19),
    (EarlyJoinPairReceipts.route800 0),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell801 EarlyJoinPairReceipts.check801 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell802 EarlyJoinPairReceipts.check802 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell803 EarlyJoinPairReceipts.check803 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell804 EarlyJoinPairReceipts.check804 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell805 EarlyJoinPairReceipts.check805 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell806 EarlyJoinPairReceipts.check806 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell807 EarlyJoinPairReceipts.check807 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell808 EarlyJoinPairReceipts.check808 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell809 EarlyJoinPairReceipts.check809 (none),
    trivial⟩)
theorem case167: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,45,some 46⟩:=EarlyJoinPairRoute.start _ allAxes100
private theorem allAxes198:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,47,some 48⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 48 ⟨
    (EarlyJoinPairReceipts.route702 12),
    (EarlyJoinPairReceipts.route702 13),
    (EarlyJoinPairReceipts.route702 14),
    (EarlyJoinPairReceipts.route702 15),
    (EarlyJoinPairReceipts.route702 16),
    (EarlyJoinPairReceipts.route702 17),
    (EarlyJoinPairReceipts.route720 0),
    (EarlyJoinPairReceipts.route720 1),
    (EarlyJoinPairReceipts.route720 2),
    (EarlyJoinPairReceipts.route720 3),
    (EarlyJoinPairReceipts.route720 4),
    (EarlyJoinPairReceipts.route720 5),
    (EarlyJoinPairReceipts.route720 6),
    (EarlyJoinPairReceipts.route720 7),
    (EarlyJoinPairReceipts.route720 8),
    (EarlyJoinPairReceipts.route720 9),
    (EarlyJoinPairReceipts.route720 10),
    (EarlyJoinPairReceipts.route720 11),
    (EarlyJoinPairReceipts.route720 12),
    (EarlyJoinPairReceipts.route720 13),
    (EarlyJoinPairReceipts.route720 14),
    (EarlyJoinPairReceipts.route720 15),
    (EarlyJoinPairReceipts.route720 16),
    (EarlyJoinPairReceipts.route720 17),
    (EarlyJoinPairReceipts.route720 18),
    (EarlyJoinPairReceipts.route720 19),
    (EarlyJoinPairReceipts.route740 0),
    (EarlyJoinPairReceipts.route740 1),
    (EarlyJoinPairReceipts.route740 2),
    (EarlyJoinPairReceipts.route740 3),
    (EarlyJoinPairReceipts.route740 4),
    (EarlyJoinPairReceipts.route740 5),
    (EarlyJoinPairReceipts.route740 6),
    (EarlyJoinPairReceipts.route740 7),
    (EarlyJoinPairReceipts.route740 8),
    (EarlyJoinPairReceipts.route740 9),
    (EarlyJoinPairReceipts.route740 10),
    (EarlyJoinPairReceipts.route740 11),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell752 EarlyJoinPairReceipts.check752 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell753 EarlyJoinPairReceipts.check753 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell754 EarlyJoinPairReceipts.check754 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell755 EarlyJoinPairReceipts.check755 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell756 EarlyJoinPairReceipts.check756 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell757 EarlyJoinPairReceipts.check757 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell758 EarlyJoinPairReceipts.check758 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell759 EarlyJoinPairReceipts.check759 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell760 EarlyJoinPairReceipts.check760 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell761 EarlyJoinPairReceipts.check761 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell762 EarlyJoinPairReceipts.check762 (none),
    trivial⟩)
theorem case168: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,47,some 48⟩:=EarlyJoinPairRoute.start _ allAxes198
private theorem leaf199:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,49,some 56⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5168 EarlyJoinPairReceipts.check5168 (by decide) (none)
theorem case169: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,49,some 56⟩:=EarlyJoinPairRoute.start _ leaf199
end Research6969.EarlyJoinHardFit1At160
end Z6969Source2644

-- Source: Research6969.PairReceipts046
section Z6969Source2645
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows920 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,4,some 8,0,none,257319,[],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,39,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1105],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,37,some 38,0,none,385979,[EarlyJoinMeasuredChoices.test1079],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,33,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,31,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test1005],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,29,some 30,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,25,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test882],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,21,some 21,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,20,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test856],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,19,some 19,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,18,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test831],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,17,some 17,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,16,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test807],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,15,some 15,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,0,surfaceWhole⟩,
  ⟨⟨50,63,10,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,0,surfaceWhole⟩]
private theorem paid920 : EarlyJoinStockPairs.checked rows920 = true := by decide +kernel
theorem route920 (i : Fin 20) : (rows920.get i).Done :=
  EarlyJoinStockPairs.doneAt paid920 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2645

-- Source: Research6969.EarlyJoinHardFit1At170
section Z6969Source2646
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At170
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem leaf0:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,57,some 64⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5167 EarlyJoinPairReceipts.check5167 (by decide) (none)
theorem case170: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,57,some 64⟩:=EarlyJoinPairRoute.start _ leaf0
private theorem leaf1:EarlyJoinPairRoute.Done (0:Fin 18) ⟨⟨41,49,9,3,65,some 96⟩,0,none,385979,none⟩:=EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell5166 EarlyJoinPairReceipts.check5166 (by decide) (none)
theorem case171: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨41,49,9,3,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route900 3)
theorem case172: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,1,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route900 2)
theorem case173: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,1,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route920 0)
theorem case174: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route900 19)
theorem case175: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route900 18)
theorem case176: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route900 17)
theorem case177: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route900 16)
theorem case178: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route900 14)
private def leaf10 := (EarlyJoinPairReceipts.route900 15)
private def weight11 := EarlyJoinPairRoute.weight 302619 leaf9 leaf10
theorem case179: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight11
end Research6969.EarlyJoinHardFit1At170
end Z6969Source2646

-- Source: Research6969.EarlyJoinHardFit1At180
section Z6969Source2647
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit1At180
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route900 13)
theorem case180: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route900 12)
theorem case181: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route900 11)
theorem case182: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route900 10)
theorem case183: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,49,some 52⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route900 9)
theorem case184: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,53,some 56⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route900 8)
theorem case185: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,57,some 57⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route900 6)
private def leaf7 := (EarlyJoinPairReceipts.route900 7)
private def weight8 := EarlyJoinPairRoute.weight 283522 leaf6 leaf7
theorem case186: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,58,some 58⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route900 5)
theorem case187: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,59,some 60⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route900 4)
theorem case188: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,2,61,some 64⟩:=EarlyJoinPairRoute.start _ leaf10
private def leaf11 := (EarlyJoinPairReceipts.route920 19)
theorem case189: EarlyJoinNormalRoute.Done (0:Fin 18) ⟨50,63,10,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf11
end Research6969.EarlyJoinHardFit1At180
end Z6969Source2647
