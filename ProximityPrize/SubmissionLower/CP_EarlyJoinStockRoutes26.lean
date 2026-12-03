import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes25
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts086
section Z6969Source2696
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1720 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨33,40,9,4,25,some 28,0,none,514639,[EarlyJoinMeasuredChoices.test1272],[]⟩,1,surfaceIntersection⟩,
  ⟨⟨33,40,9,4,21,some 24,0,none,514639,[EarlyJoinMeasuredChoices.test1270],[]⟩,1,surfaceIntersection⟩,
  ⟨⟨33,40,9,4,17,some 20,0,none,514639,[EarlyJoinMeasuredChoices.test1268],[]⟩,1,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,65,some 96,0,none,257319,[EarlyJoinMeasuredChoices.test86,EarlyJoinMeasuredChoices.test87],[]⟩,1,markedWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,0,some 0,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,1,some 1,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,2,some 2,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,3,some 3,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,4,some 4,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,5,some 5,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,6,some 6,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,7,some 7,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,8,some 8,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,9,some 9,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,10,some 10,257319,[EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,11,some 11,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1774]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,12,some 12,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1775]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,13,some 13,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1776]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,14,some 14,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1777]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,15,some 15,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1778]⟩,1,markedAxisWhole⟩]
private theorem paid1720 : EarlyJoinStockPairs.checked rows1720 = true := by decide +kernel
theorem route1720 (i : Fin 20) : (rows1720.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1720 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2696

-- Source: Research6969.PairReceipts092
section Z6969Source2697
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell1840:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,51,some 51,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check1840:(cell1840.cap (1:Fin 18)).grade<cell1840.lowerGrade-cell1840.off:=by decide +kernel
def cell1841:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,52,some 52,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check1841:(cell1841.cap (1:Fin 18)).grade<cell1841.lowerGrade-cell1841.off:=by decide +kernel
def cell1842:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,53,some 53,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check1842:(cell1842.cap (1:Fin 18)).grade<cell1842.lowerGrade-cell1842.off:=by decide +kernel
def cell1843:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,54,some 54,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check1843:(cell1843.cap (1:Fin 18)).grade<cell1843.lowerGrade-cell1843.off:=by decide +kernel
def cell1844:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,55,some 55,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check1844:(cell1844.cap (1:Fin 18)).grade<cell1844.lowerGrade-cell1844.off:=by decide +kernel
def cell1845:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,56,some 56,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819]⟩
theorem check1845:(cell1845.cap (1:Fin 18)).grade<cell1845.lowerGrade-cell1845.off:=by decide +kernel
private def rows1846 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,1,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,4,some 8,0,none,257319,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,39,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1105],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,37,some 38,0,none,385979,[EarlyJoinMeasuredChoices.test1079],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,35,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1055],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,33,some 34,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,1,surfaceWhole⟩]
private theorem paid1846 : EarlyJoinStockPairs.checked rows1846 = true := by decide +kernel
theorem route1846 (i : Fin 14) : (rows1846.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1846 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2697

-- Source: Research6969.EarlyJoinHardFit2At090
section Z6969Source2698
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1520 17)
theorem case90: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1520 16)
theorem case91: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route1720 2)
theorem case92: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route1720 1)
theorem case93: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route1720 0)
theorem case94: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1700 19)
theorem case95: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1846 9)
theorem case96: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route1846 8)
theorem case97: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route1846 7)
theorem case98: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route1846 6)
theorem case99: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit2At090
end Z6969Source2698

-- Source: Research6969.PairReceipts087
section Z6969Source2699
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1740 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,57,some 64,16,some 16,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1779]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,17,some 17,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1780]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,18,some 18,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1781]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,19,some 19,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1782]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,20,some 20,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1783]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,21,some 21,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,22,some 22,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1785]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,23,some 23,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1786]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,24,some 24,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1787]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,25,some 25,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,26,some 26,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,27,some 27,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,28,some 28,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1791]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,29,some 29,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,30,some 30,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,31,some 31,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩,1,markedAxisWhole⟩]
private theorem paid1740 : EarlyJoinStockPairs.checked rows1740 = true := by decide +kernel
theorem route1740 (i : Fin 16) : (rows1740.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1740 i

def cell1756:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,32,some 32,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795]⟩
theorem check1756:(cell1756.cap (1:Fin 18)).grade<cell1756.lowerGrade-cell1756.off:=by decide +kernel
def cell1757:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,33,some 33,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check1757:(cell1757.cap (1:Fin 18)).grade<cell1757.lowerGrade-cell1757.off:=by decide +kernel
def cell1758:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,34,some 34,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check1758:(cell1758.cap (1:Fin 18)).grade<cell1758.lowerGrade-cell1758.off:=by decide +kernel
def cell1759:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,35,some 35,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798]⟩
theorem check1759:(cell1759.cap (1:Fin 18)).grade<cell1759.lowerGrade-cell1759.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2699

-- Source: Research6969.PairReceipts088
section Z6969Source2700
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell1760:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,36,some 36,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check1760:(cell1760.cap (1:Fin 18)).grade<cell1760.lowerGrade-cell1760.off:=by decide +kernel
def cell1761:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,37,some 37,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check1761:(cell1761.cap (1:Fin 18)).grade<cell1761.lowerGrade-cell1761.off:=by decide +kernel
def cell1762:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,38,some 38,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check1762:(cell1762.cap (1:Fin 18)).grade<cell1762.lowerGrade-cell1762.off:=by decide +kernel
def cell1763:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,39,some 39,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802]⟩
theorem check1763:(cell1763.cap (1:Fin 18)).grade<cell1763.lowerGrade-cell1763.off:=by decide +kernel
def cell1764:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,40,some 40,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check1764:(cell1764.cap (1:Fin 18)).grade<cell1764.lowerGrade-cell1764.off:=by decide +kernel
def cell1765:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,41,some 41,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check1765:(cell1765.cap (1:Fin 18)).grade<cell1765.lowerGrade-cell1765.off:=by decide +kernel
def cell1766:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,42,some 42,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check1766:(cell1766.cap (1:Fin 18)).grade<cell1766.lowerGrade-cell1766.off:=by decide +kernel
def cell1767:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,43,some 43,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check1767:(cell1767.cap (1:Fin 18)).grade<cell1767.lowerGrade-cell1767.off:=by decide +kernel
def cell1768:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,44,some 44,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check1768:(cell1768.cap (1:Fin 18)).grade<cell1768.lowerGrade-cell1768.off:=by decide +kernel
def cell1769:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,45,some 45,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check1769:(cell1769.cap (1:Fin 18)).grade<cell1769.lowerGrade-cell1769.off:=by decide +kernel
def cell1770:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,46,some 46,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check1770:(cell1770.cap (1:Fin 18)).grade<cell1770.lowerGrade-cell1770.off:=by decide +kernel
def cell1771:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,47,some 47,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check1771:(cell1771.cap (1:Fin 18)).grade<cell1771.lowerGrade-cell1771.off:=by decide +kernel
def cell1772:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,48,some 48,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check1772:(cell1772.cap (1:Fin 18)).grade<cell1772.lowerGrade-cell1772.off:=by decide +kernel
def cell1773:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,49,some 49,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1812]⟩
theorem check1773:(cell1773.cap (1:Fin 18)).grade<cell1773.lowerGrade-cell1773.off:=by decide +kernel
def cell1774:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,50,some 50,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813]⟩
theorem check1774:(cell1774.cap (1:Fin 18)).grade<cell1774.lowerGrade-cell1774.off:=by decide +kernel
def cell1775:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,51,some 51,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check1775:(cell1775.cap (1:Fin 18)).grade<cell1775.lowerGrade-cell1775.off:=by decide +kernel
def cell1776:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,52,some 52,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check1776:(cell1776.cap (1:Fin 18)).grade<cell1776.lowerGrade-cell1776.off:=by decide +kernel
def cell1777:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,53,some 53,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check1777:(cell1777.cap (1:Fin 18)).grade<cell1777.lowerGrade-cell1777.off:=by decide +kernel
def cell1778:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,54,some 54,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check1778:(cell1778.cap (1:Fin 18)).grade<cell1778.lowerGrade-cell1778.off:=by decide +kernel
def cell1779:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,55,some 55,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check1779:(cell1779.cap (1:Fin 18)).grade<cell1779.lowerGrade-cell1779.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2700

-- Source: Research6969.PairReceipts089
section Z6969Source2701
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell1780:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,56,some 56,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819]⟩
theorem check1780:(cell1780.cap (1:Fin 18)).grade<cell1780.lowerGrade-cell1780.off:=by decide +kernel
def cell1781:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,57,some 57,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1781:(cell1781.cap (1:Fin 18)).grade<cell1781.lowerGrade-cell1781.off:=by decide +kernel
def cell1782:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,58,some 58,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1782:(cell1782.cap (1:Fin 18)).grade<cell1782.lowerGrade-cell1782.off:=by decide +kernel
def cell1783:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,59,some 59,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1783:(cell1783.cap (1:Fin 18)).grade<cell1783.lowerGrade-cell1783.off:=by decide +kernel
def cell1784:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,60,some 60,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1784:(cell1784.cap (1:Fin 18)).grade<cell1784.lowerGrade-cell1784.off:=by decide +kernel
def cell1785:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,61,some 61,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1785:(cell1785.cap (1:Fin 18)).grade<cell1785.lowerGrade-cell1785.off:=by decide +kernel
def cell1786:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,62,some 62,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1786:(cell1786.cap (1:Fin 18)).grade<cell1786.lowerGrade-cell1786.off:=by decide +kernel
def cell1787:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,63,some 63,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1787:(cell1787.cap (1:Fin 18)).grade<cell1787.lowerGrade-cell1787.off:=by decide +kernel
def cell1788:EarlyJoinPairCell.Row:=⟨41,49,9,2,57,some 64,64,some 64,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check1788:(cell1788.cap (1:Fin 18)).grade<cell1788.lowerGrade-cell1788.off:=by decide +kernel
private def rows1789 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 56,0,some 0,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,1,some 1,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,2,some 2,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,3,some 3,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,4,some 4,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,5,some 5,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,6,some 6,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,7,some 7,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,8,some 8,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,9,some 9,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,10,some 10,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,1,separateWhole⟩]
private theorem paid1789 : EarlyJoinStockPairs.checked rows1789 = true := by decide +kernel
theorem route1789 (i : Fin 11) : (rows1789.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1789 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2701

-- Source: Research6969.PairReceipts090
section Z6969Source2702
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1800 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 56,11,some 11,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1774]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,12,some 12,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1775]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,13,some 13,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1776]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,14,some 14,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1777]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,15,some 15,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1778]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,16,some 16,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1779]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,17,some 17,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1780]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,18,some 18,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1781]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,19,some 19,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1782]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,20,some 20,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1783]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,21,some 21,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,22,some 22,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1785]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,23,some 23,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1786]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,24,some 24,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1787]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,25,some 25,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,26,some 26,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,27,some 27,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,28,some 28,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,29,some 29,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,30,some 30,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩,1,markedAxisWhole⟩]
private theorem paid1800 : EarlyJoinStockPairs.checked rows1800 = true := by decide +kernel
theorem route1800 (i : Fin 20) : (rows1800.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1800 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2702

-- Source: Research6969.PairReceipts091
section Z6969Source2703
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1820 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 56,31,some 31,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩,1,markedAxisWhole⟩]
private theorem paid1820 : EarlyJoinStockPairs.checked rows1820 = true := by decide +kernel
theorem route1820 (i : Fin 1) : (rows1820.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1820 i
def cell1821:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,32,some 32,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795]⟩
theorem check1821:(cell1821.cap (1:Fin 18)).grade<cell1821.lowerGrade-cell1821.off:=by decide +kernel
def cell1822:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,33,some 33,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check1822:(cell1822.cap (1:Fin 18)).grade<cell1822.lowerGrade-cell1822.off:=by decide +kernel
def cell1823:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,34,some 34,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check1823:(cell1823.cap (1:Fin 18)).grade<cell1823.lowerGrade-cell1823.off:=by decide +kernel
def cell1824:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,35,some 35,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798]⟩
theorem check1824:(cell1824.cap (1:Fin 18)).grade<cell1824.lowerGrade-cell1824.off:=by decide +kernel
def cell1825:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,36,some 36,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check1825:(cell1825.cap (1:Fin 18)).grade<cell1825.lowerGrade-cell1825.off:=by decide +kernel
def cell1826:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,37,some 37,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check1826:(cell1826.cap (1:Fin 18)).grade<cell1826.lowerGrade-cell1826.off:=by decide +kernel
def cell1827:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,38,some 38,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check1827:(cell1827.cap (1:Fin 18)).grade<cell1827.lowerGrade-cell1827.off:=by decide +kernel
def cell1828:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,39,some 39,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802]⟩
theorem check1828:(cell1828.cap (1:Fin 18)).grade<cell1828.lowerGrade-cell1828.off:=by decide +kernel
def cell1829:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,40,some 40,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check1829:(cell1829.cap (1:Fin 18)).grade<cell1829.lowerGrade-cell1829.off:=by decide +kernel
def cell1830:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,41,some 41,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check1830:(cell1830.cap (1:Fin 18)).grade<cell1830.lowerGrade-cell1830.off:=by decide +kernel
def cell1831:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,42,some 42,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check1831:(cell1831.cap (1:Fin 18)).grade<cell1831.lowerGrade-cell1831.off:=by decide +kernel
def cell1832:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,43,some 43,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check1832:(cell1832.cap (1:Fin 18)).grade<cell1832.lowerGrade-cell1832.off:=by decide +kernel
def cell1833:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,44,some 44,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check1833:(cell1833.cap (1:Fin 18)).grade<cell1833.lowerGrade-cell1833.off:=by decide +kernel
def cell1834:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,45,some 45,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check1834:(cell1834.cap (1:Fin 18)).grade<cell1834.lowerGrade-cell1834.off:=by decide +kernel
def cell1835:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,46,some 46,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check1835:(cell1835.cap (1:Fin 18)).grade<cell1835.lowerGrade-cell1835.off:=by decide +kernel
def cell1836:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,47,some 47,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check1836:(cell1836.cap (1:Fin 18)).grade<cell1836.lowerGrade-cell1836.off:=by decide +kernel
def cell1837:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,48,some 48,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check1837:(cell1837.cap (1:Fin 18)).grade<cell1837.lowerGrade-cell1837.off:=by decide +kernel
def cell1838:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,49,some 49,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1812]⟩
theorem check1838:(cell1838.cap (1:Fin 18)).grade<cell1838.lowerGrade-cell1838.off:=by decide +kernel
def cell1839:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 56,50,some 50,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813]⟩
theorem check1839:(cell1839.cap (1:Fin 18)).grade<cell1839.lowerGrade-cell1839.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2703

-- Source: Research6969.PairReceipts101
section Z6969Source2704
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2020 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,15,some 15,13,some 13,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,14,some 14,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,15,some 15,385979,[EarlyJoinMeasuredChoices.test797],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,14,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test785],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,13,some 13,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,61,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test82,EarlyJoinMeasuredChoices.test85],[]⟩,1,markedWhole⟩,
  ⟨⟨50,63,10,2,59,some 60,0,none,257319,[EarlyJoinMeasuredChoices.test82],[]⟩,1,markedWhole⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test81],[]⟩,1,⟨(.node 8034544079127859),.intersection,.impossible,283522⟩⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,283522,[EarlyJoinMeasuredChoices.test106,EarlyJoinMeasuredChoices.test107],[]⟩,1,markedWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,1,separateWhole⟩]
private theorem paid2020 : EarlyJoinStockPairs.checked rows2020 = true := by decide +kernel
theorem route2020 (i : Fin 20) : (rows2020.get i).Done :=
  EarlyJoinStockPairs.doneAt paid2020 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2704

-- Source: Research6969.EarlyJoinHardFit2At100
section Z6969Source2705
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit2At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route1846 5)
theorem case100: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route1846 3)
private def leaf2 := (EarlyJoinPairReceipts.route1846 4)
private def weight3 := EarlyJoinPairRoute.weight 302619 leaf1 leaf2
theorem case101: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight3
private def leaf4 := (EarlyJoinPairReceipts.route1846 2)
theorem case102: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route1846 1)
theorem case103: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route1846 0)
theorem case104: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf6
private theorem allAxes120:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,2,49,some 56⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 56 ⟨
    (EarlyJoinPairReceipts.route1789 0),
    (EarlyJoinPairReceipts.route1789 1),
    (EarlyJoinPairReceipts.route1789 2),
    (EarlyJoinPairReceipts.route1789 3),
    (EarlyJoinPairReceipts.route1789 4),
    (EarlyJoinPairReceipts.route1789 5),
    (EarlyJoinPairReceipts.route1789 6),
    (EarlyJoinPairReceipts.route1789 7),
    (EarlyJoinPairReceipts.route1789 8),
    (EarlyJoinPairReceipts.route1789 9),
    (EarlyJoinPairReceipts.route1789 10),
    (EarlyJoinPairReceipts.route1800 0),
    (EarlyJoinPairReceipts.route1800 1),
    (EarlyJoinPairReceipts.route1800 2),
    (EarlyJoinPairReceipts.route1800 3),
    (EarlyJoinPairReceipts.route1800 4),
    (EarlyJoinPairReceipts.route1800 5),
    (EarlyJoinPairReceipts.route1800 6),
    (EarlyJoinPairReceipts.route1800 7),
    (EarlyJoinPairReceipts.route1800 8),
    (EarlyJoinPairReceipts.route1800 9),
    (EarlyJoinPairReceipts.route1800 10),
    (EarlyJoinPairReceipts.route1800 11),
    (EarlyJoinPairReceipts.route1800 12),
    (EarlyJoinPairReceipts.route1800 13),
    (EarlyJoinPairReceipts.route1800 14),
    (EarlyJoinPairReceipts.route1800 15),
    (EarlyJoinPairReceipts.route1800 16),
    (EarlyJoinPairReceipts.route1800 17),
    (EarlyJoinPairReceipts.route1800 18),
    (EarlyJoinPairReceipts.route1800 19),
    (EarlyJoinPairReceipts.route1820 0),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1821 EarlyJoinPairReceipts.check1821 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1822 EarlyJoinPairReceipts.check1822 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1823 EarlyJoinPairReceipts.check1823 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1824 EarlyJoinPairReceipts.check1824 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1825 EarlyJoinPairReceipts.check1825 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1826 EarlyJoinPairReceipts.check1826 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1827 EarlyJoinPairReceipts.check1827 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1828 EarlyJoinPairReceipts.check1828 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1829 EarlyJoinPairReceipts.check1829 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1830 EarlyJoinPairReceipts.check1830 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1831 EarlyJoinPairReceipts.check1831 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1832 EarlyJoinPairReceipts.check1832 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1833 EarlyJoinPairReceipts.check1833 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1834 EarlyJoinPairReceipts.check1834 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1835 EarlyJoinPairReceipts.check1835 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1836 EarlyJoinPairReceipts.check1836 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1837 EarlyJoinPairReceipts.check1837 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1838 EarlyJoinPairReceipts.check1838 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1839 EarlyJoinPairReceipts.check1839 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1840 EarlyJoinPairReceipts.check1840 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1841 EarlyJoinPairReceipts.check1841 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1842 EarlyJoinPairReceipts.check1842 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1843 EarlyJoinPairReceipts.check1843 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1844 EarlyJoinPairReceipts.check1844 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1845 EarlyJoinPairReceipts.check1845 (none),
    trivial⟩)
theorem case105: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,49,some 56⟩:=EarlyJoinPairRoute.start _ allAxes120
private theorem allAxes250:EarlyJoinPairRoute.Done (1:Fin 18) ⟨⟨41,49,9,2,57,some 64⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinPairReceipts.route1720 4),
    (EarlyJoinPairReceipts.route1720 5),
    (EarlyJoinPairReceipts.route1720 6),
    (EarlyJoinPairReceipts.route1720 7),
    (EarlyJoinPairReceipts.route1720 8),
    (EarlyJoinPairReceipts.route1720 9),
    (EarlyJoinPairReceipts.route1720 10),
    (EarlyJoinPairReceipts.route1720 11),
    (EarlyJoinPairReceipts.route1720 12),
    (EarlyJoinPairReceipts.route1720 13),
    (EarlyJoinPairReceipts.route1720 14),
    (EarlyJoinPairReceipts.route1720 15),
    (EarlyJoinPairReceipts.route1720 16),
    (EarlyJoinPairReceipts.route1720 17),
    (EarlyJoinPairReceipts.route1720 18),
    (EarlyJoinPairReceipts.route1720 19),
    (EarlyJoinPairReceipts.route1740 0),
    (EarlyJoinPairReceipts.route1740 1),
    (EarlyJoinPairReceipts.route1740 2),
    (EarlyJoinPairReceipts.route1740 3),
    (EarlyJoinPairReceipts.route1740 4),
    (EarlyJoinPairReceipts.route1740 5),
    (EarlyJoinPairReceipts.route1740 6),
    (EarlyJoinPairReceipts.route1740 7),
    (EarlyJoinPairReceipts.route1740 8),
    (EarlyJoinPairReceipts.route1740 9),
    (EarlyJoinPairReceipts.route1740 10),
    (EarlyJoinPairReceipts.route1740 11),
    (EarlyJoinPairReceipts.route1740 12),
    (EarlyJoinPairReceipts.route1740 13),
    (EarlyJoinPairReceipts.route1740 14),
    (EarlyJoinPairReceipts.route1740 15),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1756 EarlyJoinPairReceipts.check1756 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1757 EarlyJoinPairReceipts.check1757 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1758 EarlyJoinPairReceipts.check1758 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1759 EarlyJoinPairReceipts.check1759 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1760 EarlyJoinPairReceipts.check1760 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1761 EarlyJoinPairReceipts.check1761 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1762 EarlyJoinPairReceipts.check1762 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1763 EarlyJoinPairReceipts.check1763 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1764 EarlyJoinPairReceipts.check1764 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1765 EarlyJoinPairReceipts.check1765 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1766 EarlyJoinPairReceipts.check1766 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1767 EarlyJoinPairReceipts.check1767 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1768 EarlyJoinPairReceipts.check1768 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1769 EarlyJoinPairReceipts.check1769 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1770 EarlyJoinPairReceipts.check1770 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1771 EarlyJoinPairReceipts.check1771 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1772 EarlyJoinPairReceipts.check1772 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1773 EarlyJoinPairReceipts.check1773 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1774 EarlyJoinPairReceipts.check1774 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1775 EarlyJoinPairReceipts.check1775 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1776 EarlyJoinPairReceipts.check1776 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1777 EarlyJoinPairReceipts.check1777 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1778 EarlyJoinPairReceipts.check1778 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1779 EarlyJoinPairReceipts.check1779 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1780 EarlyJoinPairReceipts.check1780 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1781 EarlyJoinPairReceipts.check1781 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1782 EarlyJoinPairReceipts.check1782 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1783 EarlyJoinPairReceipts.check1783 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1784 EarlyJoinPairReceipts.check1784 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1785 EarlyJoinPairReceipts.check1785 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1786 EarlyJoinPairReceipts.check1786 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1787 EarlyJoinPairReceipts.check1787 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell1788 EarlyJoinPairReceipts.check1788 (none),
    trivial⟩)
theorem case106: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,57,some 64⟩:=EarlyJoinPairRoute.start _ allAxes250
private def leaf251 := (EarlyJoinPairReceipts.route1720 3)
theorem case107: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,65,some 96⟩:=EarlyJoinPairRoute.start _ leaf251
private def leaf252 := (EarlyJoinPairReceipts.route2020 6)
theorem case108: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf252
private def leaf253 := (EarlyJoinPairReceipts.route2020 5)
theorem case109: EarlyJoinNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf253
end Research6969.EarlyJoinHardFit2At100
end Z6969Source2705

-- Source: Research6969.PairReceipts093
section Z6969Source2706
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1860 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,31,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test1005],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,29,some 30,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,26,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test939],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,25,some 25,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,24,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,23,some 23,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,0,some 0,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,1,some 1,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,2,some 2,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,3,some 3,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,4,some 4,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,5,some 5,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,6,some 6,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,7,some 7,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,8,some 8,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,9,some 9,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,10,some 10,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,11,some 11,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,12,some 12,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid1860 : EarlyJoinStockPairs.checked rows1860 = true := by decide +kernel
theorem route1860 (i : Fin 20) : (rows1860.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1860 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2706

-- Source: Research6969.PairReceipts094
section Z6969Source2707
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1880 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,3,22,some 22,13,some 13,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,14,some 14,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,15,some 15,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,16,some 16,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,17,some 17,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,18,some 18,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,19,some 19,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,20,some 20,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,21,some 21,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,22,some 22,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1843]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1880 : EarlyJoinStockPairs.checked rows1880 = true := by decide +kernel
theorem route1880 (i : Fin 20) : (rows1880.get i).Done :=
  EarlyJoinStockPairs.doneAt paid1880 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2707
