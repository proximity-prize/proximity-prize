import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes12
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts086
section Z6969Source2696
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1720 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨33,40,9,4,25,some 28,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1272],[]⟩,1,surfaceIntersection⟩,
  ⟨⟨33,40,9,4,21,some 24,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1270],[]⟩,1,surfaceIntersection⟩,
  ⟨⟨33,40,9,4,17,some 20,0,none,514555,[EarlyJoinBridgeMeasuredChoices.test1268],[]⟩,1,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,65,some 96,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test86,EarlyJoinBridgeMeasuredChoices.test87],[]⟩,1,markedWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1774]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1775]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1776]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1777]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1778]⟩,1,markedAxisWhole⟩]
private theorem paid1720 : EarlyJoinBridgeStockPairs.checked rows1720 = true := by decide +kernel
theorem route1720 (i : Fin 20) : (rows1720.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1720 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2696

-- Source: Research6969.PairReceipts092
section Z6969Source2697
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell1840:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check1840:(cell1840.cap (1:Fin 18)).grade<cell1840.lowerGrade-cell1840.off:=by decide +kernel
def cell1841:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,52,some 52,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check1841:(cell1841.cap (1:Fin 18)).grade<cell1841.lowerGrade-cell1841.off:=by decide +kernel
def cell1842:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,53,some 53,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1816]⟩
theorem check1842:(cell1842.cap (1:Fin 18)).grade<cell1842.lowerGrade-cell1842.off:=by decide +kernel
def cell1843:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check1843:(cell1843.cap (1:Fin 18)).grade<cell1843.lowerGrade-cell1843.off:=by decide +kernel
def cell1844:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,55,some 55,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check1844:(cell1844.cap (1:Fin 18)).grade<cell1844.lowerGrade-cell1844.off:=by decide +kernel
def cell1845:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,56,some 56,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819]⟩
theorem check1845:(cell1845.cap (1:Fin 18)).grade<cell1845.lowerGrade-cell1845.off:=by decide +kernel
private def rows1846 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,1,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,2,4,some 8,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,39,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,37,some 38,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,35,some 36,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1055],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,33,some 34,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,1,surfaceWhole⟩]
private theorem paid1846 : EarlyJoinBridgeStockPairs.checked rows1846 = true := by decide +kernel
theorem route1846 (i : Fin 14) : (rows1846.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1846 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2697

-- Source: Research6969.EarlyJoinBridgeHardFit2At090
section Z6969Source2698
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1520 17)
theorem case90: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1520 16)
theorem case91: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,3,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1720 2)
theorem case92: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1720 1)
theorem case93: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1720 0)
theorem case94: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1700 19)
theorem case95: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨33,40,9,4,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1846 9)
theorem case96: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1846 8)
theorem case97: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1846 7)
theorem case98: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1846 6)
theorem case99: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit2At090
end Z6969Source2698

-- Source: Research6969.PairReceipts087
section Z6969Source2699
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1740 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,57,some 64,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1779]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1780]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1781]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1782]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1783]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1784]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1785]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1786]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1787]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1791]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,57,some 64,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩,1,markedAxisWhole⟩]
private theorem paid1740 : EarlyJoinBridgeStockPairs.checked rows1740 = true := by decide +kernel
theorem route1740 (i : Fin 16) : (rows1740.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1740 i

def cell1756:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check1756:(cell1756.cap (1:Fin 18)).grade<cell1756.lowerGrade-cell1756.off:=by decide +kernel
def cell1757:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check1757:(cell1757.cap (1:Fin 18)).grade<cell1757.lowerGrade-cell1757.off:=by decide +kernel
def cell1758:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check1758:(cell1758.cap (1:Fin 18)).grade<cell1758.lowerGrade-cell1758.off:=by decide +kernel
def cell1759:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check1759:(cell1759.cap (1:Fin 18)).grade<cell1759.lowerGrade-cell1759.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2699

-- Source: Research6969.PairReceipts088
section Z6969Source2700
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell1760:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check1760:(cell1760.cap (1:Fin 18)).grade<cell1760.lowerGrade-cell1760.off:=by decide +kernel
def cell1761:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check1761:(cell1761.cap (1:Fin 18)).grade<cell1761.lowerGrade-cell1761.off:=by decide +kernel
def cell1762:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check1762:(cell1762.cap (1:Fin 18)).grade<cell1762.lowerGrade-cell1762.off:=by decide +kernel
def cell1763:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check1763:(cell1763.cap (1:Fin 18)).grade<cell1763.lowerGrade-cell1763.off:=by decide +kernel
def cell1764:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check1764:(cell1764.cap (1:Fin 18)).grade<cell1764.lowerGrade-cell1764.off:=by decide +kernel
def cell1765:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check1765:(cell1765.cap (1:Fin 18)).grade<cell1765.lowerGrade-cell1765.off:=by decide +kernel
def cell1766:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check1766:(cell1766.cap (1:Fin 18)).grade<cell1766.lowerGrade-cell1766.off:=by decide +kernel
def cell1767:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check1767:(cell1767.cap (1:Fin 18)).grade<cell1767.lowerGrade-cell1767.off:=by decide +kernel
def cell1768:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check1768:(cell1768.cap (1:Fin 18)).grade<cell1768.lowerGrade-cell1768.off:=by decide +kernel
def cell1769:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check1769:(cell1769.cap (1:Fin 18)).grade<cell1769.lowerGrade-cell1769.off:=by decide +kernel
def cell1770:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check1770:(cell1770.cap (1:Fin 18)).grade<cell1770.lowerGrade-cell1770.off:=by decide +kernel
def cell1771:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check1771:(cell1771.cap (1:Fin 18)).grade<cell1771.lowerGrade-cell1771.off:=by decide +kernel
def cell1772:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check1772:(cell1772.cap (1:Fin 18)).grade<cell1772.lowerGrade-cell1772.off:=by decide +kernel
def cell1773:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check1773:(cell1773.cap (1:Fin 18)).grade<cell1773.lowerGrade-cell1773.off:=by decide +kernel
def cell1774:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check1774:(cell1774.cap (1:Fin 18)).grade<cell1774.lowerGrade-cell1774.off:=by decide +kernel
def cell1775:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check1775:(cell1775.cap (1:Fin 18)).grade<cell1775.lowerGrade-cell1775.off:=by decide +kernel
def cell1776:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,52,some 52,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check1776:(cell1776.cap (1:Fin 18)).grade<cell1776.lowerGrade-cell1776.off:=by decide +kernel
def cell1777:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,53,some 53,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1816]⟩
theorem check1777:(cell1777.cap (1:Fin 18)).grade<cell1777.lowerGrade-cell1777.off:=by decide +kernel
def cell1778:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check1778:(cell1778.cap (1:Fin 18)).grade<cell1778.lowerGrade-cell1778.off:=by decide +kernel
def cell1779:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,55,some 55,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check1779:(cell1779.cap (1:Fin 18)).grade<cell1779.lowerGrade-cell1779.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2700

-- Source: Research6969.PairReceipts089
section Z6969Source2701
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell1780:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,56,some 56,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819]⟩
theorem check1780:(cell1780.cap (1:Fin 18)).grade<cell1780.lowerGrade-cell1780.off:=by decide +kernel
def cell1781:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,57,some 57,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1781:(cell1781.cap (1:Fin 18)).grade<cell1781.lowerGrade-cell1781.off:=by decide +kernel
def cell1782:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,58,some 58,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1782:(cell1782.cap (1:Fin 18)).grade<cell1782.lowerGrade-cell1782.off:=by decide +kernel
def cell1783:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,59,some 59,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1783:(cell1783.cap (1:Fin 18)).grade<cell1783.lowerGrade-cell1783.off:=by decide +kernel
def cell1784:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,60,some 60,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1784:(cell1784.cap (1:Fin 18)).grade<cell1784.lowerGrade-cell1784.off:=by decide +kernel
def cell1785:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,61,some 61,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1785:(cell1785.cap (1:Fin 18)).grade<cell1785.lowerGrade-cell1785.off:=by decide +kernel
def cell1786:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,62,some 62,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1786:(cell1786.cap (1:Fin 18)).grade<cell1786.lowerGrade-cell1786.off:=by decide +kernel
def cell1787:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,63,some 63,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1787:(cell1787.cap (1:Fin 18)).grade<cell1787.lowerGrade-cell1787.off:=by decide +kernel
def cell1788:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,57,some 64,64,some 64,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check1788:(cell1788.cap (1:Fin 18)).grade<cell1788.lowerGrade-cell1788.off:=by decide +kernel
private def rows1789 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 56,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,separateWhole⟩]
private theorem paid1789 : EarlyJoinBridgeStockPairs.checked rows1789 = true := by decide +kernel
theorem route1789 (i : Fin 11) : (rows1789.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1789 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2701

-- Source: Research6969.PairReceipts090
section Z6969Source2702
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1800 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 56,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1774]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1775]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1776]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1777]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1778]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1779]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1780]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1781]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1782]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1783]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1784]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1785]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1786]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1787]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,2,49,some 56,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩,1,markedAxisWhole⟩]
private theorem paid1800 : EarlyJoinBridgeStockPairs.checked rows1800 = true := by decide +kernel
theorem route1800 (i : Fin 20) : (rows1800.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1800 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2702

-- Source: Research6969.PairReceipts091
section Z6969Source2703
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1820 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 56,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩,1,markedAxisWhole⟩]
private theorem paid1820 : EarlyJoinBridgeStockPairs.checked rows1820 = true := by decide +kernel
theorem route1820 (i : Fin 1) : (rows1820.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1820 i
def cell1821:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check1821:(cell1821.cap (1:Fin 18)).grade<cell1821.lowerGrade-cell1821.off:=by decide +kernel
def cell1822:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check1822:(cell1822.cap (1:Fin 18)).grade<cell1822.lowerGrade-cell1822.off:=by decide +kernel
def cell1823:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check1823:(cell1823.cap (1:Fin 18)).grade<cell1823.lowerGrade-cell1823.off:=by decide +kernel
def cell1824:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check1824:(cell1824.cap (1:Fin 18)).grade<cell1824.lowerGrade-cell1824.off:=by decide +kernel
def cell1825:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check1825:(cell1825.cap (1:Fin 18)).grade<cell1825.lowerGrade-cell1825.off:=by decide +kernel
def cell1826:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check1826:(cell1826.cap (1:Fin 18)).grade<cell1826.lowerGrade-cell1826.off:=by decide +kernel
def cell1827:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check1827:(cell1827.cap (1:Fin 18)).grade<cell1827.lowerGrade-cell1827.off:=by decide +kernel
def cell1828:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check1828:(cell1828.cap (1:Fin 18)).grade<cell1828.lowerGrade-cell1828.off:=by decide +kernel
def cell1829:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check1829:(cell1829.cap (1:Fin 18)).grade<cell1829.lowerGrade-cell1829.off:=by decide +kernel
def cell1830:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check1830:(cell1830.cap (1:Fin 18)).grade<cell1830.lowerGrade-cell1830.off:=by decide +kernel
def cell1831:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check1831:(cell1831.cap (1:Fin 18)).grade<cell1831.lowerGrade-cell1831.off:=by decide +kernel
def cell1832:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check1832:(cell1832.cap (1:Fin 18)).grade<cell1832.lowerGrade-cell1832.off:=by decide +kernel
def cell1833:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check1833:(cell1833.cap (1:Fin 18)).grade<cell1833.lowerGrade-cell1833.off:=by decide +kernel
def cell1834:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check1834:(cell1834.cap (1:Fin 18)).grade<cell1834.lowerGrade-cell1834.off:=by decide +kernel
def cell1835:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check1835:(cell1835.cap (1:Fin 18)).grade<cell1835.lowerGrade-cell1835.off:=by decide +kernel
def cell1836:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check1836:(cell1836.cap (1:Fin 18)).grade<cell1836.lowerGrade-cell1836.off:=by decide +kernel
def cell1837:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check1837:(cell1837.cap (1:Fin 18)).grade<cell1837.lowerGrade-cell1837.off:=by decide +kernel
def cell1838:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check1838:(cell1838.cap (1:Fin 18)).grade<cell1838.lowerGrade-cell1838.off:=by decide +kernel
def cell1839:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 56,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check1839:(cell1839.cap (1:Fin 18)).grade<cell1839.lowerGrade-cell1839.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2703

-- Source: Research6969.PairReceipts101
section Z6969Source2704
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2020 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,15,some 15,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,14,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test785],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,13,some 13,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,61,some 64,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test82,EarlyJoinBridgeMeasuredChoices.test85],[]⟩,1,markedWhole⟩,
  ⟨⟨50,63,10,2,59,some 60,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test82],[]⟩,1,markedWhole⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test81],[]⟩,1,⟨(.node 8037587468881257),.intersection,.impossible,283480⟩⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,283480,[EarlyJoinBridgeMeasuredChoices.test106,EarlyJoinBridgeMeasuredChoices.test107],[]⟩,1,markedWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩]
private theorem paid2020 : EarlyJoinBridgeStockPairs.checked rows2020 = true := by decide +kernel
theorem route2020 (i : Fin 20) : (rows2020.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2020 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2704

-- Source: Research6969.EarlyJoinBridgeHardFit2At100
section Z6969Source2705
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1846 5)
theorem case100: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1846 3)
private def leaf2 := (EarlyJoinBridgePairReceipts.route1846 4)
private def weight3 := EarlyJoinBridgePairRoute.weight 302577 leaf1 leaf2
theorem case101: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1846 2)
theorem case102: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1846 1)
theorem case103: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1846 0)
theorem case104: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private theorem allAxes120:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,2,49,some 56⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 56 ⟨
    (EarlyJoinBridgePairReceipts.route1789 0),
    (EarlyJoinBridgePairReceipts.route1789 1),
    (EarlyJoinBridgePairReceipts.route1789 2),
    (EarlyJoinBridgePairReceipts.route1789 3),
    (EarlyJoinBridgePairReceipts.route1789 4),
    (EarlyJoinBridgePairReceipts.route1789 5),
    (EarlyJoinBridgePairReceipts.route1789 6),
    (EarlyJoinBridgePairReceipts.route1789 7),
    (EarlyJoinBridgePairReceipts.route1789 8),
    (EarlyJoinBridgePairReceipts.route1789 9),
    (EarlyJoinBridgePairReceipts.route1789 10),
    (EarlyJoinBridgePairReceipts.route1800 0),
    (EarlyJoinBridgePairReceipts.route1800 1),
    (EarlyJoinBridgePairReceipts.route1800 2),
    (EarlyJoinBridgePairReceipts.route1800 3),
    (EarlyJoinBridgePairReceipts.route1800 4),
    (EarlyJoinBridgePairReceipts.route1800 5),
    (EarlyJoinBridgePairReceipts.route1800 6),
    (EarlyJoinBridgePairReceipts.route1800 7),
    (EarlyJoinBridgePairReceipts.route1800 8),
    (EarlyJoinBridgePairReceipts.route1800 9),
    (EarlyJoinBridgePairReceipts.route1800 10),
    (EarlyJoinBridgePairReceipts.route1800 11),
    (EarlyJoinBridgePairReceipts.route1800 12),
    (EarlyJoinBridgePairReceipts.route1800 13),
    (EarlyJoinBridgePairReceipts.route1800 14),
    (EarlyJoinBridgePairReceipts.route1800 15),
    (EarlyJoinBridgePairReceipts.route1800 16),
    (EarlyJoinBridgePairReceipts.route1800 17),
    (EarlyJoinBridgePairReceipts.route1800 18),
    (EarlyJoinBridgePairReceipts.route1800 19),
    (EarlyJoinBridgePairReceipts.route1820 0),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1821 EarlyJoinBridgePairReceipts.check1821 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1822 EarlyJoinBridgePairReceipts.check1822 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1823 EarlyJoinBridgePairReceipts.check1823 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1824 EarlyJoinBridgePairReceipts.check1824 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1825 EarlyJoinBridgePairReceipts.check1825 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1826 EarlyJoinBridgePairReceipts.check1826 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1827 EarlyJoinBridgePairReceipts.check1827 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1828 EarlyJoinBridgePairReceipts.check1828 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1829 EarlyJoinBridgePairReceipts.check1829 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1830 EarlyJoinBridgePairReceipts.check1830 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1831 EarlyJoinBridgePairReceipts.check1831 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1832 EarlyJoinBridgePairReceipts.check1832 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1833 EarlyJoinBridgePairReceipts.check1833 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1834 EarlyJoinBridgePairReceipts.check1834 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1835 EarlyJoinBridgePairReceipts.check1835 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1836 EarlyJoinBridgePairReceipts.check1836 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1837 EarlyJoinBridgePairReceipts.check1837 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1838 EarlyJoinBridgePairReceipts.check1838 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1839 EarlyJoinBridgePairReceipts.check1839 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1840 EarlyJoinBridgePairReceipts.check1840 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1841 EarlyJoinBridgePairReceipts.check1841 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1842 EarlyJoinBridgePairReceipts.check1842 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1843 EarlyJoinBridgePairReceipts.check1843 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1844 EarlyJoinBridgePairReceipts.check1844 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1845 EarlyJoinBridgePairReceipts.check1845 (none),
    trivial⟩)
theorem case105: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,49,some 56⟩:=EarlyJoinBridgePairRoute.start _ allAxes120
private theorem allAxes250:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,2,57,some 64⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinBridgePairReceipts.route1720 4),
    (EarlyJoinBridgePairReceipts.route1720 5),
    (EarlyJoinBridgePairReceipts.route1720 6),
    (EarlyJoinBridgePairReceipts.route1720 7),
    (EarlyJoinBridgePairReceipts.route1720 8),
    (EarlyJoinBridgePairReceipts.route1720 9),
    (EarlyJoinBridgePairReceipts.route1720 10),
    (EarlyJoinBridgePairReceipts.route1720 11),
    (EarlyJoinBridgePairReceipts.route1720 12),
    (EarlyJoinBridgePairReceipts.route1720 13),
    (EarlyJoinBridgePairReceipts.route1720 14),
    (EarlyJoinBridgePairReceipts.route1720 15),
    (EarlyJoinBridgePairReceipts.route1720 16),
    (EarlyJoinBridgePairReceipts.route1720 17),
    (EarlyJoinBridgePairReceipts.route1720 18),
    (EarlyJoinBridgePairReceipts.route1720 19),
    (EarlyJoinBridgePairReceipts.route1740 0),
    (EarlyJoinBridgePairReceipts.route1740 1),
    (EarlyJoinBridgePairReceipts.route1740 2),
    (EarlyJoinBridgePairReceipts.route1740 3),
    (EarlyJoinBridgePairReceipts.route1740 4),
    (EarlyJoinBridgePairReceipts.route1740 5),
    (EarlyJoinBridgePairReceipts.route1740 6),
    (EarlyJoinBridgePairReceipts.route1740 7),
    (EarlyJoinBridgePairReceipts.route1740 8),
    (EarlyJoinBridgePairReceipts.route1740 9),
    (EarlyJoinBridgePairReceipts.route1740 10),
    (EarlyJoinBridgePairReceipts.route1740 11),
    (EarlyJoinBridgePairReceipts.route1740 12),
    (EarlyJoinBridgePairReceipts.route1740 13),
    (EarlyJoinBridgePairReceipts.route1740 14),
    (EarlyJoinBridgePairReceipts.route1740 15),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1756 EarlyJoinBridgePairReceipts.check1756 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1757 EarlyJoinBridgePairReceipts.check1757 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1758 EarlyJoinBridgePairReceipts.check1758 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1759 EarlyJoinBridgePairReceipts.check1759 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1760 EarlyJoinBridgePairReceipts.check1760 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1761 EarlyJoinBridgePairReceipts.check1761 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1762 EarlyJoinBridgePairReceipts.check1762 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1763 EarlyJoinBridgePairReceipts.check1763 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1764 EarlyJoinBridgePairReceipts.check1764 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1765 EarlyJoinBridgePairReceipts.check1765 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1766 EarlyJoinBridgePairReceipts.check1766 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1767 EarlyJoinBridgePairReceipts.check1767 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1768 EarlyJoinBridgePairReceipts.check1768 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1769 EarlyJoinBridgePairReceipts.check1769 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1770 EarlyJoinBridgePairReceipts.check1770 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1771 EarlyJoinBridgePairReceipts.check1771 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1772 EarlyJoinBridgePairReceipts.check1772 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1773 EarlyJoinBridgePairReceipts.check1773 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1774 EarlyJoinBridgePairReceipts.check1774 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1775 EarlyJoinBridgePairReceipts.check1775 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1776 EarlyJoinBridgePairReceipts.check1776 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1777 EarlyJoinBridgePairReceipts.check1777 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1778 EarlyJoinBridgePairReceipts.check1778 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1779 EarlyJoinBridgePairReceipts.check1779 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1780 EarlyJoinBridgePairReceipts.check1780 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1781 EarlyJoinBridgePairReceipts.check1781 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1782 EarlyJoinBridgePairReceipts.check1782 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1783 EarlyJoinBridgePairReceipts.check1783 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1784 EarlyJoinBridgePairReceipts.check1784 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1785 EarlyJoinBridgePairReceipts.check1785 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1786 EarlyJoinBridgePairReceipts.check1786 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1787 EarlyJoinBridgePairReceipts.check1787 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell1788 EarlyJoinBridgePairReceipts.check1788 (none),
    trivial⟩)
theorem case106: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,57,some 64⟩:=EarlyJoinBridgePairRoute.start _ allAxes250
private def leaf251 := (EarlyJoinBridgePairReceipts.route1720 3)
theorem case107: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,2,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf251
private def leaf252 := (EarlyJoinBridgePairReceipts.route2020 6)
theorem case108: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf252
private def leaf253 := (EarlyJoinBridgePairReceipts.route2020 5)
theorem case109: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf253
end Research6969.EarlyJoinBridgeHardFit2At100
end Z6969Source2705

-- Source: Research6969.PairReceipts093
section Z6969Source2706
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1860 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,31,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1005],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,29,some 30,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,26,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test939],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,25,some 25,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,24,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,23,some 23,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid1860 : EarlyJoinBridgeStockPairs.checked rows1860 = true := by decide +kernel
theorem route1860 (i : Fin 20) : (rows1860.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1860 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2706

-- Source: Research6969.PairReceipts094
section Z6969Source2707
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1880 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,22,some 22,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,22,some 22,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1843]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1880 : EarlyJoinBridgeStockPairs.checked rows1880 = true := by decide +kernel
theorem route1880 (i : Fin 20) : (rows1880.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1880 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2707

-- Source: Research6969.PairReceipts095
section Z6969Source2708
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1900 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,21,some 21,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,21,some 21,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid1900 : EarlyJoinBridgeStockPairs.checked rows1900 = true := by decide +kernel
theorem route1900 (i : Fin 20) : (rows1900.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1900 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2708

-- Source: Research6969.PairReceipts096
section Z6969Source2709
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1920 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1920 : EarlyJoinBridgeStockPairs.checked rows1920 = true := by decide +kernel
theorem route1920 (i : Fin 20) : (rows1920.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1920 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2709

-- Source: Research6969.PairReceipts097
section Z6969Source2710
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1940 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩]
private theorem paid1940 : EarlyJoinBridgeStockPairs.checked rows1940 = true := by decide +kernel
theorem route1940 (i : Fin 20) : (rows1940.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1940 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2710

-- Source: Research6969.PairReceipts098
section Z6969Source2711
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1960 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,18,some 18,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1839]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid1960 : EarlyJoinBridgeStockPairs.checked rows1960 = true := by decide +kernel
theorem route1960 (i : Fin 20) : (rows1960.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1960 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2711

-- Source: Research6969.PairReceipts099
section Z6969Source2712
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows1980 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩]
private theorem paid1980 : EarlyJoinBridgeStockPairs.checked rows1980 = true := by decide +kernel
theorem route1980 (i : Fin 20) : (rows1980.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid1980 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2712

-- Source: Research6969.PairReceipts100
section Z6969Source2713
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2000 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩,1,markedAxisWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1829]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1830]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1831]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1832]⟩,1,separateWhole⟩,
  ⟨⟨41,49,9,3,15,some 15,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test797],[EarlyJoinBridgeAxisChoices.test1833]⟩,1,markedAxisWhole⟩]
private theorem paid2000 : EarlyJoinBridgeStockPairs.checked rows2000 = true := by decide +kernel
theorem route2000 (i : Fin 20) : (rows2000.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2000 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2713

-- Source: Research6969.EarlyJoinBridgeHardFit2At110
section Z6969Source2714
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At110
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route2020 4)
theorem case110: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,13,some 13⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route2020 3)
theorem case111: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,14,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private theorem allAxes33:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,15,some 15⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 15 ⟨
    (EarlyJoinBridgePairReceipts.route2000 7),
    (EarlyJoinBridgePairReceipts.route2000 8),
    (EarlyJoinBridgePairReceipts.route2000 9),
    (EarlyJoinBridgePairReceipts.route2000 10),
    (EarlyJoinBridgePairReceipts.route2000 11),
    (EarlyJoinBridgePairReceipts.route2000 12),
    (EarlyJoinBridgePairReceipts.route2000 13),
    (EarlyJoinBridgePairReceipts.route2000 14),
    (EarlyJoinBridgePairReceipts.route2000 15),
    (EarlyJoinBridgePairReceipts.route2000 16),
    (EarlyJoinBridgePairReceipts.route2000 17),
    (EarlyJoinBridgePairReceipts.route2000 18),
    (EarlyJoinBridgePairReceipts.route2000 19),
    (EarlyJoinBridgePairReceipts.route2020 0),
    (EarlyJoinBridgePairReceipts.route2020 1),
    (EarlyJoinBridgePairReceipts.route2020 2),
    trivial⟩)
theorem case112: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ allAxes33
private theorem allAxes67:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,16,some 16⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 16 ⟨
    (EarlyJoinBridgePairReceipts.route1980 10),
    (EarlyJoinBridgePairReceipts.route1980 11),
    (EarlyJoinBridgePairReceipts.route1980 12),
    (EarlyJoinBridgePairReceipts.route1980 13),
    (EarlyJoinBridgePairReceipts.route1980 14),
    (EarlyJoinBridgePairReceipts.route1980 15),
    (EarlyJoinBridgePairReceipts.route1980 16),
    (EarlyJoinBridgePairReceipts.route1980 17),
    (EarlyJoinBridgePairReceipts.route1980 18),
    (EarlyJoinBridgePairReceipts.route1980 19),
    (EarlyJoinBridgePairReceipts.route2000 0),
    (EarlyJoinBridgePairReceipts.route2000 1),
    (EarlyJoinBridgePairReceipts.route2000 2),
    (EarlyJoinBridgePairReceipts.route2000 3),
    (EarlyJoinBridgePairReceipts.route2000 4),
    (EarlyJoinBridgePairReceipts.route2000 5),
    (EarlyJoinBridgePairReceipts.route2000 6),
    trivial⟩)
theorem case113: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ allAxes67
private theorem allAxes103:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route1960 12),
    (EarlyJoinBridgePairReceipts.route1960 13),
    (EarlyJoinBridgePairReceipts.route1960 14),
    (EarlyJoinBridgePairReceipts.route1960 15),
    (EarlyJoinBridgePairReceipts.route1960 16),
    (EarlyJoinBridgePairReceipts.route1960 17),
    (EarlyJoinBridgePairReceipts.route1960 18),
    (EarlyJoinBridgePairReceipts.route1960 19),
    (EarlyJoinBridgePairReceipts.route1980 0),
    (EarlyJoinBridgePairReceipts.route1980 1),
    (EarlyJoinBridgePairReceipts.route1980 2),
    (EarlyJoinBridgePairReceipts.route1980 3),
    (EarlyJoinBridgePairReceipts.route1980 4),
    (EarlyJoinBridgePairReceipts.route1980 5),
    (EarlyJoinBridgePairReceipts.route1980 6),
    (EarlyJoinBridgePairReceipts.route1980 7),
    (EarlyJoinBridgePairReceipts.route1980 8),
    (EarlyJoinBridgePairReceipts.route1980 9),
    trivial⟩)
theorem case114: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes103
private theorem allAxes141:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,18,some 18⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 18 ⟨
    (EarlyJoinBridgePairReceipts.route1940 13),
    (EarlyJoinBridgePairReceipts.route1940 14),
    (EarlyJoinBridgePairReceipts.route1940 15),
    (EarlyJoinBridgePairReceipts.route1940 16),
    (EarlyJoinBridgePairReceipts.route1940 17),
    (EarlyJoinBridgePairReceipts.route1940 18),
    (EarlyJoinBridgePairReceipts.route1940 19),
    (EarlyJoinBridgePairReceipts.route1960 0),
    (EarlyJoinBridgePairReceipts.route1960 1),
    (EarlyJoinBridgePairReceipts.route1960 2),
    (EarlyJoinBridgePairReceipts.route1960 3),
    (EarlyJoinBridgePairReceipts.route1960 4),
    (EarlyJoinBridgePairReceipts.route1960 5),
    (EarlyJoinBridgePairReceipts.route1960 6),
    (EarlyJoinBridgePairReceipts.route1960 7),
    (EarlyJoinBridgePairReceipts.route1960 8),
    (EarlyJoinBridgePairReceipts.route1960 9),
    (EarlyJoinBridgePairReceipts.route1960 10),
    (EarlyJoinBridgePairReceipts.route1960 11),
    trivial⟩)
theorem case115: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ allAxes141
private theorem allAxes181:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route1920 13),
    (EarlyJoinBridgePairReceipts.route1920 14),
    (EarlyJoinBridgePairReceipts.route1920 15),
    (EarlyJoinBridgePairReceipts.route1920 16),
    (EarlyJoinBridgePairReceipts.route1920 17),
    (EarlyJoinBridgePairReceipts.route1920 18),
    (EarlyJoinBridgePairReceipts.route1920 19),
    (EarlyJoinBridgePairReceipts.route1940 0),
    (EarlyJoinBridgePairReceipts.route1940 1),
    (EarlyJoinBridgePairReceipts.route1940 2),
    (EarlyJoinBridgePairReceipts.route1940 3),
    (EarlyJoinBridgePairReceipts.route1940 4),
    (EarlyJoinBridgePairReceipts.route1940 5),
    (EarlyJoinBridgePairReceipts.route1940 6),
    (EarlyJoinBridgePairReceipts.route1940 7),
    (EarlyJoinBridgePairReceipts.route1940 8),
    (EarlyJoinBridgePairReceipts.route1940 9),
    (EarlyJoinBridgePairReceipts.route1940 10),
    (EarlyJoinBridgePairReceipts.route1940 11),
    (EarlyJoinBridgePairReceipts.route1940 12),
    trivial⟩)
theorem case116: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes181
private theorem allAxes223:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,20,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route1900 12),
    (EarlyJoinBridgePairReceipts.route1900 13),
    (EarlyJoinBridgePairReceipts.route1900 14),
    (EarlyJoinBridgePairReceipts.route1900 15),
    (EarlyJoinBridgePairReceipts.route1900 16),
    (EarlyJoinBridgePairReceipts.route1900 17),
    (EarlyJoinBridgePairReceipts.route1900 18),
    (EarlyJoinBridgePairReceipts.route1900 19),
    (EarlyJoinBridgePairReceipts.route1920 0),
    (EarlyJoinBridgePairReceipts.route1920 1),
    (EarlyJoinBridgePairReceipts.route1920 2),
    (EarlyJoinBridgePairReceipts.route1920 3),
    (EarlyJoinBridgePairReceipts.route1920 4),
    (EarlyJoinBridgePairReceipts.route1920 5),
    (EarlyJoinBridgePairReceipts.route1920 6),
    (EarlyJoinBridgePairReceipts.route1920 7),
    (EarlyJoinBridgePairReceipts.route1920 8),
    (EarlyJoinBridgePairReceipts.route1920 9),
    (EarlyJoinBridgePairReceipts.route1920 10),
    (EarlyJoinBridgePairReceipts.route1920 11),
    (EarlyJoinBridgePairReceipts.route1920 12),
    trivial⟩)
theorem case117: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes223
private theorem allAxes267:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,21,some 21⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 21 ⟨
    (EarlyJoinBridgePairReceipts.route1880 10),
    (EarlyJoinBridgePairReceipts.route1880 11),
    (EarlyJoinBridgePairReceipts.route1880 12),
    (EarlyJoinBridgePairReceipts.route1880 13),
    (EarlyJoinBridgePairReceipts.route1880 14),
    (EarlyJoinBridgePairReceipts.route1880 15),
    (EarlyJoinBridgePairReceipts.route1880 16),
    (EarlyJoinBridgePairReceipts.route1880 17),
    (EarlyJoinBridgePairReceipts.route1880 18),
    (EarlyJoinBridgePairReceipts.route1880 19),
    (EarlyJoinBridgePairReceipts.route1900 0),
    (EarlyJoinBridgePairReceipts.route1900 1),
    (EarlyJoinBridgePairReceipts.route1900 2),
    (EarlyJoinBridgePairReceipts.route1900 3),
    (EarlyJoinBridgePairReceipts.route1900 4),
    (EarlyJoinBridgePairReceipts.route1900 5),
    (EarlyJoinBridgePairReceipts.route1900 6),
    (EarlyJoinBridgePairReceipts.route1900 7),
    (EarlyJoinBridgePairReceipts.route1900 8),
    (EarlyJoinBridgePairReceipts.route1900 9),
    (EarlyJoinBridgePairReceipts.route1900 10),
    (EarlyJoinBridgePairReceipts.route1900 11),
    trivial⟩)
theorem case118: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ allAxes267
private theorem allAxes313:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,22,some 22⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 22 ⟨
    (EarlyJoinBridgePairReceipts.route1860 7),
    (EarlyJoinBridgePairReceipts.route1860 8),
    (EarlyJoinBridgePairReceipts.route1860 9),
    (EarlyJoinBridgePairReceipts.route1860 10),
    (EarlyJoinBridgePairReceipts.route1860 11),
    (EarlyJoinBridgePairReceipts.route1860 12),
    (EarlyJoinBridgePairReceipts.route1860 13),
    (EarlyJoinBridgePairReceipts.route1860 14),
    (EarlyJoinBridgePairReceipts.route1860 15),
    (EarlyJoinBridgePairReceipts.route1860 16),
    (EarlyJoinBridgePairReceipts.route1860 17),
    (EarlyJoinBridgePairReceipts.route1860 18),
    (EarlyJoinBridgePairReceipts.route1860 19),
    (EarlyJoinBridgePairReceipts.route1880 0),
    (EarlyJoinBridgePairReceipts.route1880 1),
    (EarlyJoinBridgePairReceipts.route1880 2),
    (EarlyJoinBridgePairReceipts.route1880 3),
    (EarlyJoinBridgePairReceipts.route1880 4),
    (EarlyJoinBridgePairReceipts.route1880 5),
    (EarlyJoinBridgePairReceipts.route1880 6),
    (EarlyJoinBridgePairReceipts.route1880 7),
    (EarlyJoinBridgePairReceipts.route1880 8),
    (EarlyJoinBridgePairReceipts.route1880 9),
    trivial⟩)
theorem case119: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ allAxes313
end Research6969.EarlyJoinBridgeHardFit2At110
end Z6969Source2714

-- Source: Research6969.EarlyJoinBridgeHardFit2At120
section Z6969Source2715
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At120
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1860 6)
theorem case120: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,23,some 23⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route1860 5)
theorem case121: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,24,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route1860 4)
theorem case122: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,25,some 25⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route1860 3)
theorem case123: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,26,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route1860 2)
theorem case124: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route1860 1)
theorem case125: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,29,some 30⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route1860 0)
theorem case126: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,31,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route1846 13)
theorem case127: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,33,some 34⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route1846 12)
theorem case128: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,35,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route1846 11)
theorem case129: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,37,some 38⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit2At120
end Z6969Source2715

-- Source: Research6969.PairReceipts107
section Z6969Source2716
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell2140:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,56,some 56,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test77],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check2140:(cell2140.cap (1:Fin 18)).grade<cell2140.lowerGrade-cell2140.off:=by decide +kernel
def cell2141:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,56,some 56,52,some 52,257277,[EarlyJoinBridgeMeasuredChoices.test77],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check2141:(cell2141.cap (1:Fin 18)).grade<cell2141.lowerGrade-cell2141.off:=by decide +kernel
def cell2142:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,56,some 56,53,some 53,257277,[EarlyJoinBridgeMeasuredChoices.test77],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1816]⟩
theorem check2142:(cell2142.cap (1:Fin 18)).grade<cell2142.lowerGrade-cell2142.off:=by decide +kernel
def cell2143:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,56,some 56,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test77],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check2143:(cell2143.cap (1:Fin 18)).grade<cell2143.lowerGrade-cell2143.off:=by decide +kernel
def cell2144:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,56,some 56,55,some 55,257277,[EarlyJoinBridgeMeasuredChoices.test77],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check2144:(cell2144.cap (1:Fin 18)).grade<cell2144.lowerGrade-cell2144.off:=by decide +kernel
def cell2145:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,56,some 56,56,some 56,257277,[EarlyJoinBridgeMeasuredChoices.test77],[EarlyJoinBridgeAxisChoices.test1819]⟩
theorem check2145:(cell2145.cap (1:Fin 18)).grade<cell2145.lowerGrade-cell2145.off:=by decide +kernel
private def rows2146 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,55,some 55,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test74],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,53,some 54,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test71],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,1,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test114],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,1,⟨(.node 8040638179238854),.intersection,.impossible,291326⟩⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,291326,[EarlyJoinBridgeMeasuredChoices.test125],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,1,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,1,surfaceWhole⟩]
private theorem paid2146 : EarlyJoinBridgeStockPairs.checked rows2146 = true := by decide +kernel
theorem route2146 (i : Fin 14) : (rows2146.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2146 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2716

-- Source: Research6969.PairReceipts108
section Z6969Source2717
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2160 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,4,some 8,0,none,257277,[],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,39,some 39,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1105],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,37,some 37,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1080],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,38,some 38,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1093],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,35,some 36,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1055],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,33,some 34,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,31,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1005],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,29,some 30,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,26,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test939],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,25,some 25,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,24,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test910],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,23,some 23,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,1,surfaceWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1821]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1822]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1823]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1824]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1825]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1826]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1827]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,3,22,some 22,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1828]⟩,1,separateWhole⟩]
private theorem paid2160 : EarlyJoinBridgeStockPairs.checked rows2160 = true := by decide +kernel
theorem route2160 (i : Fin 21) : (rows2160.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2160 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2717

-- Source: Research6969.EarlyJoinBridgeHardFit2At130
section Z6969Source2718
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit2At130
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route1846 10)
theorem case130: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,39,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private theorem leaf1:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,41,some 44⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5175 EarlyJoinBridgePairReceipts.check5175 (by decide) (none)
theorem case131: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,41,some 44⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private theorem leaf2:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,45,some 48⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5174 EarlyJoinBridgePairReceipts.check5174 (by decide) (none)
theorem case132: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,45,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private theorem leaf3:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,49,some 64⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5173 EarlyJoinBridgePairReceipts.check5173 (by decide) (none)
theorem case133: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private theorem leaf4:EarlyJoinBridgePairRoute.Done (1:Fin 18) ⟨⟨41,49,9,3,65,some 96⟩,0,none,385916,none⟩:=EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell5172 EarlyJoinBridgePairReceipts.check5172 (by decide) (none)
theorem case134: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨41,49,9,3,65,some 96⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route2160 0)
theorem case135: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route2146 13)
theorem case136: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route2146 12)
theorem case137: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route2146 11)
theorem case138: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route2146 10)
theorem case139: EarlyJoinBridgeNormalRoute.Done (1:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit2At130
end Z6969Source2718

-- Source: Research6969.PairReceipts102
section Z6969Source2719
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows2040 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,57,some 57,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1774]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1775]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1776]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1777]⟩,1,separateWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1778]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1779]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1780]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1781]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1782]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1783]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1784]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩,1,markedAxisWhole⟩,
  ⟨⟨50,63,10,2,57,some 57,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1787]⟩,1,markedAxisWhole⟩]
private theorem paid2040 : EarlyJoinBridgeStockPairs.checked rows2040 = true := by decide +kernel
theorem route2040 (i : Fin 16) : (rows2040.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid2040 i

def cell2056:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check2056:(cell2056.cap (1:Fin 18)).grade<cell2056.lowerGrade-cell2056.off:=by decide +kernel
def cell2057:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check2057:(cell2057.cap (1:Fin 18)).grade<cell2057.lowerGrade-cell2057.off:=by decide +kernel
def cell2058:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check2058:(cell2058.cap (1:Fin 18)).grade<cell2058.lowerGrade-cell2058.off:=by decide +kernel
def cell2059:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check2059:(cell2059.cap (1:Fin 18)).grade<cell2059.lowerGrade-cell2059.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2719
