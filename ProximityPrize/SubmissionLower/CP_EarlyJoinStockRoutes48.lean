import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes47
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts213
section Z6969Source2960
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4260 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,6,some 6,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,7,some 7,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,8,some 8,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,9,some 9,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,10,some 10,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,11,some 11,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1774]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,12,some 12,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1775]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,13,some 13,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1776]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,14,some 14,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1777]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,15,some 15,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1778]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,16,some 16,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1779]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,17,some 17,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1780]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,18,some 18,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1781]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,19,some 19,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1782]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,20,some 20,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1783]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,21,some 21,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,22,some 22,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1785]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,23,some 23,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1786]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,24,some 24,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1787]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,25,some 25,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788]⟩,4,markedAxisIntersection⟩]
private theorem paid4260 : EarlyJoinStockPairs.checked rows4260 = true := by decide +kernel
theorem route4260 (i : Fin 20) : (rows4260.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4260 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2960

-- Source: Research6969.PairReceipts214
section Z6969Source2961
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4280 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,26,some 26,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,27,some 27,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,28,some 28,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,29,some 29,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,30,some 30,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,31,some 31,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩,4,markedAxisIntersection⟩]
private theorem paid4280 : EarlyJoinStockPairs.checked rows4280 = true := by decide +kernel
theorem route4280 (i : Fin 6) : (rows4280.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4280 i

def cell4286:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,32,some 32,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795]⟩
theorem check4286:(cell4286.cap (4:Fin 18)).grade<cell4286.lowerGrade-cell4286.off:=by decide +kernel
def cell4287:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,33,some 33,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4287:(cell4287.cap (4:Fin 18)).grade<cell4287.lowerGrade-cell4287.off:=by decide +kernel
def cell4288:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,34,some 34,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4288:(cell4288.cap (4:Fin 18)).grade<cell4288.lowerGrade-cell4288.off:=by decide +kernel
def cell4289:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,35,some 35,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798]⟩
theorem check4289:(cell4289.cap (4:Fin 18)).grade<cell4289.lowerGrade-cell4289.off:=by decide +kernel
def cell4290:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,36,some 36,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4290:(cell4290.cap (4:Fin 18)).grade<cell4290.lowerGrade-cell4290.off:=by decide +kernel
def cell4291:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,37,some 37,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4291:(cell4291.cap (4:Fin 18)).grade<cell4291.lowerGrade-cell4291.off:=by decide +kernel
def cell4292:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,38,some 38,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4292:(cell4292.cap (4:Fin 18)).grade<cell4292.lowerGrade-cell4292.off:=by decide +kernel
def cell4293:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,39,some 39,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802]⟩
theorem check4293:(cell4293.cap (4:Fin 18)).grade<cell4293.lowerGrade-cell4293.off:=by decide +kernel
def cell4294:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,40,some 40,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4294:(cell4294.cap (4:Fin 18)).grade<cell4294.lowerGrade-cell4294.off:=by decide +kernel
def cell4295:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,41,some 41,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4295:(cell4295.cap (4:Fin 18)).grade<cell4295.lowerGrade-cell4295.off:=by decide +kernel
def cell4296:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,42,some 42,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4296:(cell4296.cap (4:Fin 18)).grade<cell4296.lowerGrade-cell4296.off:=by decide +kernel
def cell4297:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,43,some 43,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4297:(cell4297.cap (4:Fin 18)).grade<cell4297.lowerGrade-cell4297.off:=by decide +kernel
def cell4298:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,44,some 44,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4298:(cell4298.cap (4:Fin 18)).grade<cell4298.lowerGrade-cell4298.off:=by decide +kernel
def cell4299:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,45,some 45,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4299:(cell4299.cap (4:Fin 18)).grade<cell4299.lowerGrade-cell4299.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2961

-- Source: Research6969.PairReceipts215
section Z6969Source2962
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4300:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,46,some 46,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4300:(cell4300.cap (4:Fin 18)).grade<cell4300.lowerGrade-cell4300.off:=by decide +kernel
def cell4301:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,47,some 47,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4301:(cell4301.cap (4:Fin 18)).grade<cell4301.lowerGrade-cell4301.off:=by decide +kernel
def cell4302:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,48,some 48,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4302:(cell4302.cap (4:Fin 18)).grade<cell4302.lowerGrade-cell4302.off:=by decide +kernel
def cell4303:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,49,some 49,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1812]⟩
theorem check4303:(cell4303.cap (4:Fin 18)).grade<cell4303.lowerGrade-cell4303.off:=by decide +kernel
def cell4304:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,50,some 50,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813]⟩
theorem check4304:(cell4304.cap (4:Fin 18)).grade<cell4304.lowerGrade-cell4304.off:=by decide +kernel
def cell4305:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,51,some 51,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4305:(cell4305.cap (4:Fin 18)).grade<cell4305.lowerGrade-cell4305.off:=by decide +kernel
def cell4306:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,52,some 52,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4306:(cell4306.cap (4:Fin 18)).grade<cell4306.lowerGrade-cell4306.off:=by decide +kernel
def cell4307:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,53,some 53,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check4307:(cell4307.cap (4:Fin 18)).grade<cell4307.lowerGrade-cell4307.off:=by decide +kernel
def cell4308:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,54,some 54,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check4308:(cell4308.cap (4:Fin 18)).grade<cell4308.lowerGrade-cell4308.off:=by decide +kernel
def cell4309:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,55,some 55,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check4309:(cell4309.cap (4:Fin 18)).grade<cell4309.lowerGrade-cell4309.off:=by decide +kernel
def cell4310:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,56,some 56,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819]⟩
theorem check4310:(cell4310.cap (4:Fin 18)).grade<cell4310.lowerGrade-cell4310.off:=by decide +kernel
def cell4311:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,57,some 57,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4311:(cell4311.cap (4:Fin 18)).grade<cell4311.lowerGrade-cell4311.off:=by decide +kernel
def cell4312:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,58,some 58,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4312:(cell4312.cap (4:Fin 18)).grade<cell4312.lowerGrade-cell4312.off:=by decide +kernel
def cell4313:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,59,some 59,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4313:(cell4313.cap (4:Fin 18)).grade<cell4313.lowerGrade-cell4313.off:=by decide +kernel
def cell4314:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,60,some 60,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4314:(cell4314.cap (4:Fin 18)).grade<cell4314.lowerGrade-cell4314.off:=by decide +kernel
def cell4315:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,61,some 61,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4315:(cell4315.cap (4:Fin 18)).grade<cell4315.lowerGrade-cell4315.off:=by decide +kernel
def cell4316:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,62,some 62,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4316:(cell4316.cap (4:Fin 18)).grade<cell4316.lowerGrade-cell4316.off:=by decide +kernel
def cell4317:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,63,some 63,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4317:(cell4317.cap (4:Fin 18)).grade<cell4317.lowerGrade-cell4317.off:=by decide +kernel
def cell4318:EarlyJoinPairCell.Row:=⟨41,49,9,2,49,some 64,64,some 64,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4318:(cell4318.cap (4:Fin 18)).grade<cell4318.lowerGrade-cell4318.off:=by decide +kernel
private def rows4319 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩]
private theorem paid4319 : EarlyJoinStockPairs.checked rows4319 = true := by decide +kernel
theorem route4319 (i : Fin 1) : (rows4319.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4319 i
end Research6969.EarlyJoinPairReceipts
end Z6969Source2962

-- Source: Research6969.PairReceipts216
section Z6969Source2963
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4320 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,4,some 8,0,none,257319,[],[]⟩,4,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,3,49,some 64,0,none,385979,[EarlyJoinMeasuredChoices.test1143],[]⟩,4,markedIntersection⟩,
  ⟨⟨41,49,9,3,41,some 48,0,none,385979,[EarlyJoinMeasuredChoices.test1133],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test81],[]⟩,4,⟨(.node 8034544079127859),.intersection,.impossible,283522⟩⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,283522,[EarlyJoinMeasuredChoices.test106,EarlyJoinMeasuredChoices.test107],[]⟩,4,markedIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,0,some 0,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,1,some 1,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,2,some 2,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,3,some 3,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩]
private theorem paid4320 : EarlyJoinStockPairs.checked rows4320 = true := by decide +kernel
theorem route4320 (i : Fin 20) : (rows4320.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4320 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2963

-- Source: Research6969.EarlyJoinHardFit5At030
section Z6969Source2964
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4240 8)
theorem case30: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4240 7)
theorem case31: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4320 4)
theorem case32: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4320 3)
theorem case33: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4320 2)
theorem case34: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4320 1)
theorem case35: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4320 0)
theorem case36: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4319 0)
theorem case37: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf7
private theorem allAxes137:EarlyJoinPairRoute.Done (4:Fin 18) ⟨⟨41,49,9,2,49,some 64⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinPairReceipts.route4240 14),
    (EarlyJoinPairReceipts.route4240 15),
    (EarlyJoinPairReceipts.route4240 16),
    (EarlyJoinPairReceipts.route4240 17),
    (EarlyJoinPairReceipts.route4240 18),
    (EarlyJoinPairReceipts.route4240 19),
    (EarlyJoinPairReceipts.route4260 0),
    (EarlyJoinPairReceipts.route4260 1),
    (EarlyJoinPairReceipts.route4260 2),
    (EarlyJoinPairReceipts.route4260 3),
    (EarlyJoinPairReceipts.route4260 4),
    (EarlyJoinPairReceipts.route4260 5),
    (EarlyJoinPairReceipts.route4260 6),
    (EarlyJoinPairReceipts.route4260 7),
    (EarlyJoinPairReceipts.route4260 8),
    (EarlyJoinPairReceipts.route4260 9),
    (EarlyJoinPairReceipts.route4260 10),
    (EarlyJoinPairReceipts.route4260 11),
    (EarlyJoinPairReceipts.route4260 12),
    (EarlyJoinPairReceipts.route4260 13),
    (EarlyJoinPairReceipts.route4260 14),
    (EarlyJoinPairReceipts.route4260 15),
    (EarlyJoinPairReceipts.route4260 16),
    (EarlyJoinPairReceipts.route4260 17),
    (EarlyJoinPairReceipts.route4260 18),
    (EarlyJoinPairReceipts.route4260 19),
    (EarlyJoinPairReceipts.route4280 0),
    (EarlyJoinPairReceipts.route4280 1),
    (EarlyJoinPairReceipts.route4280 2),
    (EarlyJoinPairReceipts.route4280 3),
    (EarlyJoinPairReceipts.route4280 4),
    (EarlyJoinPairReceipts.route4280 5),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4286 EarlyJoinPairReceipts.check4286 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4287 EarlyJoinPairReceipts.check4287 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4288 EarlyJoinPairReceipts.check4288 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4289 EarlyJoinPairReceipts.check4289 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4290 EarlyJoinPairReceipts.check4290 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4291 EarlyJoinPairReceipts.check4291 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4292 EarlyJoinPairReceipts.check4292 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4293 EarlyJoinPairReceipts.check4293 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4294 EarlyJoinPairReceipts.check4294 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4295 EarlyJoinPairReceipts.check4295 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4296 EarlyJoinPairReceipts.check4296 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4297 EarlyJoinPairReceipts.check4297 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4298 EarlyJoinPairReceipts.check4298 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4299 EarlyJoinPairReceipts.check4299 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4300 EarlyJoinPairReceipts.check4300 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4301 EarlyJoinPairReceipts.check4301 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4302 EarlyJoinPairReceipts.check4302 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4303 EarlyJoinPairReceipts.check4303 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4304 EarlyJoinPairReceipts.check4304 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4305 EarlyJoinPairReceipts.check4305 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4306 EarlyJoinPairReceipts.check4306 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4307 EarlyJoinPairReceipts.check4307 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4308 EarlyJoinPairReceipts.check4308 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4309 EarlyJoinPairReceipts.check4309 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4310 EarlyJoinPairReceipts.check4310 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4311 EarlyJoinPairReceipts.check4311 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4312 EarlyJoinPairReceipts.check4312 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4313 EarlyJoinPairReceipts.check4313 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4314 EarlyJoinPairReceipts.check4314 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4315 EarlyJoinPairReceipts.check4315 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4316 EarlyJoinPairReceipts.check4316 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4317 EarlyJoinPairReceipts.check4317 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4318 EarlyJoinPairReceipts.check4318 (none),
    trivial⟩)
theorem case38: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ allAxes137
private def leaf138 := (EarlyJoinPairReceipts.route4320 13)
theorem case39: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf138
end Research6969.EarlyJoinHardFit5At030
end Z6969Source2964

-- Source: Research6969.PairReceipts220
section Z6969Source2965
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4400 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,4,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,37,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1079],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 36,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 32,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,15,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,52,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,4,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨64,654,12,2,51,some 51,0,some 0,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,4,separateWhole⟩]
private theorem paid4400 : EarlyJoinStockPairs.checked rows4400 = true := by decide +kernel
theorem route4400 (i : Fin 19) : (rows4400.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4400 i

def cell4418:EarlyJoinPairCell.Row:=⟨64,654,12,2,52,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test116,EarlyJoinMeasuredChoices.test117],[]⟩
theorem check4418:(cell4418.cap (4:Fin 18)).grade<cell4418.lowerGrade-cell4418.off:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2965

-- Source: Research6969.EarlyJoinHardFit5At040
section Z6969Source2966
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4320 12)
theorem case40: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4320 11)
theorem case41: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,17,some 18⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4320 10)
theorem case42: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4320 9)
theorem case43: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4320 8)
theorem case44: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4320 7)
theorem case45: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4320 6)
theorem case46: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4320 5)
theorem case47: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4400 5)
theorem case48: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4400 4)
theorem case49: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit5At040
end Z6969Source2966

-- Source: Research6969.PairReceipts217
section Z6969Source2967
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4340 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,57,some 57,4,some 4,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,5,some 5,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,6,some 6,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,7,some 7,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,8,some 8,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,9,some 9,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,10,some 10,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,11,some 11,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1774]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,12,some 12,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1775]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,13,some 13,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1776]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,14,some 14,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1777]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,15,some 15,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1778]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,16,some 16,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1779]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,17,some 17,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1780]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,18,some 18,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1781]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,19,some 19,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1782]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,20,some 20,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1783]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,21,some 21,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,22,some 22,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,23,some 23,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,4,markedAxisIntersection⟩]
private theorem paid4340 : EarlyJoinStockPairs.checked rows4340 = true := by decide +kernel
theorem route4340 (i : Fin 20) : (rows4340.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4340 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2967

-- Source: Research6969.PairReceipts218
section Z6969Source2968
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4360 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,57,some 57,24,some 24,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1787]⟩,4,markedAxisIntersection⟩]
private theorem paid4360 : EarlyJoinStockPairs.checked rows4360 = true := by decide +kernel
theorem route4360 (i : Fin 1) : (rows4360.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4360 i
def cell4361:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,25,some 25,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788]⟩
theorem check4361:(cell4361.cap (4:Fin 18)).grade<cell4361.lowerGrade-cell4361.off:=by decide +kernel
def cell4362:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,26,some 26,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4362:(cell4362.cap (4:Fin 18)).grade<cell4362.lowerGrade-cell4362.off:=by decide +kernel
def cell4363:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,27,some 27,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4363:(cell4363.cap (4:Fin 18)).grade<cell4363.lowerGrade-cell4363.off:=by decide +kernel
def cell4364:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,28,some 28,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1791]⟩
theorem check4364:(cell4364.cap (4:Fin 18)).grade<cell4364.lowerGrade-cell4364.off:=by decide +kernel
def cell4365:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,29,some 29,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4365:(cell4365.cap (4:Fin 18)).grade<cell4365.lowerGrade-cell4365.off:=by decide +kernel
def cell4366:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,30,some 30,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4366:(cell4366.cap (4:Fin 18)).grade<cell4366.lowerGrade-cell4366.off:=by decide +kernel
def cell4367:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,31,some 31,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4367:(cell4367.cap (4:Fin 18)).grade<cell4367.lowerGrade-cell4367.off:=by decide +kernel
def cell4368:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,32,some 32,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795]⟩
theorem check4368:(cell4368.cap (4:Fin 18)).grade<cell4368.lowerGrade-cell4368.off:=by decide +kernel
def cell4369:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,33,some 33,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4369:(cell4369.cap (4:Fin 18)).grade<cell4369.lowerGrade-cell4369.off:=by decide +kernel
def cell4370:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,34,some 34,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4370:(cell4370.cap (4:Fin 18)).grade<cell4370.lowerGrade-cell4370.off:=by decide +kernel
def cell4371:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,35,some 35,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798]⟩
theorem check4371:(cell4371.cap (4:Fin 18)).grade<cell4371.lowerGrade-cell4371.off:=by decide +kernel
def cell4372:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,36,some 36,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4372:(cell4372.cap (4:Fin 18)).grade<cell4372.lowerGrade-cell4372.off:=by decide +kernel
def cell4373:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,37,some 37,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4373:(cell4373.cap (4:Fin 18)).grade<cell4373.lowerGrade-cell4373.off:=by decide +kernel
def cell4374:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,38,some 38,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4374:(cell4374.cap (4:Fin 18)).grade<cell4374.lowerGrade-cell4374.off:=by decide +kernel
def cell4375:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,39,some 39,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802]⟩
theorem check4375:(cell4375.cap (4:Fin 18)).grade<cell4375.lowerGrade-cell4375.off:=by decide +kernel
def cell4376:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,40,some 40,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4376:(cell4376.cap (4:Fin 18)).grade<cell4376.lowerGrade-cell4376.off:=by decide +kernel
def cell4377:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,41,some 41,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4377:(cell4377.cap (4:Fin 18)).grade<cell4377.lowerGrade-cell4377.off:=by decide +kernel
def cell4378:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,42,some 42,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4378:(cell4378.cap (4:Fin 18)).grade<cell4378.lowerGrade-cell4378.off:=by decide +kernel
def cell4379:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,43,some 43,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4379:(cell4379.cap (4:Fin 18)).grade<cell4379.lowerGrade-cell4379.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2968

-- Source: Research6969.PairReceipts219
section Z6969Source2969
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4380:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,44,some 44,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4380:(cell4380.cap (4:Fin 18)).grade<cell4380.lowerGrade-cell4380.off:=by decide +kernel
def cell4381:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,45,some 45,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4381:(cell4381.cap (4:Fin 18)).grade<cell4381.lowerGrade-cell4381.off:=by decide +kernel
def cell4382:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,46,some 46,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4382:(cell4382.cap (4:Fin 18)).grade<cell4382.lowerGrade-cell4382.off:=by decide +kernel
def cell4383:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,47,some 47,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4383:(cell4383.cap (4:Fin 18)).grade<cell4383.lowerGrade-cell4383.off:=by decide +kernel
def cell4384:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,48,some 48,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4384:(cell4384.cap (4:Fin 18)).grade<cell4384.lowerGrade-cell4384.off:=by decide +kernel
def cell4385:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,49,some 49,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1812]⟩
theorem check4385:(cell4385.cap (4:Fin 18)).grade<cell4385.lowerGrade-cell4385.off:=by decide +kernel
def cell4386:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,50,some 50,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813]⟩
theorem check4386:(cell4386.cap (4:Fin 18)).grade<cell4386.lowerGrade-cell4386.off:=by decide +kernel
def cell4387:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,51,some 51,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4387:(cell4387.cap (4:Fin 18)).grade<cell4387.lowerGrade-cell4387.off:=by decide +kernel
def cell4388:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,52,some 52,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4388:(cell4388.cap (4:Fin 18)).grade<cell4388.lowerGrade-cell4388.off:=by decide +kernel
def cell4389:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,53,some 53,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1816]⟩
theorem check4389:(cell4389.cap (4:Fin 18)).grade<cell4389.lowerGrade-cell4389.off:=by decide +kernel
def cell4390:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,54,some 54,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check4390:(cell4390.cap (4:Fin 18)).grade<cell4390.lowerGrade-cell4390.off:=by decide +kernel
def cell4391:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,55,some 55,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1817]⟩
theorem check4391:(cell4391.cap (4:Fin 18)).grade<cell4391.lowerGrade-cell4391.off:=by decide +kernel
def cell4392:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,56,some 56,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819]⟩
theorem check4392:(cell4392.cap (4:Fin 18)).grade<cell4392.lowerGrade-cell4392.off:=by decide +kernel
def cell4393:EarlyJoinPairCell.Row:=⟨50,63,10,2,57,some 57,57,some 57,257319,[EarlyJoinMeasuredChoices.test79],[EarlyJoinAxisChoices.test1819,EarlyJoinAxisChoices.test1820]⟩
theorem check4393:(cell4393.cap (4:Fin 18)).grade<cell4393.lowerGrade-cell4393.off:=by decide +kernel
private def rows4394 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,53,some 56,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test71],[]⟩,4,⟨(.node 8035298583173183),.intersection,.impossible,285209⟩⟩,
  ⟨⟨50,63,10,2,53,some 56,0,none,285209,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test111],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test50],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test44],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,4,surfaceIntersection⟩]
private theorem paid4394 : EarlyJoinStockPairs.checked rows4394 = true := by decide +kernel
theorem route4394 (i : Fin 6) : (rows4394.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4394 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2969

-- Source: Research6969.EarlyJoinHardFit5At050
section Z6969Source2970
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4400 3)
theorem case50: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4400 2)
theorem case51: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4400 0)
private def leaf3 := (EarlyJoinPairReceipts.route4400 1)
private def weight4 := EarlyJoinPairRoute.weight 302619 leaf2 leaf3
theorem case52: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight4
private def leaf5 := (EarlyJoinPairReceipts.route4394 5)
theorem case53: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4394 4)
theorem case54: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4394 3)
theorem case55: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4394 2)
theorem case56: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,49,some 52⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4394 0)
private def leaf10 := (EarlyJoinPairReceipts.route4394 1)
private def weight11 := EarlyJoinPairRoute.weight 285209 leaf9 leaf10
theorem case57: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,53,some 56⟩:=EarlyJoinPairRoute.start _ weight11
private theorem allAxes127:EarlyJoinPairRoute.Done (4:Fin 18) ⟨⟨50,63,10,2,57,some 57⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 57 ⟨
    (EarlyJoinPairReceipts.route4320 16),
    (EarlyJoinPairReceipts.route4320 17),
    (EarlyJoinPairReceipts.route4320 18),
    (EarlyJoinPairReceipts.route4320 19),
    (EarlyJoinPairReceipts.route4340 0),
    (EarlyJoinPairReceipts.route4340 1),
    (EarlyJoinPairReceipts.route4340 2),
    (EarlyJoinPairReceipts.route4340 3),
    (EarlyJoinPairReceipts.route4340 4),
    (EarlyJoinPairReceipts.route4340 5),
    (EarlyJoinPairReceipts.route4340 6),
    (EarlyJoinPairReceipts.route4340 7),
    (EarlyJoinPairReceipts.route4340 8),
    (EarlyJoinPairReceipts.route4340 9),
    (EarlyJoinPairReceipts.route4340 10),
    (EarlyJoinPairReceipts.route4340 11),
    (EarlyJoinPairReceipts.route4340 12),
    (EarlyJoinPairReceipts.route4340 13),
    (EarlyJoinPairReceipts.route4340 14),
    (EarlyJoinPairReceipts.route4340 15),
    (EarlyJoinPairReceipts.route4340 16),
    (EarlyJoinPairReceipts.route4340 17),
    (EarlyJoinPairReceipts.route4340 18),
    (EarlyJoinPairReceipts.route4340 19),
    (EarlyJoinPairReceipts.route4360 0),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4361 EarlyJoinPairReceipts.check4361 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4362 EarlyJoinPairReceipts.check4362 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4363 EarlyJoinPairReceipts.check4363 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4364 EarlyJoinPairReceipts.check4364 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4365 EarlyJoinPairReceipts.check4365 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4366 EarlyJoinPairReceipts.check4366 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4367 EarlyJoinPairReceipts.check4367 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4368 EarlyJoinPairReceipts.check4368 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4369 EarlyJoinPairReceipts.check4369 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4370 EarlyJoinPairReceipts.check4370 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4371 EarlyJoinPairReceipts.check4371 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4372 EarlyJoinPairReceipts.check4372 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4373 EarlyJoinPairReceipts.check4373 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4374 EarlyJoinPairReceipts.check4374 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4375 EarlyJoinPairReceipts.check4375 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4376 EarlyJoinPairReceipts.check4376 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4377 EarlyJoinPairReceipts.check4377 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4378 EarlyJoinPairReceipts.check4378 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4379 EarlyJoinPairReceipts.check4379 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4380 EarlyJoinPairReceipts.check4380 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4381 EarlyJoinPairReceipts.check4381 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4382 EarlyJoinPairReceipts.check4382 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4383 EarlyJoinPairReceipts.check4383 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4384 EarlyJoinPairReceipts.check4384 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4385 EarlyJoinPairReceipts.check4385 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4386 EarlyJoinPairReceipts.check4386 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4387 EarlyJoinPairReceipts.check4387 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4388 EarlyJoinPairReceipts.check4388 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4389 EarlyJoinPairReceipts.check4389 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4390 EarlyJoinPairReceipts.check4390 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4391 EarlyJoinPairReceipts.check4391 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4392 EarlyJoinPairReceipts.check4392 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4393 EarlyJoinPairReceipts.check4393 (none),
    trivial⟩)
theorem case58: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,57,some 57⟩:=EarlyJoinPairRoute.start _ allAxes127
private def leaf128 := (EarlyJoinPairReceipts.route4320 14)
private def leaf129 := (EarlyJoinPairReceipts.route4320 15)
private def weight130 := EarlyJoinPairRoute.weight 283522 leaf128 leaf129
theorem case59: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,58,some 58⟩:=EarlyJoinPairRoute.start _ weight130
end Research6969.EarlyJoinHardFit5At050
end Z6969Source2970

-- Source: Research6969.EarlyJoinHardFit5At060
section Z6969Source2971
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4400 16)
theorem case60: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4400 15)
theorem case61: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4400 14)
theorem case62: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,15,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4400 13)
theorem case63: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,17,some 18⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4400 12)
theorem case64: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4400 11)
theorem case65: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4400 10)
theorem case66: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4400 9)
theorem case67: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4400 8)
theorem case68: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,29,some 32⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4400 7)
theorem case69: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit5At060
end Z6969Source2971
