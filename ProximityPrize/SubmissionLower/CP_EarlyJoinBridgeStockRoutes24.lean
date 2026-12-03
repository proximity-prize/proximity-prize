import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes23
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts213
section Z6969Source2960
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4260 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1774]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1775]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1776]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1777]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1778]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1779]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1780]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1781]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1782]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1783]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1784]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1785]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1786]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1787]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788]⟩,4,markedAxisIntersection⟩]
private theorem paid4260 : EarlyJoinBridgeStockPairs.checked rows4260 = true := by decide +kernel
theorem route4260 (i : Fin 20) : (rows4260.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4260 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2960

-- Source: Research6969.PairReceipts214
section Z6969Source2961
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4280 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,49,some 64,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩,4,markedAxisIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩,4,markedAxisIntersection⟩]
private theorem paid4280 : EarlyJoinBridgeStockPairs.checked rows4280 = true := by decide +kernel
theorem route4280 (i : Fin 6) : (rows4280.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4280 i

def cell4286:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4286:(cell4286.cap (4:Fin 18)).grade<cell4286.lowerGrade-cell4286.off:=by decide +kernel
def cell4287:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4287:(cell4287.cap (4:Fin 18)).grade<cell4287.lowerGrade-cell4287.off:=by decide +kernel
def cell4288:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4288:(cell4288.cap (4:Fin 18)).grade<cell4288.lowerGrade-cell4288.off:=by decide +kernel
def cell4289:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4289:(cell4289.cap (4:Fin 18)).grade<cell4289.lowerGrade-cell4289.off:=by decide +kernel
def cell4290:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4290:(cell4290.cap (4:Fin 18)).grade<cell4290.lowerGrade-cell4290.off:=by decide +kernel
def cell4291:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4291:(cell4291.cap (4:Fin 18)).grade<cell4291.lowerGrade-cell4291.off:=by decide +kernel
def cell4292:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4292:(cell4292.cap (4:Fin 18)).grade<cell4292.lowerGrade-cell4292.off:=by decide +kernel
def cell4293:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4293:(cell4293.cap (4:Fin 18)).grade<cell4293.lowerGrade-cell4293.off:=by decide +kernel
def cell4294:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4294:(cell4294.cap (4:Fin 18)).grade<cell4294.lowerGrade-cell4294.off:=by decide +kernel
def cell4295:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4295:(cell4295.cap (4:Fin 18)).grade<cell4295.lowerGrade-cell4295.off:=by decide +kernel
def cell4296:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4296:(cell4296.cap (4:Fin 18)).grade<cell4296.lowerGrade-cell4296.off:=by decide +kernel
def cell4297:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4297:(cell4297.cap (4:Fin 18)).grade<cell4297.lowerGrade-cell4297.off:=by decide +kernel
def cell4298:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4298:(cell4298.cap (4:Fin 18)).grade<cell4298.lowerGrade-cell4298.off:=by decide +kernel
def cell4299:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4299:(cell4299.cap (4:Fin 18)).grade<cell4299.lowerGrade-cell4299.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2961

-- Source: Research6969.PairReceipts215
section Z6969Source2962
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4300:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4300:(cell4300.cap (4:Fin 18)).grade<cell4300.lowerGrade-cell4300.off:=by decide +kernel
def cell4301:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4301:(cell4301.cap (4:Fin 18)).grade<cell4301.lowerGrade-cell4301.off:=by decide +kernel
def cell4302:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4302:(cell4302.cap (4:Fin 18)).grade<cell4302.lowerGrade-cell4302.off:=by decide +kernel
def cell4303:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4303:(cell4303.cap (4:Fin 18)).grade<cell4303.lowerGrade-cell4303.off:=by decide +kernel
def cell4304:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4304:(cell4304.cap (4:Fin 18)).grade<cell4304.lowerGrade-cell4304.off:=by decide +kernel
def cell4305:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4305:(cell4305.cap (4:Fin 18)).grade<cell4305.lowerGrade-cell4305.off:=by decide +kernel
def cell4306:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,52,some 52,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4306:(cell4306.cap (4:Fin 18)).grade<cell4306.lowerGrade-cell4306.off:=by decide +kernel
def cell4307:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,53,some 53,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1816]⟩
theorem check4307:(cell4307.cap (4:Fin 18)).grade<cell4307.lowerGrade-cell4307.off:=by decide +kernel
def cell4308:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check4308:(cell4308.cap (4:Fin 18)).grade<cell4308.lowerGrade-cell4308.off:=by decide +kernel
def cell4309:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,55,some 55,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check4309:(cell4309.cap (4:Fin 18)).grade<cell4309.lowerGrade-cell4309.off:=by decide +kernel
def cell4310:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,56,some 56,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819]⟩
theorem check4310:(cell4310.cap (4:Fin 18)).grade<cell4310.lowerGrade-cell4310.off:=by decide +kernel
def cell4311:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,57,some 57,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4311:(cell4311.cap (4:Fin 18)).grade<cell4311.lowerGrade-cell4311.off:=by decide +kernel
def cell4312:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,58,some 58,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4312:(cell4312.cap (4:Fin 18)).grade<cell4312.lowerGrade-cell4312.off:=by decide +kernel
def cell4313:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,59,some 59,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4313:(cell4313.cap (4:Fin 18)).grade<cell4313.lowerGrade-cell4313.off:=by decide +kernel
def cell4314:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,60,some 60,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4314:(cell4314.cap (4:Fin 18)).grade<cell4314.lowerGrade-cell4314.off:=by decide +kernel
def cell4315:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,61,some 61,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4315:(cell4315.cap (4:Fin 18)).grade<cell4315.lowerGrade-cell4315.off:=by decide +kernel
def cell4316:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,62,some 62,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4316:(cell4316.cap (4:Fin 18)).grade<cell4316.lowerGrade-cell4316.off:=by decide +kernel
def cell4317:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,63,some 63,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4317:(cell4317.cap (4:Fin 18)).grade<cell4317.lowerGrade-cell4317.off:=by decide +kernel
def cell4318:EarlyJoinBridgePairCell.Row:=⟨41,49,9,2,49,some 64,64,some 64,257277,[EarlyJoinBridgeMeasuredChoices.test62],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4318:(cell4318.cap (4:Fin 18)).grade<cell4318.lowerGrade-cell4318.off:=by decide +kernel
private def rows4319 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩]
private theorem paid4319 : EarlyJoinBridgeStockPairs.checked rows4319 = true := by decide +kernel
theorem route4319 (i : Fin 1) : (rows4319.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4319 i
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2962

-- Source: Research6969.PairReceipts216
section Z6969Source2963
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4320 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨41,49,9,2,21,some 24,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,13,some 16,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,4,some 8,0,none,257277,[],[]⟩,4,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,3,49,some 64,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1143],[]⟩,4,markedIntersection⟩,
  ⟨⟨41,49,9,3,41,some 48,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1133],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,25,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,19,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test81],[]⟩,4,⟨(.node 8037587468881257),.intersection,.impossible,283480⟩⟩,
  ⟨⟨50,63,10,2,58,some 58,0,none,283480,[EarlyJoinBridgeMeasuredChoices.test106,EarlyJoinBridgeMeasuredChoices.test107],[]⟩,4,markedIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩]
private theorem paid4320 : EarlyJoinBridgeStockPairs.checked rows4320 = true := by decide +kernel
theorem route4320 (i : Fin 20) : (rows4320.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4320 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2963

-- Source: Research6969.EarlyJoinBridgeHardFit5At030
section Z6969Source2964
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4240 8)
theorem case30: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4240 7)
theorem case31: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4320 4)
theorem case32: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4320 3)
theorem case33: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4320 2)
theorem case34: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4320 1)
theorem case35: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4320 0)
theorem case36: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4319 0)
theorem case37: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private theorem allAxes137:EarlyJoinBridgePairRoute.Done (4:Fin 18) ⟨⟨41,49,9,2,49,some 64⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 64 ⟨
    (EarlyJoinBridgePairReceipts.route4240 14),
    (EarlyJoinBridgePairReceipts.route4240 15),
    (EarlyJoinBridgePairReceipts.route4240 16),
    (EarlyJoinBridgePairReceipts.route4240 17),
    (EarlyJoinBridgePairReceipts.route4240 18),
    (EarlyJoinBridgePairReceipts.route4240 19),
    (EarlyJoinBridgePairReceipts.route4260 0),
    (EarlyJoinBridgePairReceipts.route4260 1),
    (EarlyJoinBridgePairReceipts.route4260 2),
    (EarlyJoinBridgePairReceipts.route4260 3),
    (EarlyJoinBridgePairReceipts.route4260 4),
    (EarlyJoinBridgePairReceipts.route4260 5),
    (EarlyJoinBridgePairReceipts.route4260 6),
    (EarlyJoinBridgePairReceipts.route4260 7),
    (EarlyJoinBridgePairReceipts.route4260 8),
    (EarlyJoinBridgePairReceipts.route4260 9),
    (EarlyJoinBridgePairReceipts.route4260 10),
    (EarlyJoinBridgePairReceipts.route4260 11),
    (EarlyJoinBridgePairReceipts.route4260 12),
    (EarlyJoinBridgePairReceipts.route4260 13),
    (EarlyJoinBridgePairReceipts.route4260 14),
    (EarlyJoinBridgePairReceipts.route4260 15),
    (EarlyJoinBridgePairReceipts.route4260 16),
    (EarlyJoinBridgePairReceipts.route4260 17),
    (EarlyJoinBridgePairReceipts.route4260 18),
    (EarlyJoinBridgePairReceipts.route4260 19),
    (EarlyJoinBridgePairReceipts.route4280 0),
    (EarlyJoinBridgePairReceipts.route4280 1),
    (EarlyJoinBridgePairReceipts.route4280 2),
    (EarlyJoinBridgePairReceipts.route4280 3),
    (EarlyJoinBridgePairReceipts.route4280 4),
    (EarlyJoinBridgePairReceipts.route4280 5),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4286 EarlyJoinBridgePairReceipts.check4286 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4287 EarlyJoinBridgePairReceipts.check4287 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4288 EarlyJoinBridgePairReceipts.check4288 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4289 EarlyJoinBridgePairReceipts.check4289 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4290 EarlyJoinBridgePairReceipts.check4290 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4291 EarlyJoinBridgePairReceipts.check4291 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4292 EarlyJoinBridgePairReceipts.check4292 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4293 EarlyJoinBridgePairReceipts.check4293 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4294 EarlyJoinBridgePairReceipts.check4294 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4295 EarlyJoinBridgePairReceipts.check4295 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4296 EarlyJoinBridgePairReceipts.check4296 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4297 EarlyJoinBridgePairReceipts.check4297 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4298 EarlyJoinBridgePairReceipts.check4298 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4299 EarlyJoinBridgePairReceipts.check4299 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4300 EarlyJoinBridgePairReceipts.check4300 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4301 EarlyJoinBridgePairReceipts.check4301 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4302 EarlyJoinBridgePairReceipts.check4302 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4303 EarlyJoinBridgePairReceipts.check4303 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4304 EarlyJoinBridgePairReceipts.check4304 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4305 EarlyJoinBridgePairReceipts.check4305 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4306 EarlyJoinBridgePairReceipts.check4306 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4307 EarlyJoinBridgePairReceipts.check4307 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4308 EarlyJoinBridgePairReceipts.check4308 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4309 EarlyJoinBridgePairReceipts.check4309 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4310 EarlyJoinBridgePairReceipts.check4310 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4311 EarlyJoinBridgePairReceipts.check4311 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4312 EarlyJoinBridgePairReceipts.check4312 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4313 EarlyJoinBridgePairReceipts.check4313 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4314 EarlyJoinBridgePairReceipts.check4314 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4315 EarlyJoinBridgePairReceipts.check4315 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4316 EarlyJoinBridgePairReceipts.check4316 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4317 EarlyJoinBridgePairReceipts.check4317 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4318 EarlyJoinBridgePairReceipts.check4318 (none),
    trivial⟩)
theorem case38: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ allAxes137
private def leaf138 := (EarlyJoinBridgePairReceipts.route4320 13)
theorem case39: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf138
end Research6969.EarlyJoinBridgeHardFit5At030
end Z6969Source2964

-- Source: Research6969.PairReceipts220
section Z6969Source2965
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4400 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,4,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test166],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,37,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 36,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,29,some 32,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,23,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 22,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,19,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,15,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test797],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨64,654,12,2,52,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test69],[]⟩,4,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨64,654,12,2,51,some 51,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩]
private theorem paid4400 : EarlyJoinBridgeStockPairs.checked rows4400 = true := by decide +kernel
theorem route4400 (i : Fin 19) : (rows4400.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4400 i

def cell4418:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,52,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test116,EarlyJoinBridgeMeasuredChoices.test117],[]⟩
theorem check4418:(cell4418.cap (4:Fin 18)).grade<cell4418.lowerGrade-cell4418.off:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2965

-- Source: Research6969.EarlyJoinBridgeHardFit5At040
section Z6969Source2966
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4320 12)
theorem case40: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4320 11)
theorem case41: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,17,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4320 10)
theorem case42: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,19,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4320 9)
theorem case43: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4320 8)
theorem case44: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4320 7)
theorem case45: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4320 6)
theorem case46: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4320 5)
theorem case47: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨41,49,9,3,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4400 5)
theorem case48: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4400 4)
theorem case49: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit5At040
end Z6969Source2966

-- Source: Research6969.PairReceipts217
section Z6969Source2967
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4340 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,57,some 57,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1774]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1775]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1776]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1777]⟩,4,separateIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1778]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1779]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1780]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1781]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1782]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1783]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1784]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩,4,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,57,some 57,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩,4,markedAxisIntersection⟩]
private theorem paid4340 : EarlyJoinBridgeStockPairs.checked rows4340 = true := by decide +kernel
theorem route4340 (i : Fin 20) : (rows4340.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4340 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2967

-- Source: Research6969.PairReceipts218
section Z6969Source2968
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4360 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,57,some 57,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1787]⟩,4,markedAxisIntersection⟩]
private theorem paid4360 : EarlyJoinBridgeStockPairs.checked rows4360 = true := by decide +kernel
theorem route4360 (i : Fin 1) : (rows4360.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4360 i
def cell4361:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4361:(cell4361.cap (4:Fin 18)).grade<cell4361.lowerGrade-cell4361.off:=by decide +kernel
def cell4362:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4362:(cell4362.cap (4:Fin 18)).grade<cell4362.lowerGrade-cell4362.off:=by decide +kernel
def cell4363:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4363:(cell4363.cap (4:Fin 18)).grade<cell4363.lowerGrade-cell4363.off:=by decide +kernel
def cell4364:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4364:(cell4364.cap (4:Fin 18)).grade<cell4364.lowerGrade-cell4364.off:=by decide +kernel
def cell4365:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4365:(cell4365.cap (4:Fin 18)).grade<cell4365.lowerGrade-cell4365.off:=by decide +kernel
def cell4366:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4366:(cell4366.cap (4:Fin 18)).grade<cell4366.lowerGrade-cell4366.off:=by decide +kernel
def cell4367:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4367:(cell4367.cap (4:Fin 18)).grade<cell4367.lowerGrade-cell4367.off:=by decide +kernel
def cell4368:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4368:(cell4368.cap (4:Fin 18)).grade<cell4368.lowerGrade-cell4368.off:=by decide +kernel
def cell4369:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4369:(cell4369.cap (4:Fin 18)).grade<cell4369.lowerGrade-cell4369.off:=by decide +kernel
def cell4370:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4370:(cell4370.cap (4:Fin 18)).grade<cell4370.lowerGrade-cell4370.off:=by decide +kernel
def cell4371:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4371:(cell4371.cap (4:Fin 18)).grade<cell4371.lowerGrade-cell4371.off:=by decide +kernel
def cell4372:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4372:(cell4372.cap (4:Fin 18)).grade<cell4372.lowerGrade-cell4372.off:=by decide +kernel
def cell4373:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4373:(cell4373.cap (4:Fin 18)).grade<cell4373.lowerGrade-cell4373.off:=by decide +kernel
def cell4374:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4374:(cell4374.cap (4:Fin 18)).grade<cell4374.lowerGrade-cell4374.off:=by decide +kernel
def cell4375:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4375:(cell4375.cap (4:Fin 18)).grade<cell4375.lowerGrade-cell4375.off:=by decide +kernel
def cell4376:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4376:(cell4376.cap (4:Fin 18)).grade<cell4376.lowerGrade-cell4376.off:=by decide +kernel
def cell4377:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4377:(cell4377.cap (4:Fin 18)).grade<cell4377.lowerGrade-cell4377.off:=by decide +kernel
def cell4378:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4378:(cell4378.cap (4:Fin 18)).grade<cell4378.lowerGrade-cell4378.off:=by decide +kernel
def cell4379:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4379:(cell4379.cap (4:Fin 18)).grade<cell4379.lowerGrade-cell4379.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2968

-- Source: Research6969.PairReceipts219
section Z6969Source2969
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4380:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4380:(cell4380.cap (4:Fin 18)).grade<cell4380.lowerGrade-cell4380.off:=by decide +kernel
def cell4381:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4381:(cell4381.cap (4:Fin 18)).grade<cell4381.lowerGrade-cell4381.off:=by decide +kernel
def cell4382:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4382:(cell4382.cap (4:Fin 18)).grade<cell4382.lowerGrade-cell4382.off:=by decide +kernel
def cell4383:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4383:(cell4383.cap (4:Fin 18)).grade<cell4383.lowerGrade-cell4383.off:=by decide +kernel
def cell4384:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4384:(cell4384.cap (4:Fin 18)).grade<cell4384.lowerGrade-cell4384.off:=by decide +kernel
def cell4385:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4385:(cell4385.cap (4:Fin 18)).grade<cell4385.lowerGrade-cell4385.off:=by decide +kernel
def cell4386:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4386:(cell4386.cap (4:Fin 18)).grade<cell4386.lowerGrade-cell4386.off:=by decide +kernel
def cell4387:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4387:(cell4387.cap (4:Fin 18)).grade<cell4387.lowerGrade-cell4387.off:=by decide +kernel
def cell4388:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,52,some 52,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4388:(cell4388.cap (4:Fin 18)).grade<cell4388.lowerGrade-cell4388.off:=by decide +kernel
def cell4389:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,53,some 53,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1816]⟩
theorem check4389:(cell4389.cap (4:Fin 18)).grade<cell4389.lowerGrade-cell4389.off:=by decide +kernel
def cell4390:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,54,some 54,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check4390:(cell4390.cap (4:Fin 18)).grade<cell4390.lowerGrade-cell4390.off:=by decide +kernel
def cell4391:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,55,some 55,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1817]⟩
theorem check4391:(cell4391.cap (4:Fin 18)).grade<cell4391.lowerGrade-cell4391.off:=by decide +kernel
def cell4392:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,56,some 56,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819]⟩
theorem check4392:(cell4392.cap (4:Fin 18)).grade<cell4392.lowerGrade-cell4392.off:=by decide +kernel
def cell4393:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,57,some 57,57,some 57,257277,[EarlyJoinBridgeMeasuredChoices.test79],[EarlyJoinBridgeAxisChoices.test1819,EarlyJoinBridgeAxisChoices.test1820]⟩
theorem check4393:(cell4393.cap (4:Fin 18)).grade<cell4393.lowerGrade-cell4393.off:=by decide +kernel
private def rows4394 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,53,some 56,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test71],[]⟩,4,⟨(.node 8037848320214368),.intersection,.impossible,285167⟩⟩,
  ⟨⟨50,63,10,2,53,some 56,0,none,285167,[EarlyJoinBridgeMeasuredChoices.test70,EarlyJoinBridgeMeasuredChoices.test111],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,49,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,41,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test50],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,33,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test44],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,4,surfaceIntersection⟩]
private theorem paid4394 : EarlyJoinBridgeStockPairs.checked rows4394 = true := by decide +kernel
theorem route4394 (i : Fin 6) : (rows4394.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4394 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2969

-- Source: Research6969.EarlyJoinBridgeHardFit5At050
section Z6969Source2970
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At050
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4400 3)
theorem case50: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4400 2)
theorem case51: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4400 0)
private def leaf3 := (EarlyJoinBridgePairReceipts.route4400 1)
private def weight4 := EarlyJoinBridgePairRoute.weight 302577 leaf2 leaf3
theorem case52: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4394 5)
theorem case53: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4394 4)
theorem case54: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,33,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4394 3)
theorem case55: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4394 2)
theorem case56: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,49,some 52⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4394 0)
private def leaf10 := (EarlyJoinBridgePairReceipts.route4394 1)
private def weight11 := EarlyJoinBridgePairRoute.weight 285167 leaf9 leaf10
theorem case57: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,53,some 56⟩:=EarlyJoinBridgePairRoute.start _ weight11
private theorem allAxes127:EarlyJoinBridgePairRoute.Done (4:Fin 18) ⟨⟨50,63,10,2,57,some 57⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 57 ⟨
    (EarlyJoinBridgePairReceipts.route4320 16),
    (EarlyJoinBridgePairReceipts.route4320 17),
    (EarlyJoinBridgePairReceipts.route4320 18),
    (EarlyJoinBridgePairReceipts.route4320 19),
    (EarlyJoinBridgePairReceipts.route4340 0),
    (EarlyJoinBridgePairReceipts.route4340 1),
    (EarlyJoinBridgePairReceipts.route4340 2),
    (EarlyJoinBridgePairReceipts.route4340 3),
    (EarlyJoinBridgePairReceipts.route4340 4),
    (EarlyJoinBridgePairReceipts.route4340 5),
    (EarlyJoinBridgePairReceipts.route4340 6),
    (EarlyJoinBridgePairReceipts.route4340 7),
    (EarlyJoinBridgePairReceipts.route4340 8),
    (EarlyJoinBridgePairReceipts.route4340 9),
    (EarlyJoinBridgePairReceipts.route4340 10),
    (EarlyJoinBridgePairReceipts.route4340 11),
    (EarlyJoinBridgePairReceipts.route4340 12),
    (EarlyJoinBridgePairReceipts.route4340 13),
    (EarlyJoinBridgePairReceipts.route4340 14),
    (EarlyJoinBridgePairReceipts.route4340 15),
    (EarlyJoinBridgePairReceipts.route4340 16),
    (EarlyJoinBridgePairReceipts.route4340 17),
    (EarlyJoinBridgePairReceipts.route4340 18),
    (EarlyJoinBridgePairReceipts.route4340 19),
    (EarlyJoinBridgePairReceipts.route4360 0),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4361 EarlyJoinBridgePairReceipts.check4361 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4362 EarlyJoinBridgePairReceipts.check4362 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4363 EarlyJoinBridgePairReceipts.check4363 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4364 EarlyJoinBridgePairReceipts.check4364 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4365 EarlyJoinBridgePairReceipts.check4365 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4366 EarlyJoinBridgePairReceipts.check4366 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4367 EarlyJoinBridgePairReceipts.check4367 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4368 EarlyJoinBridgePairReceipts.check4368 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4369 EarlyJoinBridgePairReceipts.check4369 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4370 EarlyJoinBridgePairReceipts.check4370 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4371 EarlyJoinBridgePairReceipts.check4371 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4372 EarlyJoinBridgePairReceipts.check4372 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4373 EarlyJoinBridgePairReceipts.check4373 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4374 EarlyJoinBridgePairReceipts.check4374 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4375 EarlyJoinBridgePairReceipts.check4375 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4376 EarlyJoinBridgePairReceipts.check4376 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4377 EarlyJoinBridgePairReceipts.check4377 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4378 EarlyJoinBridgePairReceipts.check4378 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4379 EarlyJoinBridgePairReceipts.check4379 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4380 EarlyJoinBridgePairReceipts.check4380 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4381 EarlyJoinBridgePairReceipts.check4381 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4382 EarlyJoinBridgePairReceipts.check4382 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4383 EarlyJoinBridgePairReceipts.check4383 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4384 EarlyJoinBridgePairReceipts.check4384 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4385 EarlyJoinBridgePairReceipts.check4385 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4386 EarlyJoinBridgePairReceipts.check4386 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4387 EarlyJoinBridgePairReceipts.check4387 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4388 EarlyJoinBridgePairReceipts.check4388 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4389 EarlyJoinBridgePairReceipts.check4389 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4390 EarlyJoinBridgePairReceipts.check4390 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4391 EarlyJoinBridgePairReceipts.check4391 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4392 EarlyJoinBridgePairReceipts.check4392 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4393 EarlyJoinBridgePairReceipts.check4393 (none),
    trivial⟩)
theorem case58: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,57,some 57⟩:=EarlyJoinBridgePairRoute.start _ allAxes127
private def leaf128 := (EarlyJoinBridgePairReceipts.route4320 14)
private def leaf129 := (EarlyJoinBridgePairReceipts.route4320 15)
private def weight130 := EarlyJoinBridgePairRoute.weight 283480 leaf128 leaf129
theorem case59: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,2,58,some 58⟩:=EarlyJoinBridgePairRoute.start _ weight130
end Research6969.EarlyJoinBridgeHardFit5At050
end Z6969Source2970

-- Source: Research6969.EarlyJoinBridgeHardFit5At060
section Z6969Source2971
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4400 16)
theorem case60: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4400 15)
theorem case61: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4400 14)
theorem case62: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,15,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4400 13)
theorem case63: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,17,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4400 12)
theorem case64: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,19,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4400 11)
theorem case65: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4400 10)
theorem case66: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4400 9)
theorem case67: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4400 8)
theorem case68: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4400 7)
theorem case69: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit5At060
end Z6969Source2971

-- Source: Research6969.PairReceipts226
section Z6969Source2972
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4520:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4520:(cell4520.cap (4:Fin 18)).grade<cell4520.lowerGrade-cell4520.off:=by decide +kernel
def cell4521:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4521:(cell4521.cap (4:Fin 18)).grade<cell4521.lowerGrade-cell4521.off:=by decide +kernel
private def rows4522 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 49,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,⟨(.node 8040237412336816),.intersection,.impossible,290608⟩⟩,
  ⟨⟨64,654,12,2,49,some 49,0,none,290608,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test120],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test61],[]⟩,4,⟨(.node 30268515783660603),.intersection,.impossible,303832⟩⟩,
  ⟨⟨64,654,12,2,48,some 48,0,none,303832,[EarlyJoinBridgeMeasuredChoices.test170,EarlyJoinBridgeMeasuredChoices.test191],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,47,some 47,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test57,EarlyJoinBridgeMeasuredChoices.test58],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,45,some 46,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test55,EarlyJoinBridgeMeasuredChoices.test56],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,41,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,4,⟨(.node 8042552035299629),.intersection,.impossible,294050⟩⟩,
  ⟨⟨64,654,12,2,41,some 43,0,none,294050,[EarlyJoinBridgeMeasuredChoices.test140],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,44,some 44,0,none,294050,[EarlyJoinBridgeMeasuredChoices.test142],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,4,⟨(.node 8044989044962216),.intersection,.impossible,296537⟩⟩,
  ⟨⟨64,654,12,2,37,some 40,0,none,296537,[EarlyJoinBridgeMeasuredChoices.test158],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,4,⟨(.node 8048174067813451),.intersection,.impossible,298787⟩⟩,
  ⟨⟨64,654,12,2,33,some 35,0,none,298787,[EarlyJoinBridgeMeasuredChoices.test161],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,36,some 36,0,some 13,298787,[EarlyJoinBridgeMeasuredChoices.test161],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,36,some 36,14,some 19,298787,[EarlyJoinBridgeMeasuredChoices.test161],[EarlyJoinBridgeAxisChoices.test1777]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,36,some 36,20,some 36,298787,[],[EarlyJoinBridgeAxisChoices.test1783]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,4,⟨(.node 8052473072710244),.intersection,.impossible,300800⟩⟩,
  ⟨⟨64,654,12,2,29,some 32,0,none,300800,[EarlyJoinBridgeMeasuredChoices.test164,EarlyJoinBridgeMeasuredChoices.test165],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test37],[]⟩,4,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨64,654,12,2,27,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test168,EarlyJoinBridgeMeasuredChoices.test169],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,4,⟨(.node 8066455423319456),.intersection,.impossible,303376⟩⟩,
  ⟨⟨64,654,12,2,25,some 26,0,none,303376,[EarlyJoinBridgeMeasuredChoices.test167,EarlyJoinBridgeMeasuredChoices.test172],[]⟩,4,surfaceWhole⟩]
private theorem paid4522 : EarlyJoinBridgeStockPairs.checked rows4522 = true := by decide +kernel
theorem route4522 (i : Fin 22) : (rows4522.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4522 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2972

-- Source: Research6969.PairReceipts227
section Z6969Source2973
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4540 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29,EarlyJoinBridgeMeasuredChoices.test32],[]⟩,4,⟨(.node 30786469546942771),.intersection,.impossible,307232⟩⟩,
  ⟨⟨64,654,12,2,23,some 24,0,none,307232,[EarlyJoinBridgeMeasuredChoices.test900425],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test26],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,17,some 20,0,none,257277,[],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,13,some 16,0,none,257277,[],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,9,some 12,0,none,257277,[],[]⟩,4,surfaceWhole⟩,
  ⟨⟨64,654,12,2,4,some 8,0,none,257277,[],[]⟩,4,⟨.surface,.whole,.surface,0⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,5,surfaceIntersection⟩]
private theorem paid4540 : EarlyJoinBridgeStockPairs.checked rows4540 = true := by decide +kernel
theorem route4540 (i : Fin 20) : (rows4540.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4540 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2973

-- Source: Research6969.EarlyJoinBridgeHardFit5At070
section Z6969Source2974
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4400 6)
theorem case70: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨50,63,10,3,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4540 6)
theorem case71: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4540 5)
theorem case72: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4540 4)
theorem case73: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4540 3)
theorem case74: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4540 2)
theorem case75: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4540 0)
private def leaf7 := (EarlyJoinBridgePairReceipts.route4540 1)
private def weight8 := EarlyJoinBridgePairRoute.weight 307232 leaf6 leaf7
theorem case76: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4522 20)
private def leaf10 := (EarlyJoinBridgePairReceipts.route4522 21)
private def weight11 := EarlyJoinBridgePairRoute.weight 303376 leaf9 leaf10
theorem case77: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ weight11
private def leaf12 := (EarlyJoinBridgePairReceipts.route4522 18)
private def leaf13 := (EarlyJoinBridgePairReceipts.route4522 19)
private def weight14 := EarlyJoinBridgePairRoute.weight 302577 leaf12 leaf13
theorem case78: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight14
private def leaf15 := (EarlyJoinBridgePairReceipts.route4522 16)
private def leaf16 := (EarlyJoinBridgePairReceipts.route4522 17)
private def weight17 := EarlyJoinBridgePairRoute.weight 300800 leaf15 leaf16
theorem case79: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ weight17
end Research6969.EarlyJoinBridgeHardFit5At070
end Z6969Source2974

-- Source: Research6969.PairReceipts221
section Z6969Source2975
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4420 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,51,some 51,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1774]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1775]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1776]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1777]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1778]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1779]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1780]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1781]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1782]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1783]⟩,4,markedAxisWhole⟩]
private theorem paid4420 : EarlyJoinBridgeStockPairs.checked rows4420 = true := by decide +kernel
theorem route4420 (i : Fin 20) : (rows4420.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4420 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2975

-- Source: Research6969.PairReceipts222
section Z6969Source2976
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4440:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4440:(cell4440.cap (4:Fin 18)).grade<cell4440.lowerGrade-cell4440.off:=by decide +kernel
def cell4441:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4441:(cell4441.cap (4:Fin 18)).grade<cell4441.lowerGrade-cell4441.off:=by decide +kernel
def cell4442:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4442:(cell4442.cap (4:Fin 18)).grade<cell4442.lowerGrade-cell4442.off:=by decide +kernel
def cell4443:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4443:(cell4443.cap (4:Fin 18)).grade<cell4443.lowerGrade-cell4443.off:=by decide +kernel
def cell4444:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4444:(cell4444.cap (4:Fin 18)).grade<cell4444.lowerGrade-cell4444.off:=by decide +kernel
def cell4445:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4445:(cell4445.cap (4:Fin 18)).grade<cell4445.lowerGrade-cell4445.off:=by decide +kernel
def cell4446:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4446:(cell4446.cap (4:Fin 18)).grade<cell4446.lowerGrade-cell4446.off:=by decide +kernel
def cell4447:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4447:(cell4447.cap (4:Fin 18)).grade<cell4447.lowerGrade-cell4447.off:=by decide +kernel
def cell4448:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4448:(cell4448.cap (4:Fin 18)).grade<cell4448.lowerGrade-cell4448.off:=by decide +kernel
def cell4449:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4449:(cell4449.cap (4:Fin 18)).grade<cell4449.lowerGrade-cell4449.off:=by decide +kernel
def cell4450:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4450:(cell4450.cap (4:Fin 18)).grade<cell4450.lowerGrade-cell4450.off:=by decide +kernel
def cell4451:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4451:(cell4451.cap (4:Fin 18)).grade<cell4451.lowerGrade-cell4451.off:=by decide +kernel
def cell4452:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4452:(cell4452.cap (4:Fin 18)).grade<cell4452.lowerGrade-cell4452.off:=by decide +kernel
def cell4453:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4453:(cell4453.cap (4:Fin 18)).grade<cell4453.lowerGrade-cell4453.off:=by decide +kernel
def cell4454:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4454:(cell4454.cap (4:Fin 18)).grade<cell4454.lowerGrade-cell4454.off:=by decide +kernel
def cell4455:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4455:(cell4455.cap (4:Fin 18)).grade<cell4455.lowerGrade-cell4455.off:=by decide +kernel
def cell4456:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4456:(cell4456.cap (4:Fin 18)).grade<cell4456.lowerGrade-cell4456.off:=by decide +kernel
def cell4457:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4457:(cell4457.cap (4:Fin 18)).grade<cell4457.lowerGrade-cell4457.off:=by decide +kernel
def cell4458:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4458:(cell4458.cap (4:Fin 18)).grade<cell4458.lowerGrade-cell4458.off:=by decide +kernel
def cell4459:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4459:(cell4459.cap (4:Fin 18)).grade<cell4459.lowerGrade-cell4459.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2976

-- Source: Research6969.PairReceipts223
section Z6969Source2977
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4460:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4460:(cell4460.cap (4:Fin 18)).grade<cell4460.lowerGrade-cell4460.off:=by decide +kernel
def cell4461:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4461:(cell4461.cap (4:Fin 18)).grade<cell4461.lowerGrade-cell4461.off:=by decide +kernel
def cell4462:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4462:(cell4462.cap (4:Fin 18)).grade<cell4462.lowerGrade-cell4462.off:=by decide +kernel
def cell4463:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4463:(cell4463.cap (4:Fin 18)).grade<cell4463.lowerGrade-cell4463.off:=by decide +kernel
def cell4464:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4464:(cell4464.cap (4:Fin 18)).grade<cell4464.lowerGrade-cell4464.off:=by decide +kernel
def cell4465:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4465:(cell4465.cap (4:Fin 18)).grade<cell4465.lowerGrade-cell4465.off:=by decide +kernel
def cell4466:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4466:(cell4466.cap (4:Fin 18)).grade<cell4466.lowerGrade-cell4466.off:=by decide +kernel
def cell4467:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4467:(cell4467.cap (4:Fin 18)).grade<cell4467.lowerGrade-cell4467.off:=by decide +kernel
def cell4468:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4468:(cell4468.cap (4:Fin 18)).grade<cell4468.lowerGrade-cell4468.off:=by decide +kernel
def cell4469:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4469:(cell4469.cap (4:Fin 18)).grade<cell4469.lowerGrade-cell4469.off:=by decide +kernel
def cell4470:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,51,some 51,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4470:(cell4470.cap (4:Fin 18)).grade<cell4470.lowerGrade-cell4470.off:=by decide +kernel
private def rows4471 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩]
private theorem paid4471 : EarlyJoinBridgeStockPairs.checked rows4471 = true := by decide +kernel
theorem route4471 (i : Fin 9) : (rows4471.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4471 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2977

-- Source: Research6969.PairReceipts224
section Z6969Source2978
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4480 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1774]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1775]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1776]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1777]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1778]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1779]⟩,4,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1780]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1781]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1782]⟩,4,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1783]⟩,4,markedAxisWhole⟩]
private theorem paid4480 : EarlyJoinBridgeStockPairs.checked rows4480 = true := by decide +kernel
theorem route4480 (i : Fin 12) : (rows4480.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4480 i

def cell4492:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4492:(cell4492.cap (4:Fin 18)).grade<cell4492.lowerGrade-cell4492.off:=by decide +kernel
def cell4493:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4493:(cell4493.cap (4:Fin 18)).grade<cell4493.lowerGrade-cell4493.off:=by decide +kernel
def cell4494:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4494:(cell4494.cap (4:Fin 18)).grade<cell4494.lowerGrade-cell4494.off:=by decide +kernel
def cell4495:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4495:(cell4495.cap (4:Fin 18)).grade<cell4495.lowerGrade-cell4495.off:=by decide +kernel
def cell4496:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4496:(cell4496.cap (4:Fin 18)).grade<cell4496.lowerGrade-cell4496.off:=by decide +kernel
def cell4497:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4497:(cell4497.cap (4:Fin 18)).grade<cell4497.lowerGrade-cell4497.off:=by decide +kernel
def cell4498:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4498:(cell4498.cap (4:Fin 18)).grade<cell4498.lowerGrade-cell4498.off:=by decide +kernel
def cell4499:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4499:(cell4499.cap (4:Fin 18)).grade<cell4499.lowerGrade-cell4499.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2978

-- Source: Research6969.PairReceipts225
section Z6969Source2979
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4500:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4500:(cell4500.cap (4:Fin 18)).grade<cell4500.lowerGrade-cell4500.off:=by decide +kernel
def cell4501:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4501:(cell4501.cap (4:Fin 18)).grade<cell4501.lowerGrade-cell4501.off:=by decide +kernel
def cell4502:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4502:(cell4502.cap (4:Fin 18)).grade<cell4502.lowerGrade-cell4502.off:=by decide +kernel
def cell4503:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4503:(cell4503.cap (4:Fin 18)).grade<cell4503.lowerGrade-cell4503.off:=by decide +kernel
def cell4504:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4504:(cell4504.cap (4:Fin 18)).grade<cell4504.lowerGrade-cell4504.off:=by decide +kernel
def cell4505:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4505:(cell4505.cap (4:Fin 18)).grade<cell4505.lowerGrade-cell4505.off:=by decide +kernel
def cell4506:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4506:(cell4506.cap (4:Fin 18)).grade<cell4506.lowerGrade-cell4506.off:=by decide +kernel
def cell4507:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4507:(cell4507.cap (4:Fin 18)).grade<cell4507.lowerGrade-cell4507.off:=by decide +kernel
def cell4508:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4508:(cell4508.cap (4:Fin 18)).grade<cell4508.lowerGrade-cell4508.off:=by decide +kernel
def cell4509:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4509:(cell4509.cap (4:Fin 18)).grade<cell4509.lowerGrade-cell4509.off:=by decide +kernel
def cell4510:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4510:(cell4510.cap (4:Fin 18)).grade<cell4510.lowerGrade-cell4510.off:=by decide +kernel
def cell4511:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4511:(cell4511.cap (4:Fin 18)).grade<cell4511.lowerGrade-cell4511.off:=by decide +kernel
def cell4512:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4512:(cell4512.cap (4:Fin 18)).grade<cell4512.lowerGrade-cell4512.off:=by decide +kernel
def cell4513:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4513:(cell4513.cap (4:Fin 18)).grade<cell4513.lowerGrade-cell4513.off:=by decide +kernel
def cell4514:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4514:(cell4514.cap (4:Fin 18)).grade<cell4514.lowerGrade-cell4514.off:=by decide +kernel
def cell4515:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4515:(cell4515.cap (4:Fin 18)).grade<cell4515.lowerGrade-cell4515.off:=by decide +kernel
def cell4516:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4516:(cell4516.cap (4:Fin 18)).grade<cell4516.lowerGrade-cell4516.off:=by decide +kernel
def cell4517:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4517:(cell4517.cap (4:Fin 18)).grade<cell4517.lowerGrade-cell4517.off:=by decide +kernel
def cell4518:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4518:(cell4518.cap (4:Fin 18)).grade<cell4518.lowerGrade-cell4518.off:=by decide +kernel
def cell4519:EarlyJoinBridgePairCell.Row:=⟨64,654,12,2,50,some 50,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4519:(cell4519.cap (4:Fin 18)).grade<cell4519.lowerGrade-cell4519.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2979

-- Source: Research6969.EarlyJoinBridgeHardFit5At080
section Z6969Source2980
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At080
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4522 11)
private def terminalLeaf7010 := (EarlyJoinBridgePairReceipts.route4522 12)
private def terminalLeaf7011 := (EarlyJoinBridgePairReceipts.route4522 13)
private def terminalLeaf7012 := (EarlyJoinBridgePairReceipts.route4522 14)
private def terminalLeaf7013 := (EarlyJoinBridgePairReceipts.route4522 15)
private def leaf1 := EarlyJoinBridgePairRoute.splitSeed 35 terminalLeaf7010 (EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axis 13 terminalLeaf7011 (EarlyJoinBridgePairRoute.axis 19 terminalLeaf7012 terminalLeaf7013)))
private def weight2 := EarlyJoinBridgePairRoute.weight 298787 leaf0 leaf1
theorem case80: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4522 9)
private def leaf4 := (EarlyJoinBridgePairReceipts.route4522 10)
private def weight5 := EarlyJoinBridgePairRoute.weight 296537 leaf3 leaf4
theorem case81: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ weight5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4522 6)
private def terminalLeaf7030 := (EarlyJoinBridgePairReceipts.route4522 7)
private def terminalLeaf7031 := (EarlyJoinBridgePairReceipts.route4522 8)
private def leaf7 := EarlyJoinBridgePairRoute.splitSeed 43 terminalLeaf7030 terminalLeaf7031
private def weight8 := EarlyJoinBridgePairRoute.weight 294050 leaf6 leaf7
theorem case82: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,41,some 44⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4522 5)
theorem case83: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,45,some 46⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private def leaf10 := (EarlyJoinBridgePairReceipts.route4522 4)
theorem case84: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,47,some 47⟩:=EarlyJoinBridgePairRoute.start _ leaf10
private def leaf11 := (EarlyJoinBridgePairReceipts.route4522 2)
private def leaf12 := (EarlyJoinBridgePairReceipts.route4522 3)
private def weight13 := EarlyJoinBridgePairRoute.weight 303832 leaf11 leaf12
theorem case85: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,48,some 48⟩:=EarlyJoinBridgePairRoute.start _ weight13
private def leaf14 := (EarlyJoinBridgePairReceipts.route4522 0)
private def leaf15 := (EarlyJoinBridgePairReceipts.route4522 1)
private def weight16 := EarlyJoinBridgePairRoute.weight 290608 leaf14 leaf15
theorem case86: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,49,some 49⟩:=EarlyJoinBridgePairRoute.start _ weight16
private theorem allAxes118:EarlyJoinBridgePairRoute.Done (4:Fin 18) ⟨⟨64,654,12,2,50,some 50⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinBridgePairReceipts.route4471 0),
    (EarlyJoinBridgePairReceipts.route4471 1),
    (EarlyJoinBridgePairReceipts.route4471 2),
    (EarlyJoinBridgePairReceipts.route4471 3),
    (EarlyJoinBridgePairReceipts.route4471 4),
    (EarlyJoinBridgePairReceipts.route4471 5),
    (EarlyJoinBridgePairReceipts.route4471 6),
    (EarlyJoinBridgePairReceipts.route4471 7),
    (EarlyJoinBridgePairReceipts.route4471 8),
    (EarlyJoinBridgePairReceipts.route4480 0),
    (EarlyJoinBridgePairReceipts.route4480 1),
    (EarlyJoinBridgePairReceipts.route4480 2),
    (EarlyJoinBridgePairReceipts.route4480 3),
    (EarlyJoinBridgePairReceipts.route4480 4),
    (EarlyJoinBridgePairReceipts.route4480 5),
    (EarlyJoinBridgePairReceipts.route4480 6),
    (EarlyJoinBridgePairReceipts.route4480 7),
    (EarlyJoinBridgePairReceipts.route4480 8),
    (EarlyJoinBridgePairReceipts.route4480 9),
    (EarlyJoinBridgePairReceipts.route4480 10),
    (EarlyJoinBridgePairReceipts.route4480 11),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4492 EarlyJoinBridgePairReceipts.check4492 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4493 EarlyJoinBridgePairReceipts.check4493 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4494 EarlyJoinBridgePairReceipts.check4494 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4495 EarlyJoinBridgePairReceipts.check4495 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4496 EarlyJoinBridgePairReceipts.check4496 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4497 EarlyJoinBridgePairReceipts.check4497 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4498 EarlyJoinBridgePairReceipts.check4498 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4499 EarlyJoinBridgePairReceipts.check4499 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4500 EarlyJoinBridgePairReceipts.check4500 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4501 EarlyJoinBridgePairReceipts.check4501 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4502 EarlyJoinBridgePairReceipts.check4502 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4503 EarlyJoinBridgePairReceipts.check4503 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4504 EarlyJoinBridgePairReceipts.check4504 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4505 EarlyJoinBridgePairReceipts.check4505 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4506 EarlyJoinBridgePairReceipts.check4506 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4507 EarlyJoinBridgePairReceipts.check4507 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4508 EarlyJoinBridgePairReceipts.check4508 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4509 EarlyJoinBridgePairReceipts.check4509 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4510 EarlyJoinBridgePairReceipts.check4510 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4511 EarlyJoinBridgePairReceipts.check4511 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4512 EarlyJoinBridgePairReceipts.check4512 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4513 EarlyJoinBridgePairReceipts.check4513 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4514 EarlyJoinBridgePairReceipts.check4514 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4515 EarlyJoinBridgePairReceipts.check4515 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4516 EarlyJoinBridgePairReceipts.check4516 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4517 EarlyJoinBridgePairReceipts.check4517 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4518 EarlyJoinBridgePairReceipts.check4518 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4519 EarlyJoinBridgePairReceipts.check4519 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4520 EarlyJoinBridgePairReceipts.check4520 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4521 EarlyJoinBridgePairReceipts.check4521 (none),
    trivial⟩)
theorem case87: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,50,some 50⟩:=EarlyJoinBridgePairRoute.start _ allAxes118
private theorem allAxes222:EarlyJoinBridgePairRoute.Done (4:Fin 18) ⟨⟨64,654,12,2,51,some 51⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinBridgePairReceipts.route4400 18),
    (EarlyJoinBridgePairReceipts.route4420 0),
    (EarlyJoinBridgePairReceipts.route4420 1),
    (EarlyJoinBridgePairReceipts.route4420 2),
    (EarlyJoinBridgePairReceipts.route4420 3),
    (EarlyJoinBridgePairReceipts.route4420 4),
    (EarlyJoinBridgePairReceipts.route4420 5),
    (EarlyJoinBridgePairReceipts.route4420 6),
    (EarlyJoinBridgePairReceipts.route4420 7),
    (EarlyJoinBridgePairReceipts.route4420 8),
    (EarlyJoinBridgePairReceipts.route4420 9),
    (EarlyJoinBridgePairReceipts.route4420 10),
    (EarlyJoinBridgePairReceipts.route4420 11),
    (EarlyJoinBridgePairReceipts.route4420 12),
    (EarlyJoinBridgePairReceipts.route4420 13),
    (EarlyJoinBridgePairReceipts.route4420 14),
    (EarlyJoinBridgePairReceipts.route4420 15),
    (EarlyJoinBridgePairReceipts.route4420 16),
    (EarlyJoinBridgePairReceipts.route4420 17),
    (EarlyJoinBridgePairReceipts.route4420 18),
    (EarlyJoinBridgePairReceipts.route4420 19),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4440 EarlyJoinBridgePairReceipts.check4440 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4441 EarlyJoinBridgePairReceipts.check4441 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4442 EarlyJoinBridgePairReceipts.check4442 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4443 EarlyJoinBridgePairReceipts.check4443 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4444 EarlyJoinBridgePairReceipts.check4444 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4445 EarlyJoinBridgePairReceipts.check4445 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4446 EarlyJoinBridgePairReceipts.check4446 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4447 EarlyJoinBridgePairReceipts.check4447 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4448 EarlyJoinBridgePairReceipts.check4448 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4449 EarlyJoinBridgePairReceipts.check4449 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4450 EarlyJoinBridgePairReceipts.check4450 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4451 EarlyJoinBridgePairReceipts.check4451 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4452 EarlyJoinBridgePairReceipts.check4452 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4453 EarlyJoinBridgePairReceipts.check4453 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4454 EarlyJoinBridgePairReceipts.check4454 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4455 EarlyJoinBridgePairReceipts.check4455 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4456 EarlyJoinBridgePairReceipts.check4456 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4457 EarlyJoinBridgePairReceipts.check4457 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4458 EarlyJoinBridgePairReceipts.check4458 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4459 EarlyJoinBridgePairReceipts.check4459 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4460 EarlyJoinBridgePairReceipts.check4460 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4461 EarlyJoinBridgePairReceipts.check4461 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4462 EarlyJoinBridgePairReceipts.check4462 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4463 EarlyJoinBridgePairReceipts.check4463 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4464 EarlyJoinBridgePairReceipts.check4464 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4465 EarlyJoinBridgePairReceipts.check4465 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4466 EarlyJoinBridgePairReceipts.check4466 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4467 EarlyJoinBridgePairReceipts.check4467 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4468 EarlyJoinBridgePairReceipts.check4468 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4469 EarlyJoinBridgePairReceipts.check4469 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4470 EarlyJoinBridgePairReceipts.check4470 (none),
    trivial⟩)
theorem case88: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,51,some 51⟩:=EarlyJoinBridgePairRoute.start _ allAxes222
private def leaf223 := (EarlyJoinBridgePairReceipts.route4400 17)
private theorem leaf224:EarlyJoinBridgePairRoute.Done (4:Fin 18) ⟨⟨64,654,12,2,52,some 52⟩,0,none,288365,none⟩:=EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4418 EarlyJoinBridgePairReceipts.check4418 (none)
private def weight225 := EarlyJoinBridgePairRoute.weight 288365 leaf223 leaf224
theorem case89: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨64,654,12,2,52,some 52⟩:=EarlyJoinBridgePairRoute.start _ weight225
end Research6969.EarlyJoinBridgeHardFit5At080
end Z6969Source2980

-- Source: Research6969.EarlyJoinBridgeHardComplete5
section Z6969Source2981
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete5
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_5 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<5):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At000.case0
  · exact EarlyJoinBridgeHardFit5At000.case1
  · exact EarlyJoinBridgeHardFit5At000.case2
  · exact EarlyJoinBridgeHardFit5At000.case3
  · exact EarlyJoinBridgeHardFit5At000.case4
private theorem covered5_11 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:5≤j.val) (h:j.val<11):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At000.case5
  · exact EarlyJoinBridgeHardFit5At000.case6
  · exact EarlyJoinBridgeHardFit5At000.case7
  · exact EarlyJoinBridgeHardFit5At000.case8
  · exact EarlyJoinBridgeHardFit5At000.case9
  · exact EarlyJoinBridgeHardFit5At010.case10
private theorem covered0_11 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<11):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<5
  · exact covered0_5 j l low
  · exact covered5_11 j (by omega) h
private theorem covered11_16 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:11≤j.val) (h:j.val<16):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At010.case11
  · exact EarlyJoinBridgeHardFit5At010.case12
  · exact EarlyJoinBridgeHardFit5At010.case13
  · exact EarlyJoinBridgeHardFit5At010.case14
  · exact EarlyJoinBridgeHardFit5At010.case15
private theorem covered16_22 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:16≤j.val) (h:j.val<22):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At010.case16
  · exact EarlyJoinBridgeHardFit5At010.case17
  · exact EarlyJoinBridgeHardFit5At010.case18
  · exact EarlyJoinBridgeHardFit5At010.case19
  · exact EarlyJoinBridgeHardFit5At020.case20
  · exact EarlyJoinBridgeHardFit5At020.case21
private theorem covered11_22 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:11≤j.val) (h:j.val<22):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<16
  · exact covered11_16 j l low
  · exact covered16_22 j (by omega) h
private theorem covered0_22 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<22):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<11
  · exact covered0_11 j l low
  · exact covered11_22 j (by omega) h
private theorem covered22_27 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:22≤j.val) (h:j.val<27):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At020.case22
  · exact EarlyJoinBridgeHardFit5At020.case23
  · exact EarlyJoinBridgeHardFit5At020.case24
  · exact EarlyJoinBridgeHardFit5At020.case25
  · exact EarlyJoinBridgeHardFit5At020.case26
private theorem covered27_33 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:27≤j.val) (h:j.val<33):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At020.case27
  · exact EarlyJoinBridgeHardFit5At020.case28
  · exact EarlyJoinBridgeHardFit5At020.case29
  · exact EarlyJoinBridgeHardFit5At030.case30
  · exact EarlyJoinBridgeHardFit5At030.case31
  · exact EarlyJoinBridgeHardFit5At030.case32
private theorem covered22_33 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:22≤j.val) (h:j.val<33):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<27
  · exact covered22_27 j l low
  · exact covered27_33 j (by omega) h
private theorem covered33_39 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:33≤j.val) (h:j.val<39):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At030.case33
  · exact EarlyJoinBridgeHardFit5At030.case34
  · exact EarlyJoinBridgeHardFit5At030.case35
  · exact EarlyJoinBridgeHardFit5At030.case36
  · exact EarlyJoinBridgeHardFit5At030.case37
  · exact EarlyJoinBridgeHardFit5At030.case38
private theorem covered39_45 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:39≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At030.case39
  · exact EarlyJoinBridgeHardFit5At040.case40
  · exact EarlyJoinBridgeHardFit5At040.case41
  · exact EarlyJoinBridgeHardFit5At040.case42
  · exact EarlyJoinBridgeHardFit5At040.case43
  · exact EarlyJoinBridgeHardFit5At040.case44
private theorem covered33_45 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:33≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<39
  · exact covered33_39 j l low
  · exact covered39_45 j (by omega) h
private theorem covered22_45 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:22≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<33
  · exact covered22_33 j l low
  · exact covered33_45 j (by omega) h
private theorem covered0_45 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<45):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<22
  · exact covered0_22 j l low
  · exact covered22_45 j (by omega) h
private theorem covered45_50 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<50):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At040.case45
  · exact EarlyJoinBridgeHardFit5At040.case46
  · exact EarlyJoinBridgeHardFit5At040.case47
  · exact EarlyJoinBridgeHardFit5At040.case48
  · exact EarlyJoinBridgeHardFit5At040.case49
private theorem covered50_56 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:50≤j.val) (h:j.val<56):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At050.case50
  · exact EarlyJoinBridgeHardFit5At050.case51
  · exact EarlyJoinBridgeHardFit5At050.case52
  · exact EarlyJoinBridgeHardFit5At050.case53
  · exact EarlyJoinBridgeHardFit5At050.case54
  · exact EarlyJoinBridgeHardFit5At050.case55
private theorem covered45_56 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<56):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<50
  · exact covered45_50 j l low
  · exact covered50_56 j (by omega) h
private theorem covered56_61 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:56≤j.val) (h:j.val<61):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At050.case56
  · exact EarlyJoinBridgeHardFit5At050.case57
  · exact EarlyJoinBridgeHardFit5At050.case58
  · exact EarlyJoinBridgeHardFit5At050.case59
  · exact EarlyJoinBridgeHardFit5At060.case60
private theorem covered61_67 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:61≤j.val) (h:j.val<67):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At060.case61
  · exact EarlyJoinBridgeHardFit5At060.case62
  · exact EarlyJoinBridgeHardFit5At060.case63
  · exact EarlyJoinBridgeHardFit5At060.case64
  · exact EarlyJoinBridgeHardFit5At060.case65
  · exact EarlyJoinBridgeHardFit5At060.case66
private theorem covered56_67 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:56≤j.val) (h:j.val<67):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<61
  · exact covered56_61 j l low
  · exact covered61_67 j (by omega) h
private theorem covered45_67 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<67):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<56
  · exact covered45_56 j l low
  · exact covered56_67 j (by omega) h
private theorem covered67_72 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:67≤j.val) (h:j.val<72):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At060.case67
  · exact EarlyJoinBridgeHardFit5At060.case68
  · exact EarlyJoinBridgeHardFit5At060.case69
  · exact EarlyJoinBridgeHardFit5At070.case70
  · exact EarlyJoinBridgeHardFit5At070.case71
private theorem covered72_78 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:72≤j.val) (h:j.val<78):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At070.case72
  · exact EarlyJoinBridgeHardFit5At070.case73
  · exact EarlyJoinBridgeHardFit5At070.case74
  · exact EarlyJoinBridgeHardFit5At070.case75
  · exact EarlyJoinBridgeHardFit5At070.case76
  · exact EarlyJoinBridgeHardFit5At070.case77
private theorem covered67_78 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:67≤j.val) (h:j.val<78):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<72
  · exact covered67_72 j l low
  · exact covered72_78 j (by omega) h
private theorem covered78_84 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:78≤j.val) (h:j.val<84):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At070.case78
  · exact EarlyJoinBridgeHardFit5At070.case79
  · exact EarlyJoinBridgeHardFit5At080.case80
  · exact EarlyJoinBridgeHardFit5At080.case81
  · exact EarlyJoinBridgeHardFit5At080.case82
  · exact EarlyJoinBridgeHardFit5At080.case83
private theorem covered84_90 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:84≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit5At080.case84
  · exact EarlyJoinBridgeHardFit5At080.case85
  · exact EarlyJoinBridgeHardFit5At080.case86
  · exact EarlyJoinBridgeHardFit5At080.case87
  · exact EarlyJoinBridgeHardFit5At080.case88
  · exact EarlyJoinBridgeHardFit5At080.case89
private theorem covered78_90 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:78≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<84
  · exact covered78_84 j l low
  · exact covered84_90 j (by omega) h
private theorem covered67_90 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:67≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<78
  · exact covered67_78 j l low
  · exact covered78_90 j (by omega) h
private theorem covered45_90 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:45≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<67
  · exact covered45_67 j l low
  · exact covered67_90 j (by omega) h
private theorem covered0_90 (j:Fin EarlyJoinBridgeHighPendingSeed5.regions.size) (l:0≤j.val) (h:j.val<90):Done (4:Fin 18) (EarlyJoinBridgeHighPendingSeed5.atIndex j):=by
  by_cases low:j.val<45
  · exact covered0_45 j l low
  · exact covered45_90 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed5.Required:=fun j=>covered0_90 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete5
end Z6969Source2981

-- Source: Research6969.EarlyJoinBridgeHardFit6At000
section Z6969Source2982
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit6At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4540 11)
theorem case0: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4540 10)
theorem case1: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4540 9)
theorem case2: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4540 8)
theorem case3: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4540 7)
theorem case4: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4540 14)
theorem case5: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4540 13)
theorem case6: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4540 12)
theorem case7: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨25,27,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4540 19)
theorem case8: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4540 18)
theorem case9: EarlyJoinBridgeNormalRoute.Done (5:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit6At000
end Z6969Source2982

-- Source: Research6969.PairReceipts228
section Z6969Source2983
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4560 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,5,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,5,separateIntersection⟩]
private theorem paid4560 : EarlyJoinBridgeStockPairs.checked rows4560 = true := by decide +kernel
theorem route4560 (i : Fin 20) : (rows4560.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4560 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2983
