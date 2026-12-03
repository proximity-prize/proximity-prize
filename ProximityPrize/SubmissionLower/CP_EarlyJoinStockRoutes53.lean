import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes52
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts250
section Z6969Source3020
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5000:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,47,some 47,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check5000:(cell5000.cap (6:Fin 18)).grade<cell5000.lowerGrade-cell5000.off:=by decide +kernel
def cell5001:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,48,some 48,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check5001:(cell5001.cap (6:Fin 18)).grade<cell5001.lowerGrade-cell5001.off:=by decide +kernel
def cell5002:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,49,some 49,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1812]⟩
theorem check5002:(cell5002.cap (6:Fin 18)).grade<cell5002.lowerGrade-cell5002.off:=by decide +kernel
def cell5003:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,50,some 50,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813]⟩
theorem check5003:(cell5003.cap (6:Fin 18)).grade<cell5003.lowerGrade-cell5003.off:=by decide +kernel
def cell5004:EarlyJoinPairCell.Row:=⟨64,706,12,2,51,some 51,51,some 51,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check5004:(cell5004.cap (6:Fin 18)).grade<cell5004.lowerGrade-cell5004.off:=by decide +kernel
private def rows5005 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,706,12,2,50,some 50,0,some 0,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,1,some 1,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,2,some 2,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,3,some 3,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,4,some 4,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,5,some 5,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,6,some 6,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,7,some 7,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,8,some 8,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,9,some 9,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,10,some 10,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,11,some 11,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1774]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,12,some 12,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1775]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,13,some 13,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1776]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,14,some 14,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1777]⟩,6,separateIntersection⟩]
private theorem paid5005 : EarlyJoinStockPairs.checked rows5005 = true := by decide +kernel
theorem route5005 (i : Fin 15) : (rows5005.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5005 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3020

-- Source: Research6969.PairReceipts251
section Z6969Source3021
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5020 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,706,12,2,50,some 50,15,some 15,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1778]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,16,some 16,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1779]⟩,6,separateIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,17,some 17,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1780]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,18,some 18,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1781]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,19,some 19,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1782]⟩,6,markedAxisIntersection⟩,
  ⟨⟨64,706,12,2,50,some 50,20,some 20,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1783]⟩,6,markedAxisIntersection⟩]
private theorem paid5020 : EarlyJoinStockPairs.checked rows5020 = true := by decide +kernel
theorem route5020 (i : Fin 6) : (rows5020.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5020 i

def cell5026:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,21,some 21,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784]⟩
theorem check5026:(cell5026.cap (6:Fin 18)).grade<cell5026.lowerGrade-cell5026.off:=by decide +kernel
def cell5027:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,22,some 22,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check5027:(cell5027.cap (6:Fin 18)).grade<cell5027.lowerGrade-cell5027.off:=by decide +kernel
def cell5028:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,23,some 23,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check5028:(cell5028.cap (6:Fin 18)).grade<cell5028.lowerGrade-cell5028.off:=by decide +kernel
def cell5029:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,24,some 24,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1787]⟩
theorem check5029:(cell5029.cap (6:Fin 18)).grade<cell5029.lowerGrade-cell5029.off:=by decide +kernel
def cell5030:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,25,some 25,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788]⟩
theorem check5030:(cell5030.cap (6:Fin 18)).grade<cell5030.lowerGrade-cell5030.off:=by decide +kernel
def cell5031:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,26,some 26,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check5031:(cell5031.cap (6:Fin 18)).grade<cell5031.lowerGrade-cell5031.off:=by decide +kernel
def cell5032:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,27,some 27,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check5032:(cell5032.cap (6:Fin 18)).grade<cell5032.lowerGrade-cell5032.off:=by decide +kernel
def cell5033:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,28,some 28,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791]⟩
theorem check5033:(cell5033.cap (6:Fin 18)).grade<cell5033.lowerGrade-cell5033.off:=by decide +kernel
def cell5034:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,29,some 29,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check5034:(cell5034.cap (6:Fin 18)).grade<cell5034.lowerGrade-cell5034.off:=by decide +kernel
def cell5035:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,30,some 30,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check5035:(cell5035.cap (6:Fin 18)).grade<cell5035.lowerGrade-cell5035.off:=by decide +kernel
def cell5036:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,31,some 31,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check5036:(cell5036.cap (6:Fin 18)).grade<cell5036.lowerGrade-cell5036.off:=by decide +kernel
def cell5037:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,32,some 32,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795]⟩
theorem check5037:(cell5037.cap (6:Fin 18)).grade<cell5037.lowerGrade-cell5037.off:=by decide +kernel
def cell5038:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,33,some 33,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check5038:(cell5038.cap (6:Fin 18)).grade<cell5038.lowerGrade-cell5038.off:=by decide +kernel
def cell5039:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,34,some 34,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check5039:(cell5039.cap (6:Fin 18)).grade<cell5039.lowerGrade-cell5039.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source3021

-- Source: Research6969.PairReceipts252
section Z6969Source3022
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5040:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,35,some 35,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798]⟩
theorem check5040:(cell5040.cap (6:Fin 18)).grade<cell5040.lowerGrade-cell5040.off:=by decide +kernel
def cell5041:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,36,some 36,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check5041:(cell5041.cap (6:Fin 18)).grade<cell5041.lowerGrade-cell5041.off:=by decide +kernel
def cell5042:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,37,some 37,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check5042:(cell5042.cap (6:Fin 18)).grade<cell5042.lowerGrade-cell5042.off:=by decide +kernel
def cell5043:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,38,some 38,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check5043:(cell5043.cap (6:Fin 18)).grade<cell5043.lowerGrade-cell5043.off:=by decide +kernel
def cell5044:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,39,some 39,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802]⟩
theorem check5044:(cell5044.cap (6:Fin 18)).grade<cell5044.lowerGrade-cell5044.off:=by decide +kernel
def cell5045:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,40,some 40,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check5045:(cell5045.cap (6:Fin 18)).grade<cell5045.lowerGrade-cell5045.off:=by decide +kernel
def cell5046:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,41,some 41,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check5046:(cell5046.cap (6:Fin 18)).grade<cell5046.lowerGrade-cell5046.off:=by decide +kernel
def cell5047:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,42,some 42,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check5047:(cell5047.cap (6:Fin 18)).grade<cell5047.lowerGrade-cell5047.off:=by decide +kernel
def cell5048:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,43,some 43,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check5048:(cell5048.cap (6:Fin 18)).grade<cell5048.lowerGrade-cell5048.off:=by decide +kernel
def cell5049:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,44,some 44,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check5049:(cell5049.cap (6:Fin 18)).grade<cell5049.lowerGrade-cell5049.off:=by decide +kernel
def cell5050:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,45,some 45,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check5050:(cell5050.cap (6:Fin 18)).grade<cell5050.lowerGrade-cell5050.off:=by decide +kernel
def cell5051:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,46,some 46,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check5051:(cell5051.cap (6:Fin 18)).grade<cell5051.lowerGrade-cell5051.off:=by decide +kernel
def cell5052:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,47,some 47,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check5052:(cell5052.cap (6:Fin 18)).grade<cell5052.lowerGrade-cell5052.off:=by decide +kernel
def cell5053:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,48,some 48,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check5053:(cell5053.cap (6:Fin 18)).grade<cell5053.lowerGrade-cell5053.off:=by decide +kernel
def cell5054:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,49,some 49,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1812]⟩
theorem check5054:(cell5054.cap (6:Fin 18)).grade<cell5054.lowerGrade-cell5054.off:=by decide +kernel
def cell5055:EarlyJoinPairCell.Row:=⟨64,706,12,2,50,some 50,50,some 50,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1813]⟩
theorem check5055:(cell5055.cap (6:Fin 18)).grade<cell5055.lowerGrade-cell5055.off:=by decide +kernel
private def rows5056 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,706,12,2,49,some 49,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,6,⟨(.node 8039920296738998),.intersection,.impossible,290650⟩⟩,
  ⟨⟨64,706,12,2,49,some 49,0,none,290650,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test120],[]⟩,6,surfaceIntersection⟩,
  ⟨⟨64,706,12,2,47,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test57,EarlyJoinMeasuredChoices.test58],[]⟩,6,⟨(.node 30356177069092645),.intersection,.impossible,303874⟩⟩,
  ⟨⟨64,706,12,2,47,some 48,0,none,303874,[EarlyJoinMeasuredChoices.test170,EarlyJoinMeasuredChoices.test171],[]⟩,6,surfaceIntersection⟩]
private theorem paid5056 : EarlyJoinStockPairs.checked rows5056 = true := by decide +kernel
theorem route5056 (i : Fin 4) : (rows5056.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5056 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3022

-- Source: Research6969.EarlyJoinHardFit7At060
section Z6969Source3023
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit7At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5060 5)
private def leaf1 := (EarlyJoinPairReceipts.route5060 6)
private def weight2 := EarlyJoinPairRoute.weight 298829 leaf0 leaf1
theorem case60: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,33,some 36⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route5060 3)
private def leaf4 := (EarlyJoinPairReceipts.route5060 4)
private def weight5 := EarlyJoinPairRoute.weight 296579 leaf3 leaf4
theorem case61: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,37,some 40⟩:=EarlyJoinPairRoute.start _ weight5
private def leaf6 := (EarlyJoinPairReceipts.route5060 1)
private def leaf7 := (EarlyJoinPairReceipts.route5060 2)
private def weight8 := EarlyJoinPairRoute.weight 294092 leaf6 leaf7
theorem case62: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,41,some 44⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route5060 0)
theorem case63: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,45,some 46⟩:=EarlyJoinPairRoute.start _ leaf9
private def leaf10 := (EarlyJoinPairReceipts.route5056 2)
private def leaf11 := (EarlyJoinPairReceipts.route5056 3)
private def weight12 := EarlyJoinPairRoute.weight 303874 leaf10 leaf11
theorem case64: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,47,some 48⟩:=EarlyJoinPairRoute.start _ weight12
private def leaf13 := (EarlyJoinPairReceipts.route5056 0)
private def leaf14 := (EarlyJoinPairReceipts.route5056 1)
private def weight15 := EarlyJoinPairRoute.weight 290650 leaf13 leaf14
theorem case65: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,49,some 49⟩:=EarlyJoinPairRoute.start _ weight15
private theorem allAxes117:EarlyJoinPairRoute.Done (6:Fin 18) ⟨⟨64,706,12,2,50,some 50⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinPairReceipts.route5005 0),
    (EarlyJoinPairReceipts.route5005 1),
    (EarlyJoinPairReceipts.route5005 2),
    (EarlyJoinPairReceipts.route5005 3),
    (EarlyJoinPairReceipts.route5005 4),
    (EarlyJoinPairReceipts.route5005 5),
    (EarlyJoinPairReceipts.route5005 6),
    (EarlyJoinPairReceipts.route5005 7),
    (EarlyJoinPairReceipts.route5005 8),
    (EarlyJoinPairReceipts.route5005 9),
    (EarlyJoinPairReceipts.route5005 10),
    (EarlyJoinPairReceipts.route5005 11),
    (EarlyJoinPairReceipts.route5005 12),
    (EarlyJoinPairReceipts.route5005 13),
    (EarlyJoinPairReceipts.route5005 14),
    (EarlyJoinPairReceipts.route5020 0),
    (EarlyJoinPairReceipts.route5020 1),
    (EarlyJoinPairReceipts.route5020 2),
    (EarlyJoinPairReceipts.route5020 3),
    (EarlyJoinPairReceipts.route5020 4),
    (EarlyJoinPairReceipts.route5020 5),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5026 EarlyJoinPairReceipts.check5026 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5027 EarlyJoinPairReceipts.check5027 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5028 EarlyJoinPairReceipts.check5028 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5029 EarlyJoinPairReceipts.check5029 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5030 EarlyJoinPairReceipts.check5030 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5031 EarlyJoinPairReceipts.check5031 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5032 EarlyJoinPairReceipts.check5032 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5033 EarlyJoinPairReceipts.check5033 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5034 EarlyJoinPairReceipts.check5034 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5035 EarlyJoinPairReceipts.check5035 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5036 EarlyJoinPairReceipts.check5036 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5037 EarlyJoinPairReceipts.check5037 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5038 EarlyJoinPairReceipts.check5038 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5039 EarlyJoinPairReceipts.check5039 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5040 EarlyJoinPairReceipts.check5040 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5041 EarlyJoinPairReceipts.check5041 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5042 EarlyJoinPairReceipts.check5042 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5043 EarlyJoinPairReceipts.check5043 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5044 EarlyJoinPairReceipts.check5044 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5045 EarlyJoinPairReceipts.check5045 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5046 EarlyJoinPairReceipts.check5046 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5047 EarlyJoinPairReceipts.check5047 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5048 EarlyJoinPairReceipts.check5048 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5049 EarlyJoinPairReceipts.check5049 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5050 EarlyJoinPairReceipts.check5050 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5051 EarlyJoinPairReceipts.check5051 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5052 EarlyJoinPairReceipts.check5052 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5053 EarlyJoinPairReceipts.check5053 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5054 EarlyJoinPairReceipts.check5054 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5055 EarlyJoinPairReceipts.check5055 (none),
    trivial⟩)
theorem case66: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,50,some 50⟩:=EarlyJoinPairRoute.start _ allAxes117
private theorem allAxes221:EarlyJoinPairRoute.Done (6:Fin 18) ⟨⟨64,706,12,2,51,some 51⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinPairReceipts.route4940 12),
    (EarlyJoinPairReceipts.route4940 13),
    (EarlyJoinPairReceipts.route4940 14),
    (EarlyJoinPairReceipts.route4940 15),
    (EarlyJoinPairReceipts.route4940 16),
    (EarlyJoinPairReceipts.route4940 17),
    (EarlyJoinPairReceipts.route4940 18),
    (EarlyJoinPairReceipts.route4960 0),
    (EarlyJoinPairReceipts.route4960 1),
    (EarlyJoinPairReceipts.route4960 2),
    (EarlyJoinPairReceipts.route4960 3),
    (EarlyJoinPairReceipts.route4960 4),
    (EarlyJoinPairReceipts.route4960 5),
    (EarlyJoinPairReceipts.route4960 6),
    (EarlyJoinPairReceipts.route4960 7),
    (EarlyJoinPairReceipts.route4960 8),
    (EarlyJoinPairReceipts.route4960 9),
    (EarlyJoinPairReceipts.route4960 10),
    (EarlyJoinPairReceipts.route4960 11),
    (EarlyJoinPairReceipts.route4960 12),
    (EarlyJoinPairReceipts.route4960 13),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4974 EarlyJoinPairReceipts.check4974 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4975 EarlyJoinPairReceipts.check4975 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4976 EarlyJoinPairReceipts.check4976 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4977 EarlyJoinPairReceipts.check4977 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4978 EarlyJoinPairReceipts.check4978 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4979 EarlyJoinPairReceipts.check4979 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4980 EarlyJoinPairReceipts.check4980 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4981 EarlyJoinPairReceipts.check4981 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4982 EarlyJoinPairReceipts.check4982 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4983 EarlyJoinPairReceipts.check4983 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4984 EarlyJoinPairReceipts.check4984 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4985 EarlyJoinPairReceipts.check4985 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4986 EarlyJoinPairReceipts.check4986 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4987 EarlyJoinPairReceipts.check4987 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4988 EarlyJoinPairReceipts.check4988 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4989 EarlyJoinPairReceipts.check4989 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4990 EarlyJoinPairReceipts.check4990 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4991 EarlyJoinPairReceipts.check4991 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4992 EarlyJoinPairReceipts.check4992 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4993 EarlyJoinPairReceipts.check4993 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4994 EarlyJoinPairReceipts.check4994 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4995 EarlyJoinPairReceipts.check4995 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4996 EarlyJoinPairReceipts.check4996 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4997 EarlyJoinPairReceipts.check4997 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4998 EarlyJoinPairReceipts.check4998 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4999 EarlyJoinPairReceipts.check4999 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5000 EarlyJoinPairReceipts.check5000 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5001 EarlyJoinPairReceipts.check5001 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5002 EarlyJoinPairReceipts.check5002 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5003 EarlyJoinPairReceipts.check5003 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell5004 EarlyJoinPairReceipts.check5004 (none),
    trivial⟩)
theorem case67: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,51,some 51⟩:=EarlyJoinPairRoute.start _ allAxes221
private def leaf222 := (EarlyJoinPairReceipts.route4940 11)
private theorem leaf223:EarlyJoinPairRoute.Done (6:Fin 18) ⟨⟨64,706,12,2,52,some 52⟩,0,none,288407,none⟩:=EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4952 EarlyJoinPairReceipts.check4952 (none)
private def weight224 := EarlyJoinPairRoute.weight 288407 leaf222 leaf223
theorem case68: EarlyJoinNormalRoute.Done (6:Fin 18) ⟨64,706,12,2,52,some 52⟩:=EarlyJoinPairRoute.start _ weight224
end Research6969.EarlyJoinHardFit7At060
end Z6969Source3023

-- Source: Research6969.EarlyJoinHardComplete7
section Z6969Source3024
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete7
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_8 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<8):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At000.case0
  · exact EarlyJoinHardFit7At000.case1
  · exact EarlyJoinHardFit7At000.case2
  · exact EarlyJoinHardFit7At000.case3
  · exact EarlyJoinHardFit7At000.case4
  · exact EarlyJoinHardFit7At000.case5
  · exact EarlyJoinHardFit7At000.case6
  · exact EarlyJoinHardFit7At000.case7
private theorem covered8_12 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:8≤j.val) (h:j.val<12):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At000.case8
  · exact EarlyJoinHardFit7At000.case9
  · exact EarlyJoinHardFit7At010.case10
  · exact EarlyJoinHardFit7At010.case11
private theorem covered12_17 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:12≤j.val) (h:j.val<17):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At010.case12
  · exact EarlyJoinHardFit7At010.case13
  · exact EarlyJoinHardFit7At010.case14
  · exact EarlyJoinHardFit7At010.case15
  · exact EarlyJoinHardFit7At010.case16
private theorem covered8_17 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:8≤j.val) (h:j.val<17):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<12
  · exact covered8_12 j l low
  · exact covered12_17 j (by omega) h
private theorem covered0_17 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<17):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<8
  · exact covered0_8 j l low
  · exact covered8_17 j (by omega) h
private theorem covered17_25 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:17≤j.val) (h:j.val<25):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At010.case17
  · exact EarlyJoinHardFit7At010.case18
  · exact EarlyJoinHardFit7At010.case19
  · exact EarlyJoinHardFit7At020.case20
  · exact EarlyJoinHardFit7At020.case21
  · exact EarlyJoinHardFit7At020.case22
  · exact EarlyJoinHardFit7At020.case23
  · exact EarlyJoinHardFit7At020.case24
private theorem covered25_29 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:25≤j.val) (h:j.val<29):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At020.case25
  · exact EarlyJoinHardFit7At020.case26
  · exact EarlyJoinHardFit7At020.case27
  · exact EarlyJoinHardFit7At020.case28
private theorem covered29_34 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:29≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At020.case29
  · exact EarlyJoinHardFit7At030.case30
  · exact EarlyJoinHardFit7At030.case31
  · exact EarlyJoinHardFit7At030.case32
  · exact EarlyJoinHardFit7At030.case33
private theorem covered25_34 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:25≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<29
  · exact covered25_29 j l low
  · exact covered29_34 j (by omega) h
private theorem covered17_34 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:17≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<25
  · exact covered17_25 j l low
  · exact covered25_34 j (by omega) h
private theorem covered0_34 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<34):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<17
  · exact covered0_17 j l low
  · exact covered17_34 j (by omega) h
private theorem covered34_42 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:34≤j.val) (h:j.val<42):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At030.case34
  · exact EarlyJoinHardFit7At030.case35
  · exact EarlyJoinHardFit7At030.case36
  · exact EarlyJoinHardFit7At030.case37
  · exact EarlyJoinHardFit7At030.case38
  · exact EarlyJoinHardFit7At030.case39
  · exact EarlyJoinHardFit7At040.case40
  · exact EarlyJoinHardFit7At040.case41
private theorem covered42_46 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:42≤j.val) (h:j.val<46):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At040.case42
  · exact EarlyJoinHardFit7At040.case43
  · exact EarlyJoinHardFit7At040.case44
  · exact EarlyJoinHardFit7At040.case45
private theorem covered46_51 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:46≤j.val) (h:j.val<51):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At040.case46
  · exact EarlyJoinHardFit7At040.case47
  · exact EarlyJoinHardFit7At040.case48
  · exact EarlyJoinHardFit7At040.case49
  · exact EarlyJoinHardFit7At050.case50
private theorem covered42_51 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:42≤j.val) (h:j.val<51):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<46
  · exact covered42_46 j l low
  · exact covered46_51 j (by omega) h
private theorem covered34_51 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:34≤j.val) (h:j.val<51):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<42
  · exact covered34_42 j l low
  · exact covered42_51 j (by omega) h
private theorem covered51_55 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:51≤j.val) (h:j.val<55):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At050.case51
  · exact EarlyJoinHardFit7At050.case52
  · exact EarlyJoinHardFit7At050.case53
  · exact EarlyJoinHardFit7At050.case54
private theorem covered55_60 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:55≤j.val) (h:j.val<60):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At050.case55
  · exact EarlyJoinHardFit7At050.case56
  · exact EarlyJoinHardFit7At050.case57
  · exact EarlyJoinHardFit7At050.case58
  · exact EarlyJoinHardFit7At050.case59
private theorem covered51_60 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:51≤j.val) (h:j.val<60):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<55
  · exact covered51_55 j l low
  · exact covered55_60 j (by omega) h
private theorem covered60_64 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:60≤j.val) (h:j.val<64):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At060.case60
  · exact EarlyJoinHardFit7At060.case61
  · exact EarlyJoinHardFit7At060.case62
  · exact EarlyJoinHardFit7At060.case63
private theorem covered64_69 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:64≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit7At060.case64
  · exact EarlyJoinHardFit7At060.case65
  · exact EarlyJoinHardFit7At060.case66
  · exact EarlyJoinHardFit7At060.case67
  · exact EarlyJoinHardFit7At060.case68
private theorem covered60_69 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:60≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<64
  · exact covered60_64 j l low
  · exact covered64_69 j (by omega) h
private theorem covered51_69 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:51≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<60
  · exact covered51_60 j l low
  · exact covered60_69 j (by omega) h
private theorem covered34_69 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:34≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<51
  · exact covered34_51 j l low
  · exact covered51_69 j (by omega) h
private theorem covered0_69 (j:Fin EarlyJoinHighPendingSeed7.regions.size) (l:0≤j.val) (h:j.val<69):Done (6:Fin 18) (EarlyJoinHighPendingSeed7.atIndex j):=by
  by_cases low:j.val<34
  · exact covered0_34 j l low
  · exact covered34_69 j (by omega) h
theorem required:EarlyJoinHighPendingSeed7.Required:=fun j=>covered0_69 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete7
end Z6969Source3024

-- Source: Research6969.PairReceipts254
section Z6969Source3025
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5080 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,2,21,some 24,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,21,some 24,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,17,some 20,0,none,257319,[],[]⟩,7,surfaceIntersection⟩]
private theorem paid5080 : EarlyJoinStockPairs.checked rows5080 = true := by decide +kernel
theorem route5080 (i : Fin 20) : (rows5080.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5080 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3025

-- Source: Research6969.EarlyJoinHardFit8At000
section Z6969Source3026
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit8At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5080 3)
theorem case0: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5080 2)
theorem case1: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5080 1)
theorem case2: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5080 0)
theorem case3: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5060 19)
theorem case4: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5080 8)
theorem case5: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5080 7)
theorem case6: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5080 6)
theorem case7: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route5080 5)
theorem case8: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route5080 4)
theorem case9: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit8At000
end Z6969Source3026

-- Source: Research6969.PairReceipts255
section Z6969Source3027
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5100 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨41,49,9,2,13,some 16,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,9,some 12,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨41,49,9,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,57,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test70,EarlyJoinMeasuredChoices.test79],[]⟩,7,markedIntersection⟩,
  ⟨⟨50,63,10,2,49,some 56,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,21,some 24,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,17,some 20,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,13,some 16,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,9,some 12,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,49,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,7,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨64,722,12,2,49,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test114],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,45,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test55,EarlyJoinMeasuredChoices.test56],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,41,some 44,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,37,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,7,surfaceIntersection⟩]
private theorem paid5100 : EarlyJoinStockPairs.checked rows5100 = true := by decide +kernel
theorem route5100 (i : Fin 20) : (rows5100.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5100 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3027

-- Source: Research6969.EarlyJoinHardFit8At010
section Z6969Source3028
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit8At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5080 9)
theorem case10: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨28,32,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5080 14)
theorem case11: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5080 13)
theorem case12: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5080 12)
theorem case13: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5080 11)
theorem case14: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5080 10)
theorem case15: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5080 15)
theorem case16: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨33,40,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5100 1)
theorem case17: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route5100 0)
theorem case18: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route5080 19)
theorem case19: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit8At010
end Z6969Source3028

-- Source: Research6969.EarlyJoinHardFit8At020
section Z6969Source3029
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit8At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5080 18)
theorem case20: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5080 17)
theorem case21: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5080 16)
theorem case22: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨41,49,9,2,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5100 2)
theorem case23: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨41,49,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5100 9)
theorem case24: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5100 8)
theorem case25: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5100 7)
theorem case26: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5100 6)
theorem case27: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route5100 5)
theorem case28: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route5100 4)
theorem case29: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,49,some 56⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit8At020
end Z6969Source3029

-- Source: Research6969.PairReceipts256
section Z6969Source3030
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5120 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,722,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,7,⟨(.node 8065035025852054),.intersection,.impossible,300842⟩⟩,
  ⟨⟨64,722,12,2,29,some 32,0,none,300842,[EarlyJoinMeasuredChoices.test164,EarlyJoinMeasuredChoices.test165],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,7,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨64,722,12,2,25,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test166,EarlyJoinMeasuredChoices.test167],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,21,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test26],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,17,some 20,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,13,some 16,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨64,722,12,2,9,some 12,0,none,257319,[],[]⟩,7,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,8,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨41,49,9,2,49,some 64,0,none,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,8,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,8,surfaceIntersection⟩]
private theorem paid5120 : EarlyJoinStockPairs.checked rows5120 = true := by decide +kernel
theorem route5120 (i : Fin 20) : (rows5120.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5120 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3030

-- Source: Research6969.EarlyJoinHardFit8At030
section Z6969Source3031
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit8At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route5100 3)
theorem case30: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,2,57,some 64⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route5100 13)
theorem case31: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route5100 12)
theorem case32: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route5100 11)
theorem case33: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route5100 10)
theorem case34: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨50,63,10,3,33,some 40⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route5120 7)
theorem case35: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route5120 6)
theorem case36: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route5120 5)
theorem case37: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route5120 4)
theorem case38: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route5120 2)
private def leaf10 := (EarlyJoinPairReceipts.route5120 3)
private def weight11 := EarlyJoinPairRoute.weight 302619 leaf9 leaf10
theorem case39: EarlyJoinNormalRoute.Done (7:Fin 18) ⟨64,722,12,2,25,some 28⟩:=EarlyJoinPairRoute.start _ weight11
end Research6969.EarlyJoinHardFit8At030
end Z6969Source3031
