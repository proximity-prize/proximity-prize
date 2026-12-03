import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes46
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts207
section Z6969Source2948
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4140 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,650,12,2,50,some 50,13,some 13,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1776]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,14,some 14,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1777]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,15,some 15,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1778]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,16,some 16,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1779]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,17,some 17,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,18,some 18,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,19,some 19,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,20,some 20,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisWhole⟩]
private theorem paid4140 : EarlyJoinStockPairs.checked rows4140 = true := by decide +kernel
theorem route4140 (i : Fin 8) : (rows4140.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4140 i

def cell4148:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,21,some 21,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784]⟩
theorem check4148:(cell4148.cap (3:Fin 18)).grade<cell4148.lowerGrade-cell4148.off:=by decide +kernel
def cell4149:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,22,some 22,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4149:(cell4149.cap (3:Fin 18)).grade<cell4149.lowerGrade-cell4149.off:=by decide +kernel
def cell4150:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,23,some 23,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4150:(cell4150.cap (3:Fin 18)).grade<cell4150.lowerGrade-cell4150.off:=by decide +kernel
def cell4151:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,24,some 24,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1787]⟩
theorem check4151:(cell4151.cap (3:Fin 18)).grade<cell4151.lowerGrade-cell4151.off:=by decide +kernel
def cell4152:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,25,some 25,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788]⟩
theorem check4152:(cell4152.cap (3:Fin 18)).grade<cell4152.lowerGrade-cell4152.off:=by decide +kernel
def cell4153:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,26,some 26,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4153:(cell4153.cap (3:Fin 18)).grade<cell4153.lowerGrade-cell4153.off:=by decide +kernel
def cell4154:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,27,some 27,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4154:(cell4154.cap (3:Fin 18)).grade<cell4154.lowerGrade-cell4154.off:=by decide +kernel
def cell4155:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,28,some 28,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791]⟩
theorem check4155:(cell4155.cap (3:Fin 18)).grade<cell4155.lowerGrade-cell4155.off:=by decide +kernel
def cell4156:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,29,some 29,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4156:(cell4156.cap (3:Fin 18)).grade<cell4156.lowerGrade-cell4156.off:=by decide +kernel
def cell4157:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,30,some 30,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4157:(cell4157.cap (3:Fin 18)).grade<cell4157.lowerGrade-cell4157.off:=by decide +kernel
def cell4158:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,31,some 31,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4158:(cell4158.cap (3:Fin 18)).grade<cell4158.lowerGrade-cell4158.off:=by decide +kernel
def cell4159:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,32,some 32,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795]⟩
theorem check4159:(cell4159.cap (3:Fin 18)).grade<cell4159.lowerGrade-cell4159.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2948

-- Source: Research6969.PairReceipts208
section Z6969Source2949
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4160:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,33,some 33,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4160:(cell4160.cap (3:Fin 18)).grade<cell4160.lowerGrade-cell4160.off:=by decide +kernel
def cell4161:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,34,some 34,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4161:(cell4161.cap (3:Fin 18)).grade<cell4161.lowerGrade-cell4161.off:=by decide +kernel
def cell4162:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,35,some 35,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798]⟩
theorem check4162:(cell4162.cap (3:Fin 18)).grade<cell4162.lowerGrade-cell4162.off:=by decide +kernel
def cell4163:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,36,some 36,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4163:(cell4163.cap (3:Fin 18)).grade<cell4163.lowerGrade-cell4163.off:=by decide +kernel
def cell4164:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,37,some 37,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4164:(cell4164.cap (3:Fin 18)).grade<cell4164.lowerGrade-cell4164.off:=by decide +kernel
def cell4165:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,38,some 38,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4165:(cell4165.cap (3:Fin 18)).grade<cell4165.lowerGrade-cell4165.off:=by decide +kernel
def cell4166:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,39,some 39,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802]⟩
theorem check4166:(cell4166.cap (3:Fin 18)).grade<cell4166.lowerGrade-cell4166.off:=by decide +kernel
def cell4167:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,40,some 40,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4167:(cell4167.cap (3:Fin 18)).grade<cell4167.lowerGrade-cell4167.off:=by decide +kernel
def cell4168:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,41,some 41,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4168:(cell4168.cap (3:Fin 18)).grade<cell4168.lowerGrade-cell4168.off:=by decide +kernel
def cell4169:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,42,some 42,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4169:(cell4169.cap (3:Fin 18)).grade<cell4169.lowerGrade-cell4169.off:=by decide +kernel
def cell4170:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,43,some 43,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4170:(cell4170.cap (3:Fin 18)).grade<cell4170.lowerGrade-cell4170.off:=by decide +kernel
def cell4171:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,44,some 44,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4171:(cell4171.cap (3:Fin 18)).grade<cell4171.lowerGrade-cell4171.off:=by decide +kernel
def cell4172:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,45,some 45,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4172:(cell4172.cap (3:Fin 18)).grade<cell4172.lowerGrade-cell4172.off:=by decide +kernel
def cell4173:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,46,some 46,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4173:(cell4173.cap (3:Fin 18)).grade<cell4173.lowerGrade-cell4173.off:=by decide +kernel
def cell4174:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,47,some 47,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4174:(cell4174.cap (3:Fin 18)).grade<cell4174.lowerGrade-cell4174.off:=by decide +kernel
def cell4175:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,48,some 48,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4175:(cell4175.cap (3:Fin 18)).grade<cell4175.lowerGrade-cell4175.off:=by decide +kernel
def cell4176:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,49,some 49,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1812]⟩
theorem check4176:(cell4176.cap (3:Fin 18)).grade<cell4176.lowerGrade-cell4176.off:=by decide +kernel
def cell4177:EarlyJoinPairCell.Row:=⟨64,650,12,2,50,some 50,50,some 50,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1813]⟩
theorem check4177:(cell4177.cap (3:Fin 18)).grade<cell4177.lowerGrade-cell4177.off:=by decide +kernel
private def rows4178 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,650,12,2,49,some 49,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,3,⟨(.node 8039920296738998),.intersection,.impossible,290650⟩⟩,
  ⟨⟨64,650,12,2,49,some 49,0,none,290650,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test120],[]⟩,3,surfaceWhole⟩]
private theorem paid4178 : EarlyJoinStockPairs.checked rows4178 = true := by decide +kernel
theorem route4178 (i : Fin 2) : (rows4178.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4178 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2949

-- Source: Research6969.EarlyJoinHardFit4At130
section Z6969Source2950
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At130
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4180 13)
private def leaf1 := (EarlyJoinPairReceipts.route4180 14)
private def weight2 := EarlyJoinPairRoute.weight 303418 leaf0 leaf1
theorem case130: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,25,some 26⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route4180 11)
private def leaf4 := (EarlyJoinPairReceipts.route4180 12)
private def weight5 := EarlyJoinPairRoute.weight 302619 leaf3 leaf4
theorem case131: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,27,some 28⟩:=EarlyJoinPairRoute.start _ weight5
private def leaf6 := (EarlyJoinPairReceipts.route4180 9)
private def leaf7 := (EarlyJoinPairReceipts.route4180 10)
private def weight8 := EarlyJoinPairRoute.weight 300842 leaf6 leaf7
theorem case132: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,29,some 32⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route4180 7)
private def leaf10 := (EarlyJoinPairReceipts.route4180 8)
private def weight11 := EarlyJoinPairRoute.weight 298829 leaf9 leaf10
theorem case133: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,33,some 36⟩:=EarlyJoinPairRoute.start _ weight11
private def leaf12 := (EarlyJoinPairReceipts.route4180 5)
private def leaf13 := (EarlyJoinPairReceipts.route4180 6)
private def weight14 := EarlyJoinPairRoute.weight 296579 leaf12 leaf13
theorem case134: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,37,some 40⟩:=EarlyJoinPairRoute.start _ weight14
private def leaf15 := (EarlyJoinPairReceipts.route4180 3)
private def leaf16 := (EarlyJoinPairReceipts.route4180 4)
private def weight17 := EarlyJoinPairRoute.weight 294092 leaf15 leaf16
theorem case135: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,41,some 44⟩:=EarlyJoinPairRoute.start _ weight17
private def leaf18 := (EarlyJoinPairReceipts.route4180 2)
theorem case136: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,45,some 46⟩:=EarlyJoinPairRoute.start _ leaf18
private def leaf19 := (EarlyJoinPairReceipts.route4180 0)
private def leaf20 := (EarlyJoinPairReceipts.route4180 1)
private def weight21 := EarlyJoinPairRoute.weight 303874 leaf19 leaf20
theorem case137: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,47,some 48⟩:=EarlyJoinPairRoute.start _ weight21
private def leaf22 := (EarlyJoinPairReceipts.route4178 0)
private def leaf23 := (EarlyJoinPairReceipts.route4178 1)
private def weight24 := EarlyJoinPairRoute.weight 290650 leaf22 leaf23
theorem case138: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,49,some 49⟩:=EarlyJoinPairRoute.start _ weight24
private theorem allAxes126:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨64,650,12,2,50,some 50⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinPairReceipts.route4127 0),
    (EarlyJoinPairReceipts.route4127 1),
    (EarlyJoinPairReceipts.route4127 2),
    (EarlyJoinPairReceipts.route4127 3),
    (EarlyJoinPairReceipts.route4127 4),
    (EarlyJoinPairReceipts.route4127 5),
    (EarlyJoinPairReceipts.route4127 6),
    (EarlyJoinPairReceipts.route4127 7),
    (EarlyJoinPairReceipts.route4127 8),
    (EarlyJoinPairReceipts.route4127 9),
    (EarlyJoinPairReceipts.route4127 10),
    (EarlyJoinPairReceipts.route4127 11),
    (EarlyJoinPairReceipts.route4127 12),
    (EarlyJoinPairReceipts.route4140 0),
    (EarlyJoinPairReceipts.route4140 1),
    (EarlyJoinPairReceipts.route4140 2),
    (EarlyJoinPairReceipts.route4140 3),
    (EarlyJoinPairReceipts.route4140 4),
    (EarlyJoinPairReceipts.route4140 5),
    (EarlyJoinPairReceipts.route4140 6),
    (EarlyJoinPairReceipts.route4140 7),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4148 EarlyJoinPairReceipts.check4148 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4149 EarlyJoinPairReceipts.check4149 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4150 EarlyJoinPairReceipts.check4150 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4151 EarlyJoinPairReceipts.check4151 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4152 EarlyJoinPairReceipts.check4152 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4153 EarlyJoinPairReceipts.check4153 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4154 EarlyJoinPairReceipts.check4154 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4155 EarlyJoinPairReceipts.check4155 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4156 EarlyJoinPairReceipts.check4156 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4157 EarlyJoinPairReceipts.check4157 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4158 EarlyJoinPairReceipts.check4158 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4159 EarlyJoinPairReceipts.check4159 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4160 EarlyJoinPairReceipts.check4160 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4161 EarlyJoinPairReceipts.check4161 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4162 EarlyJoinPairReceipts.check4162 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4163 EarlyJoinPairReceipts.check4163 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4164 EarlyJoinPairReceipts.check4164 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4165 EarlyJoinPairReceipts.check4165 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4166 EarlyJoinPairReceipts.check4166 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4167 EarlyJoinPairReceipts.check4167 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4168 EarlyJoinPairReceipts.check4168 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4169 EarlyJoinPairReceipts.check4169 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4170 EarlyJoinPairReceipts.check4170 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4171 EarlyJoinPairReceipts.check4171 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4172 EarlyJoinPairReceipts.check4172 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4173 EarlyJoinPairReceipts.check4173 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4174 EarlyJoinPairReceipts.check4174 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4175 EarlyJoinPairReceipts.check4175 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4176 EarlyJoinPairReceipts.check4176 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4177 EarlyJoinPairReceipts.check4177 (none),
    trivial⟩)
theorem case139: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,50,some 50⟩:=EarlyJoinPairRoute.start _ allAxes126
end Research6969.EarlyJoinHardFit4At130
end Z6969Source2950

-- Source: Research6969.PairReceipts204
section Z6969Source2951
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4080 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,650,12,2,51,some 51,5,some 5,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,6,some 6,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,7,some 7,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,8,some 8,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,9,some 9,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,10,some 10,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,11,some 11,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1774]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,12,some 12,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1775]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,13,some 13,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1776]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,14,some 14,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1777]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,15,some 15,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1778]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,16,some 16,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1779]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,17,some 17,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,18,some 18,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,19,some 19,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,20,some 20,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisWhole⟩]
private theorem paid4080 : EarlyJoinStockPairs.checked rows4080 = true := by decide +kernel
theorem route4080 (i : Fin 16) : (rows4080.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4080 i

def cell4096:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,21,some 21,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784]⟩
theorem check4096:(cell4096.cap (3:Fin 18)).grade<cell4096.lowerGrade-cell4096.off:=by decide +kernel
def cell4097:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,22,some 22,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4097:(cell4097.cap (3:Fin 18)).grade<cell4097.lowerGrade-cell4097.off:=by decide +kernel
def cell4098:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,23,some 23,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4098:(cell4098.cap (3:Fin 18)).grade<cell4098.lowerGrade-cell4098.off:=by decide +kernel
def cell4099:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,24,some 24,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1787]⟩
theorem check4099:(cell4099.cap (3:Fin 18)).grade<cell4099.lowerGrade-cell4099.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2951

-- Source: Research6969.PairReceipts205
section Z6969Source2952
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4100:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,25,some 25,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788]⟩
theorem check4100:(cell4100.cap (3:Fin 18)).grade<cell4100.lowerGrade-cell4100.off:=by decide +kernel
def cell4101:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,26,some 26,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4101:(cell4101.cap (3:Fin 18)).grade<cell4101.lowerGrade-cell4101.off:=by decide +kernel
def cell4102:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,27,some 27,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4102:(cell4102.cap (3:Fin 18)).grade<cell4102.lowerGrade-cell4102.off:=by decide +kernel
def cell4103:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,28,some 28,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791]⟩
theorem check4103:(cell4103.cap (3:Fin 18)).grade<cell4103.lowerGrade-cell4103.off:=by decide +kernel
def cell4104:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,29,some 29,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4104:(cell4104.cap (3:Fin 18)).grade<cell4104.lowerGrade-cell4104.off:=by decide +kernel
def cell4105:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,30,some 30,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4105:(cell4105.cap (3:Fin 18)).grade<cell4105.lowerGrade-cell4105.off:=by decide +kernel
def cell4106:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,31,some 31,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4106:(cell4106.cap (3:Fin 18)).grade<cell4106.lowerGrade-cell4106.off:=by decide +kernel
def cell4107:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,32,some 32,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795]⟩
theorem check4107:(cell4107.cap (3:Fin 18)).grade<cell4107.lowerGrade-cell4107.off:=by decide +kernel
def cell4108:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,33,some 33,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4108:(cell4108.cap (3:Fin 18)).grade<cell4108.lowerGrade-cell4108.off:=by decide +kernel
def cell4109:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,34,some 34,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4109:(cell4109.cap (3:Fin 18)).grade<cell4109.lowerGrade-cell4109.off:=by decide +kernel
def cell4110:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,35,some 35,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798]⟩
theorem check4110:(cell4110.cap (3:Fin 18)).grade<cell4110.lowerGrade-cell4110.off:=by decide +kernel
def cell4111:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,36,some 36,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4111:(cell4111.cap (3:Fin 18)).grade<cell4111.lowerGrade-cell4111.off:=by decide +kernel
def cell4112:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,37,some 37,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4112:(cell4112.cap (3:Fin 18)).grade<cell4112.lowerGrade-cell4112.off:=by decide +kernel
def cell4113:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,38,some 38,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4113:(cell4113.cap (3:Fin 18)).grade<cell4113.lowerGrade-cell4113.off:=by decide +kernel
def cell4114:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,39,some 39,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802]⟩
theorem check4114:(cell4114.cap (3:Fin 18)).grade<cell4114.lowerGrade-cell4114.off:=by decide +kernel
def cell4115:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,40,some 40,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4115:(cell4115.cap (3:Fin 18)).grade<cell4115.lowerGrade-cell4115.off:=by decide +kernel
def cell4116:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,41,some 41,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4116:(cell4116.cap (3:Fin 18)).grade<cell4116.lowerGrade-cell4116.off:=by decide +kernel
def cell4117:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,42,some 42,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4117:(cell4117.cap (3:Fin 18)).grade<cell4117.lowerGrade-cell4117.off:=by decide +kernel
def cell4118:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,43,some 43,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4118:(cell4118.cap (3:Fin 18)).grade<cell4118.lowerGrade-cell4118.off:=by decide +kernel
def cell4119:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,44,some 44,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4119:(cell4119.cap (3:Fin 18)).grade<cell4119.lowerGrade-cell4119.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2952

-- Source: Research6969.EarlyJoinHardFit4At140
section Z6969Source2953
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At140
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes103:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨64,650,12,2,51,some 51⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinPairReceipts.route4060 14),
    (EarlyJoinPairReceipts.route4060 15),
    (EarlyJoinPairReceipts.route4060 16),
    (EarlyJoinPairReceipts.route4060 17),
    (EarlyJoinPairReceipts.route4060 18),
    (EarlyJoinPairReceipts.route4080 0),
    (EarlyJoinPairReceipts.route4080 1),
    (EarlyJoinPairReceipts.route4080 2),
    (EarlyJoinPairReceipts.route4080 3),
    (EarlyJoinPairReceipts.route4080 4),
    (EarlyJoinPairReceipts.route4080 5),
    (EarlyJoinPairReceipts.route4080 6),
    (EarlyJoinPairReceipts.route4080 7),
    (EarlyJoinPairReceipts.route4080 8),
    (EarlyJoinPairReceipts.route4080 9),
    (EarlyJoinPairReceipts.route4080 10),
    (EarlyJoinPairReceipts.route4080 11),
    (EarlyJoinPairReceipts.route4080 12),
    (EarlyJoinPairReceipts.route4080 13),
    (EarlyJoinPairReceipts.route4080 14),
    (EarlyJoinPairReceipts.route4080 15),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4096 EarlyJoinPairReceipts.check4096 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4097 EarlyJoinPairReceipts.check4097 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4098 EarlyJoinPairReceipts.check4098 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4099 EarlyJoinPairReceipts.check4099 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4100 EarlyJoinPairReceipts.check4100 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4101 EarlyJoinPairReceipts.check4101 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4102 EarlyJoinPairReceipts.check4102 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4103 EarlyJoinPairReceipts.check4103 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4104 EarlyJoinPairReceipts.check4104 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4105 EarlyJoinPairReceipts.check4105 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4106 EarlyJoinPairReceipts.check4106 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4107 EarlyJoinPairReceipts.check4107 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4108 EarlyJoinPairReceipts.check4108 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4109 EarlyJoinPairReceipts.check4109 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4110 EarlyJoinPairReceipts.check4110 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4111 EarlyJoinPairReceipts.check4111 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4112 EarlyJoinPairReceipts.check4112 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4113 EarlyJoinPairReceipts.check4113 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4114 EarlyJoinPairReceipts.check4114 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4115 EarlyJoinPairReceipts.check4115 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4116 EarlyJoinPairReceipts.check4116 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4117 EarlyJoinPairReceipts.check4117 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4118 EarlyJoinPairReceipts.check4118 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4119 EarlyJoinPairReceipts.check4119 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4120 EarlyJoinPairReceipts.check4120 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4121 EarlyJoinPairReceipts.check4121 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4122 EarlyJoinPairReceipts.check4122 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4123 EarlyJoinPairReceipts.check4123 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4124 EarlyJoinPairReceipts.check4124 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4125 EarlyJoinPairReceipts.check4125 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4126 EarlyJoinPairReceipts.check4126 (none),
    trivial⟩)
theorem case140: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,51,some 51⟩:=EarlyJoinPairRoute.start _ allAxes103
private def leaf104 := (EarlyJoinPairReceipts.route4060 13)
private theorem leaf105:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨64,650,12,2,52,some 52⟩,0,none,288407,none⟩:=EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4074 EarlyJoinPairReceipts.check4074 (none)
private def weight106 := EarlyJoinPairRoute.weight 288407 leaf104 leaf105
theorem case141: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,52,some 52⟩:=EarlyJoinPairRoute.start _ weight106
end Research6969.EarlyJoinHardFit4At140
end Z6969Source2953

-- Source: Research6969.EarlyJoinHardComplete4
section Z6969Source2954
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete4
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_8 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<8):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At000.case0
  · exact EarlyJoinHardFit4At000.case1
  · exact EarlyJoinHardFit4At000.case2
  · exact EarlyJoinHardFit4At000.case3
  · exact EarlyJoinHardFit4At000.case4
  · exact EarlyJoinHardFit4At000.case5
  · exact EarlyJoinHardFit4At000.case6
  · exact EarlyJoinHardFit4At000.case7
private theorem covered8_12 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:8≤j.val) (h:j.val<12):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At000.case8
  · exact EarlyJoinHardFit4At000.case9
  · exact EarlyJoinHardFit4At010.case10
  · exact EarlyJoinHardFit4At010.case11
private theorem covered12_17 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:12≤j.val) (h:j.val<17):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At010.case12
  · exact EarlyJoinHardFit4At010.case13
  · exact EarlyJoinHardFit4At010.case14
  · exact EarlyJoinHardFit4At010.case15
  · exact EarlyJoinHardFit4At010.case16
private theorem covered8_17 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:8≤j.val) (h:j.val<17):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<12
  · exact covered8_12 j l low
  · exact covered12_17 j (by omega) h
private theorem covered0_17 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<17):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<8
  · exact covered0_8 j l low
  · exact covered8_17 j (by omega) h
private theorem covered17_21 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:17≤j.val) (h:j.val<21):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At010.case17
  · exact EarlyJoinHardFit4At010.case18
  · exact EarlyJoinHardFit4At010.case19
  · exact EarlyJoinHardFit4At020.case20
private theorem covered21_26 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:21≤j.val) (h:j.val<26):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At020.case21
  · exact EarlyJoinHardFit4At020.case22
  · exact EarlyJoinHardFit4At020.case23
  · exact EarlyJoinHardFit4At020.case24
  · exact EarlyJoinHardFit4At020.case25
private theorem covered17_26 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:17≤j.val) (h:j.val<26):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<21
  · exact covered17_21 j l low
  · exact covered21_26 j (by omega) h
private theorem covered26_30 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:26≤j.val) (h:j.val<30):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At020.case26
  · exact EarlyJoinHardFit4At020.case27
  · exact EarlyJoinHardFit4At020.case28
  · exact EarlyJoinHardFit4At020.case29
private theorem covered30_35 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:30≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At030.case30
  · exact EarlyJoinHardFit4At030.case31
  · exact EarlyJoinHardFit4At030.case32
  · exact EarlyJoinHardFit4At030.case33
  · exact EarlyJoinHardFit4At030.case34
private theorem covered26_35 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:26≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<30
  · exact covered26_30 j l low
  · exact covered30_35 j (by omega) h
private theorem covered17_35 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:17≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<26
  · exact covered17_26 j l low
  · exact covered26_35 j (by omega) h
private theorem covered0_35 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<17
  · exact covered0_17 j l low
  · exact covered17_35 j (by omega) h
private theorem covered35_39 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<39):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At030.case35
  · exact EarlyJoinHardFit4At030.case36
  · exact EarlyJoinHardFit4At030.case37
  · exact EarlyJoinHardFit4At030.case38
private theorem covered39_44 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:39≤j.val) (h:j.val<44):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At030.case39
  · exact EarlyJoinHardFit4At040.case40
  · exact EarlyJoinHardFit4At040.case41
  · exact EarlyJoinHardFit4At040.case42
  · exact EarlyJoinHardFit4At040.case43
private theorem covered35_44 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<44):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<39
  · exact covered35_39 j l low
  · exact covered39_44 j (by omega) h
private theorem covered44_48 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:44≤j.val) (h:j.val<48):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At040.case44
  · exact EarlyJoinHardFit4At040.case45
  · exact EarlyJoinHardFit4At040.case46
  · exact EarlyJoinHardFit4At040.case47
private theorem covered48_53 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:48≤j.val) (h:j.val<53):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At040.case48
  · exact EarlyJoinHardFit4At040.case49
  · exact EarlyJoinHardFit4At050.case50
  · exact EarlyJoinHardFit4At050.case51
  · exact EarlyJoinHardFit4At050.case52
private theorem covered44_53 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:44≤j.val) (h:j.val<53):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<48
  · exact covered44_48 j l low
  · exact covered48_53 j (by omega) h
private theorem covered35_53 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<53):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<44
  · exact covered35_44 j l low
  · exact covered44_53 j (by omega) h
private theorem covered53_57 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:53≤j.val) (h:j.val<57):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At050.case53
  · exact EarlyJoinHardFit4At050.case54
  · exact EarlyJoinHardFit4At050.case55
  · exact EarlyJoinHardFit4At050.case56
private theorem covered57_62 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:57≤j.val) (h:j.val<62):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At050.case57
  · exact EarlyJoinHardFit4At050.case58
  · exact EarlyJoinHardFit4At050.case59
  · exact EarlyJoinHardFit4At060.case60
  · exact EarlyJoinHardFit4At060.case61
private theorem covered53_62 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:53≤j.val) (h:j.val<62):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<57
  · exact covered53_57 j l low
  · exact covered57_62 j (by omega) h
private theorem covered62_66 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:62≤j.val) (h:j.val<66):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At060.case62
  · exact EarlyJoinHardFit4At060.case63
  · exact EarlyJoinHardFit4At060.case64
  · exact EarlyJoinHardFit4At060.case65
private theorem covered66_71 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:66≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At060.case66
  · exact EarlyJoinHardFit4At060.case67
  · exact EarlyJoinHardFit4At060.case68
  · exact EarlyJoinHardFit4At060.case69
  · exact EarlyJoinHardFit4At070.case70
private theorem covered62_71 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:62≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<66
  · exact covered62_66 j l low
  · exact covered66_71 j (by omega) h
private theorem covered53_71 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:53≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<62
  · exact covered53_62 j l low
  · exact covered62_71 j (by omega) h
private theorem covered35_71 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<53
  · exact covered35_53 j l low
  · exact covered53_71 j (by omega) h
private theorem covered0_71 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<35
  · exact covered0_35 j l low
  · exact covered35_71 j (by omega) h
private theorem covered71_79 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<79):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At070.case71
  · exact EarlyJoinHardFit4At070.case72
  · exact EarlyJoinHardFit4At070.case73
  · exact EarlyJoinHardFit4At070.case74
  · exact EarlyJoinHardFit4At070.case75
  · exact EarlyJoinHardFit4At070.case76
  · exact EarlyJoinHardFit4At070.case77
  · exact EarlyJoinHardFit4At070.case78
private theorem covered79_83 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:79≤j.val) (h:j.val<83):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At070.case79
  · exact EarlyJoinHardFit4At080.case80
  · exact EarlyJoinHardFit4At080.case81
  · exact EarlyJoinHardFit4At080.case82
private theorem covered83_88 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:83≤j.val) (h:j.val<88):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At080.case83
  · exact EarlyJoinHardFit4At080.case84
  · exact EarlyJoinHardFit4At080.case85
  · exact EarlyJoinHardFit4At080.case86
  · exact EarlyJoinHardFit4At080.case87
private theorem covered79_88 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:79≤j.val) (h:j.val<88):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<83
  · exact covered79_83 j l low
  · exact covered83_88 j (by omega) h
private theorem covered71_88 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<88):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<79
  · exact covered71_79 j l low
  · exact covered79_88 j (by omega) h
private theorem covered88_92 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:88≤j.val) (h:j.val<92):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At080.case88
  · exact EarlyJoinHardFit4At080.case89
  · exact EarlyJoinHardFit4At090.case90
  · exact EarlyJoinHardFit4At090.case91
private theorem covered92_97 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:92≤j.val) (h:j.val<97):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At090.case92
  · exact EarlyJoinHardFit4At090.case93
  · exact EarlyJoinHardFit4At090.case94
  · exact EarlyJoinHardFit4At090.case95
  · exact EarlyJoinHardFit4At090.case96
private theorem covered88_97 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:88≤j.val) (h:j.val<97):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<92
  · exact covered88_92 j l low
  · exact covered92_97 j (by omega) h
private theorem covered97_101 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:97≤j.val) (h:j.val<101):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At090.case97
  · exact EarlyJoinHardFit4At090.case98
  · exact EarlyJoinHardFit4At090.case99
  · exact EarlyJoinHardFit4At100.case100
private theorem covered101_106 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:101≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At100.case101
  · exact EarlyJoinHardFit4At100.case102
  · exact EarlyJoinHardFit4At100.case103
  · exact EarlyJoinHardFit4At100.case104
  · exact EarlyJoinHardFit4At100.case105
private theorem covered97_106 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:97≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<101
  · exact covered97_101 j l low
  · exact covered101_106 j (by omega) h
private theorem covered88_106 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:88≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<97
  · exact covered88_97 j l low
  · exact covered97_106 j (by omega) h
private theorem covered71_106 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<88
  · exact covered71_88 j l low
  · exact covered88_106 j (by omega) h
private theorem covered106_110 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<110):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At100.case106
  · exact EarlyJoinHardFit4At100.case107
  · exact EarlyJoinHardFit4At100.case108
  · exact EarlyJoinHardFit4At100.case109
private theorem covered110_115 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:110≤j.val) (h:j.val<115):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At110.case110
  · exact EarlyJoinHardFit4At110.case111
  · exact EarlyJoinHardFit4At110.case112
  · exact EarlyJoinHardFit4At110.case113
  · exact EarlyJoinHardFit4At110.case114
private theorem covered106_115 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<115):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<110
  · exact covered106_110 j l low
  · exact covered110_115 j (by omega) h
private theorem covered115_119 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:115≤j.val) (h:j.val<119):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At110.case115
  · exact EarlyJoinHardFit4At110.case116
  · exact EarlyJoinHardFit4At110.case117
  · exact EarlyJoinHardFit4At110.case118
private theorem covered119_124 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:119≤j.val) (h:j.val<124):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At110.case119
  · exact EarlyJoinHardFit4At120.case120
  · exact EarlyJoinHardFit4At120.case121
  · exact EarlyJoinHardFit4At120.case122
  · exact EarlyJoinHardFit4At120.case123
private theorem covered115_124 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:115≤j.val) (h:j.val<124):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<119
  · exact covered115_119 j l low
  · exact covered119_124 j (by omega) h
private theorem covered106_124 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<124):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<115
  · exact covered106_115 j l low
  · exact covered115_124 j (by omega) h
private theorem covered124_128 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:124≤j.val) (h:j.val<128):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At120.case124
  · exact EarlyJoinHardFit4At120.case125
  · exact EarlyJoinHardFit4At120.case126
  · exact EarlyJoinHardFit4At120.case127
private theorem covered128_133 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:128≤j.val) (h:j.val<133):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At120.case128
  · exact EarlyJoinHardFit4At120.case129
  · exact EarlyJoinHardFit4At130.case130
  · exact EarlyJoinHardFit4At130.case131
  · exact EarlyJoinHardFit4At130.case132
private theorem covered124_133 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:124≤j.val) (h:j.val<133):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<128
  · exact covered124_128 j l low
  · exact covered128_133 j (by omega) h
private theorem covered133_137 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:133≤j.val) (h:j.val<137):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At130.case133
  · exact EarlyJoinHardFit4At130.case134
  · exact EarlyJoinHardFit4At130.case135
  · exact EarlyJoinHardFit4At130.case136
private theorem covered137_142 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:137≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit4At130.case137
  · exact EarlyJoinHardFit4At130.case138
  · exact EarlyJoinHardFit4At130.case139
  · exact EarlyJoinHardFit4At140.case140
  · exact EarlyJoinHardFit4At140.case141
private theorem covered133_142 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:133≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<137
  · exact covered133_137 j l low
  · exact covered137_142 j (by omega) h
private theorem covered124_142 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:124≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<133
  · exact covered124_133 j l low
  · exact covered133_142 j (by omega) h
private theorem covered106_142 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<124
  · exact covered106_124 j l low
  · exact covered124_142 j (by omega) h
private theorem covered71_142 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<106
  · exact covered71_106 j l low
  · exact covered106_142 j (by omega) h
private theorem covered0_142 (j:Fin EarlyJoinHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<71
  · exact covered0_71 j l low
  · exact covered71_142 j (by omega) h
theorem required:EarlyJoinHighPendingSeed4.Required:=fun j=>covered0_142 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete4
end Z6969Source2954

-- Source: Research6969.PairReceipts211
section Z6969Source2955
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4220 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨25,27,9,3,17,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1839]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1840]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1841]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩]
private theorem paid4220 : EarlyJoinStockPairs.checked rows4220 = true := by decide +kernel
theorem route4220 (i : Fin 20) : (rows4220.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4220 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2955

-- Source: Research6969.EarlyJoinHardFit5At000
section Z6969Source2956
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4200 6)
theorem case0: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4200 5)
theorem case1: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4200 4)
theorem case2: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4200 3)
theorem case3: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4200 2)
theorem case4: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4220 10)
theorem case5: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4220 9)
theorem case6: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private theorem allAxes48:EarlyJoinPairRoute.Done (4:Fin 18) ⟨⟨25,27,9,3,17,some 20⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinPairReceipts.route4200 8),
    (EarlyJoinPairReceipts.route4200 9),
    (EarlyJoinPairReceipts.route4200 10),
    (EarlyJoinPairReceipts.route4200 11),
    (EarlyJoinPairReceipts.route4200 12),
    (EarlyJoinPairReceipts.route4200 13),
    (EarlyJoinPairReceipts.route4200 14),
    (EarlyJoinPairReceipts.route4200 15),
    (EarlyJoinPairReceipts.route4200 16),
    (EarlyJoinPairReceipts.route4200 17),
    (EarlyJoinPairReceipts.route4200 18),
    (EarlyJoinPairReceipts.route4200 19),
    (EarlyJoinPairReceipts.route4220 0),
    (EarlyJoinPairReceipts.route4220 1),
    (EarlyJoinPairReceipts.route4220 2),
    (EarlyJoinPairReceipts.route4220 3),
    (EarlyJoinPairReceipts.route4220 4),
    (EarlyJoinPairReceipts.route4220 5),
    (EarlyJoinPairReceipts.route4220 6),
    (EarlyJoinPairReceipts.route4220 7),
    (EarlyJoinPairReceipts.route4220 8),
    trivial⟩)
theorem case7: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,17,some 20⟩:=EarlyJoinPairRoute.start _ allAxes48
private def leaf49 := (EarlyJoinPairReceipts.route4200 7)
theorem case8: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf49
private def leaf50 := (EarlyJoinPairReceipts.route4220 15)
theorem case9: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf50
end Research6969.EarlyJoinHardFit5At000
end Z6969Source2956

-- Source: Research6969.PairReceipts212
section Z6969Source2957
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4240 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨28,32,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257319,[],[]⟩,4,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,3,33,some 40,0,none,385979,[EarlyJoinMeasuredChoices.test1029],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,25,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,19,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,some 0,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,1,some 1,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,2,some 2,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,3,some 3,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,4,some 4,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,5,some 5,257319,[EarlyJoinMeasuredChoices.test62],[]⟩,4,separateIntersection⟩]
private theorem paid4240 : EarlyJoinStockPairs.checked rows4240 = true := by decide +kernel
theorem route4240 (i : Fin 20) : (rows4240.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4240 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2957

-- Source: Research6969.EarlyJoinHardFit5At010
section Z6969Source2958
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4220 14)
theorem case10: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4220 13)
theorem case11: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4220 12)
theorem case12: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4220 11)
theorem case13: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4240 0)
theorem case14: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4220 19)
theorem case15: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4220 18)
theorem case16: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,17,some 18⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4220 17)
theorem case17: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4220 16)
theorem case18: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4240 6)
theorem case19: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit5At010
end Z6969Source2958

-- Source: Research6969.EarlyJoinHardFit5At020
section Z6969Source2959
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit5At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4240 5)
theorem case20: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4240 4)
theorem case21: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4240 3)
theorem case22: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4240 2)
theorem case23: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4240 1)
theorem case24: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4240 13)
theorem case25: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4240 12)
theorem case26: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4240 11)
theorem case27: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,17,some 18⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4240 10)
theorem case28: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,19,some 20⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4240 9)
theorem case29: EarlyJoinNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,21,some 24⟩:=EarlyJoinPairRoute.start _ leaf9
end Research6969.EarlyJoinHardFit5At020
end Z6969Source2959
