import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes22
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts198
section Z6969Source2936
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3960 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,51,some 51,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1779]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1780]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1781]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1782]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1783]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1787]⟩,3,markedAxisIntersection⟩]
private theorem paid3960 : EarlyJoinBridgeStockPairs.checked rows3960 = true := by decide +kernel
theorem route3960 (i : Fin 9) : (rows3960.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3960 i

def cell3969:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check3969:(cell3969.cap (3:Fin 18)).grade<cell3969.lowerGrade-cell3969.off:=by decide +kernel
def cell3970:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check3970:(cell3970.cap (3:Fin 18)).grade<cell3970.lowerGrade-cell3970.off:=by decide +kernel
def cell3971:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check3971:(cell3971.cap (3:Fin 18)).grade<cell3971.lowerGrade-cell3971.off:=by decide +kernel
def cell3972:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check3972:(cell3972.cap (3:Fin 18)).grade<cell3972.lowerGrade-cell3972.off:=by decide +kernel
def cell3973:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check3973:(cell3973.cap (3:Fin 18)).grade<cell3973.lowerGrade-cell3973.off:=by decide +kernel
def cell3974:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check3974:(cell3974.cap (3:Fin 18)).grade<cell3974.lowerGrade-cell3974.off:=by decide +kernel
def cell3975:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check3975:(cell3975.cap (3:Fin 18)).grade<cell3975.lowerGrade-cell3975.off:=by decide +kernel
def cell3976:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check3976:(cell3976.cap (3:Fin 18)).grade<cell3976.lowerGrade-cell3976.off:=by decide +kernel
def cell3977:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check3977:(cell3977.cap (3:Fin 18)).grade<cell3977.lowerGrade-cell3977.off:=by decide +kernel
def cell3978:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check3978:(cell3978.cap (3:Fin 18)).grade<cell3978.lowerGrade-cell3978.off:=by decide +kernel
def cell3979:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check3979:(cell3979.cap (3:Fin 18)).grade<cell3979.lowerGrade-cell3979.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2936

-- Source: Research6969.PairReceipts199
section Z6969Source2937
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3980:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check3980:(cell3980.cap (3:Fin 18)).grade<cell3980.lowerGrade-cell3980.off:=by decide +kernel
def cell3981:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check3981:(cell3981.cap (3:Fin 18)).grade<cell3981.lowerGrade-cell3981.off:=by decide +kernel
def cell3982:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check3982:(cell3982.cap (3:Fin 18)).grade<cell3982.lowerGrade-cell3982.off:=by decide +kernel
def cell3983:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check3983:(cell3983.cap (3:Fin 18)).grade<cell3983.lowerGrade-cell3983.off:=by decide +kernel
def cell3984:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check3984:(cell3984.cap (3:Fin 18)).grade<cell3984.lowerGrade-cell3984.off:=by decide +kernel
def cell3985:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check3985:(cell3985.cap (3:Fin 18)).grade<cell3985.lowerGrade-cell3985.off:=by decide +kernel
def cell3986:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check3986:(cell3986.cap (3:Fin 18)).grade<cell3986.lowerGrade-cell3986.off:=by decide +kernel
def cell3987:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check3987:(cell3987.cap (3:Fin 18)).grade<cell3987.lowerGrade-cell3987.off:=by decide +kernel
def cell3988:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check3988:(cell3988.cap (3:Fin 18)).grade<cell3988.lowerGrade-cell3988.off:=by decide +kernel
def cell3989:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check3989:(cell3989.cap (3:Fin 18)).grade<cell3989.lowerGrade-cell3989.off:=by decide +kernel
def cell3990:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check3990:(cell3990.cap (3:Fin 18)).grade<cell3990.lowerGrade-cell3990.off:=by decide +kernel
def cell3991:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check3991:(cell3991.cap (3:Fin 18)).grade<cell3991.lowerGrade-cell3991.off:=by decide +kernel
def cell3992:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check3992:(cell3992.cap (3:Fin 18)).grade<cell3992.lowerGrade-cell3992.off:=by decide +kernel
def cell3993:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check3993:(cell3993.cap (3:Fin 18)).grade<cell3993.lowerGrade-cell3993.off:=by decide +kernel
def cell3994:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check3994:(cell3994.cap (3:Fin 18)).grade<cell3994.lowerGrade-cell3994.off:=by decide +kernel
def cell3995:EarlyJoinBridgePairCell.Row:=⟨50,63,10,2,51,some 51,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check3995:(cell3995.cap (3:Fin 18)).grade<cell3995.lowerGrade-cell3995.off:=by decide +kernel
private def rows3996 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,2,49,some 50,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,3,⟨(.node 8039775671593069),.intersection,.impossible,289875⟩⟩,
  ⟨⟨50,63,10,2,49,some 50,0,none,289875,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test118],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,45,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test56],[]⟩,3,⟨(.node 30268515783660603),.intersection,.impossible,303832⟩⟩,
  ⟨⟨50,63,10,2,45,some 48,0,none,303832,[EarlyJoinBridgeMeasuredChoices.test174,EarlyJoinBridgeMeasuredChoices.test175],[]⟩,3,surfaceIntersection⟩]
private theorem paid3996 : EarlyJoinBridgeStockPairs.checked rows3996 = true := by decide +kernel
theorem route3996 (i : Fin 4) : (rows3996.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3996 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2937

-- Source: Research6969.EarlyJoinBridgeHardFit4At090
section Z6969Source2938
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit4At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4000 0)
theorem case90: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,41,some 44⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route3996 2)
private def leaf2 := (EarlyJoinBridgePairReceipts.route3996 3)
private def weight3 := EarlyJoinBridgePairRoute.weight 303832 leaf1 leaf2
theorem case91: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,45,some 48⟩:=EarlyJoinBridgePairRoute.start _ weight3
private def leaf4 := (EarlyJoinBridgePairReceipts.route3996 0)
private def leaf5 := (EarlyJoinBridgePairReceipts.route3996 1)
private def weight6 := EarlyJoinBridgePairRoute.weight 289875 leaf4 leaf5
theorem case92: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,49,some 50⟩:=EarlyJoinBridgePairRoute.start _ weight6
private theorem allAxes110:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,51,some 51⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinBridgePairReceipts.route3944 0),
    (EarlyJoinBridgePairReceipts.route3944 1),
    (EarlyJoinBridgePairReceipts.route3944 2),
    (EarlyJoinBridgePairReceipts.route3944 3),
    (EarlyJoinBridgePairReceipts.route3944 4),
    (EarlyJoinBridgePairReceipts.route3944 5),
    (EarlyJoinBridgePairReceipts.route3944 6),
    (EarlyJoinBridgePairReceipts.route3944 7),
    (EarlyJoinBridgePairReceipts.route3944 8),
    (EarlyJoinBridgePairReceipts.route3944 9),
    (EarlyJoinBridgePairReceipts.route3944 10),
    (EarlyJoinBridgePairReceipts.route3944 11),
    (EarlyJoinBridgePairReceipts.route3944 12),
    (EarlyJoinBridgePairReceipts.route3944 13),
    (EarlyJoinBridgePairReceipts.route3944 14),
    (EarlyJoinBridgePairReceipts.route3944 15),
    (EarlyJoinBridgePairReceipts.route3960 0),
    (EarlyJoinBridgePairReceipts.route3960 1),
    (EarlyJoinBridgePairReceipts.route3960 2),
    (EarlyJoinBridgePairReceipts.route3960 3),
    (EarlyJoinBridgePairReceipts.route3960 4),
    (EarlyJoinBridgePairReceipts.route3960 5),
    (EarlyJoinBridgePairReceipts.route3960 6),
    (EarlyJoinBridgePairReceipts.route3960 7),
    (EarlyJoinBridgePairReceipts.route3960 8),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3969 EarlyJoinBridgePairReceipts.check3969 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3970 EarlyJoinBridgePairReceipts.check3970 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3971 EarlyJoinBridgePairReceipts.check3971 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3972 EarlyJoinBridgePairReceipts.check3972 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3973 EarlyJoinBridgePairReceipts.check3973 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3974 EarlyJoinBridgePairReceipts.check3974 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3975 EarlyJoinBridgePairReceipts.check3975 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3976 EarlyJoinBridgePairReceipts.check3976 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3977 EarlyJoinBridgePairReceipts.check3977 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3978 EarlyJoinBridgePairReceipts.check3978 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3979 EarlyJoinBridgePairReceipts.check3979 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3980 EarlyJoinBridgePairReceipts.check3980 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3981 EarlyJoinBridgePairReceipts.check3981 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3982 EarlyJoinBridgePairReceipts.check3982 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3983 EarlyJoinBridgePairReceipts.check3983 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3984 EarlyJoinBridgePairReceipts.check3984 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3985 EarlyJoinBridgePairReceipts.check3985 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3986 EarlyJoinBridgePairReceipts.check3986 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3987 EarlyJoinBridgePairReceipts.check3987 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3988 EarlyJoinBridgePairReceipts.check3988 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3989 EarlyJoinBridgePairReceipts.check3989 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3990 EarlyJoinBridgePairReceipts.check3990 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3991 EarlyJoinBridgePairReceipts.check3991 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3992 EarlyJoinBridgePairReceipts.check3992 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3993 EarlyJoinBridgePairReceipts.check3993 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3994 EarlyJoinBridgePairReceipts.check3994 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3995 EarlyJoinBridgePairReceipts.check3995 (none),
    trivial⟩)
theorem case93: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,51,some 51⟩:=EarlyJoinBridgePairRoute.start _ allAxes110
private theorem allAxes216:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,52,some 52⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 52 ⟨
    (EarlyJoinBridgePairReceipts.route3891 0),
    (EarlyJoinBridgePairReceipts.route3891 1),
    (EarlyJoinBridgePairReceipts.route3891 2),
    (EarlyJoinBridgePairReceipts.route3891 3),
    (EarlyJoinBridgePairReceipts.route3891 4),
    (EarlyJoinBridgePairReceipts.route3891 5),
    (EarlyJoinBridgePairReceipts.route3891 6),
    (EarlyJoinBridgePairReceipts.route3891 7),
    (EarlyJoinBridgePairReceipts.route3891 8),
    (EarlyJoinBridgePairReceipts.route3900 0),
    (EarlyJoinBridgePairReceipts.route3900 1),
    (EarlyJoinBridgePairReceipts.route3900 2),
    (EarlyJoinBridgePairReceipts.route3900 3),
    (EarlyJoinBridgePairReceipts.route3900 4),
    (EarlyJoinBridgePairReceipts.route3900 5),
    (EarlyJoinBridgePairReceipts.route3900 6),
    (EarlyJoinBridgePairReceipts.route3900 7),
    (EarlyJoinBridgePairReceipts.route3900 8),
    (EarlyJoinBridgePairReceipts.route3900 9),
    (EarlyJoinBridgePairReceipts.route3900 10),
    (EarlyJoinBridgePairReceipts.route3900 11),
    (EarlyJoinBridgePairReceipts.route3900 12),
    (EarlyJoinBridgePairReceipts.route3900 13),
    (EarlyJoinBridgePairReceipts.route3900 14),
    (EarlyJoinBridgePairReceipts.route3900 15),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3916 EarlyJoinBridgePairReceipts.check3916 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3917 EarlyJoinBridgePairReceipts.check3917 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3918 EarlyJoinBridgePairReceipts.check3918 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3919 EarlyJoinBridgePairReceipts.check3919 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3920 EarlyJoinBridgePairReceipts.check3920 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3921 EarlyJoinBridgePairReceipts.check3921 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3922 EarlyJoinBridgePairReceipts.check3922 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3923 EarlyJoinBridgePairReceipts.check3923 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3924 EarlyJoinBridgePairReceipts.check3924 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3925 EarlyJoinBridgePairReceipts.check3925 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3926 EarlyJoinBridgePairReceipts.check3926 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3927 EarlyJoinBridgePairReceipts.check3927 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3928 EarlyJoinBridgePairReceipts.check3928 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3929 EarlyJoinBridgePairReceipts.check3929 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3930 EarlyJoinBridgePairReceipts.check3930 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3931 EarlyJoinBridgePairReceipts.check3931 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3932 EarlyJoinBridgePairReceipts.check3932 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3933 EarlyJoinBridgePairReceipts.check3933 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3934 EarlyJoinBridgePairReceipts.check3934 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3935 EarlyJoinBridgePairReceipts.check3935 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3936 EarlyJoinBridgePairReceipts.check3936 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3937 EarlyJoinBridgePairReceipts.check3937 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3938 EarlyJoinBridgePairReceipts.check3938 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3939 EarlyJoinBridgePairReceipts.check3939 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3940 EarlyJoinBridgePairReceipts.check3940 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3941 EarlyJoinBridgePairReceipts.check3941 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3942 EarlyJoinBridgePairReceipts.check3942 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3943 EarlyJoinBridgePairReceipts.check3943 (none),
    trivial⟩)
theorem case94: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,52,some 52⟩:=EarlyJoinBridgePairRoute.start _ allAxes216
private theorem allAxes324:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,53,some 53⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 53 ⟨
    (EarlyJoinBridgePairReceipts.route3837 0),
    (EarlyJoinBridgePairReceipts.route3837 1),
    (EarlyJoinBridgePairReceipts.route3837 2),
    (EarlyJoinBridgePairReceipts.route3840 0),
    (EarlyJoinBridgePairReceipts.route3840 1),
    (EarlyJoinBridgePairReceipts.route3840 2),
    (EarlyJoinBridgePairReceipts.route3840 3),
    (EarlyJoinBridgePairReceipts.route3840 4),
    (EarlyJoinBridgePairReceipts.route3840 5),
    (EarlyJoinBridgePairReceipts.route3840 6),
    (EarlyJoinBridgePairReceipts.route3840 7),
    (EarlyJoinBridgePairReceipts.route3840 8),
    (EarlyJoinBridgePairReceipts.route3840 9),
    (EarlyJoinBridgePairReceipts.route3840 10),
    (EarlyJoinBridgePairReceipts.route3840 11),
    (EarlyJoinBridgePairReceipts.route3840 12),
    (EarlyJoinBridgePairReceipts.route3840 13),
    (EarlyJoinBridgePairReceipts.route3840 14),
    (EarlyJoinBridgePairReceipts.route3840 15),
    (EarlyJoinBridgePairReceipts.route3840 16),
    (EarlyJoinBridgePairReceipts.route3840 17),
    (EarlyJoinBridgePairReceipts.route3840 18),
    (EarlyJoinBridgePairReceipts.route3840 19),
    (EarlyJoinBridgePairReceipts.route3860 0),
    (EarlyJoinBridgePairReceipts.route3860 1),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3862 EarlyJoinBridgePairReceipts.check3862 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3863 EarlyJoinBridgePairReceipts.check3863 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3864 EarlyJoinBridgePairReceipts.check3864 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3865 EarlyJoinBridgePairReceipts.check3865 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3866 EarlyJoinBridgePairReceipts.check3866 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3867 EarlyJoinBridgePairReceipts.check3867 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3868 EarlyJoinBridgePairReceipts.check3868 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3869 EarlyJoinBridgePairReceipts.check3869 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3870 EarlyJoinBridgePairReceipts.check3870 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3871 EarlyJoinBridgePairReceipts.check3871 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3872 EarlyJoinBridgePairReceipts.check3872 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3873 EarlyJoinBridgePairReceipts.check3873 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3874 EarlyJoinBridgePairReceipts.check3874 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3875 EarlyJoinBridgePairReceipts.check3875 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3876 EarlyJoinBridgePairReceipts.check3876 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3877 EarlyJoinBridgePairReceipts.check3877 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3878 EarlyJoinBridgePairReceipts.check3878 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3879 EarlyJoinBridgePairReceipts.check3879 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3880 EarlyJoinBridgePairReceipts.check3880 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3881 EarlyJoinBridgePairReceipts.check3881 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3882 EarlyJoinBridgePairReceipts.check3882 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3883 EarlyJoinBridgePairReceipts.check3883 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3884 EarlyJoinBridgePairReceipts.check3884 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3885 EarlyJoinBridgePairReceipts.check3885 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3886 EarlyJoinBridgePairReceipts.check3886 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3887 EarlyJoinBridgePairReceipts.check3887 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3888 EarlyJoinBridgePairReceipts.check3888 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3889 EarlyJoinBridgePairReceipts.check3889 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3890 EarlyJoinBridgePairReceipts.check3890 (none),
    trivial⟩)
theorem case95: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,53,some 53⟩:=EarlyJoinBridgePairRoute.start _ allAxes324
private theorem allAxes434:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,54,some 54⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 54 ⟨
    (EarlyJoinBridgePairReceipts.route3782 0),
    (EarlyJoinBridgePairReceipts.route3782 1),
    (EarlyJoinBridgePairReceipts.route3782 2),
    (EarlyJoinBridgePairReceipts.route3782 3),
    (EarlyJoinBridgePairReceipts.route3782 4),
    (EarlyJoinBridgePairReceipts.route3782 5),
    (EarlyJoinBridgePairReceipts.route3782 6),
    (EarlyJoinBridgePairReceipts.route3782 7),
    (EarlyJoinBridgePairReceipts.route3782 8),
    (EarlyJoinBridgePairReceipts.route3782 9),
    (EarlyJoinBridgePairReceipts.route3782 10),
    (EarlyJoinBridgePairReceipts.route3782 11),
    (EarlyJoinBridgePairReceipts.route3782 12),
    (EarlyJoinBridgePairReceipts.route3782 13),
    (EarlyJoinBridgePairReceipts.route3782 14),
    (EarlyJoinBridgePairReceipts.route3782 15),
    (EarlyJoinBridgePairReceipts.route3782 16),
    (EarlyJoinBridgePairReceipts.route3782 17),
    (EarlyJoinBridgePairReceipts.route3800 0),
    (EarlyJoinBridgePairReceipts.route3800 1),
    (EarlyJoinBridgePairReceipts.route3800 2),
    (EarlyJoinBridgePairReceipts.route3800 3),
    (EarlyJoinBridgePairReceipts.route3800 4),
    (EarlyJoinBridgePairReceipts.route3800 5),
    (EarlyJoinBridgePairReceipts.route3800 6),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3807 EarlyJoinBridgePairReceipts.check3807 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3808 EarlyJoinBridgePairReceipts.check3808 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3809 EarlyJoinBridgePairReceipts.check3809 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3810 EarlyJoinBridgePairReceipts.check3810 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3811 EarlyJoinBridgePairReceipts.check3811 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3812 EarlyJoinBridgePairReceipts.check3812 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3813 EarlyJoinBridgePairReceipts.check3813 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3814 EarlyJoinBridgePairReceipts.check3814 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3815 EarlyJoinBridgePairReceipts.check3815 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3816 EarlyJoinBridgePairReceipts.check3816 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3817 EarlyJoinBridgePairReceipts.check3817 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3818 EarlyJoinBridgePairReceipts.check3818 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3819 EarlyJoinBridgePairReceipts.check3819 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3820 EarlyJoinBridgePairReceipts.check3820 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3821 EarlyJoinBridgePairReceipts.check3821 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3822 EarlyJoinBridgePairReceipts.check3822 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3823 EarlyJoinBridgePairReceipts.check3823 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3824 EarlyJoinBridgePairReceipts.check3824 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3825 EarlyJoinBridgePairReceipts.check3825 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3826 EarlyJoinBridgePairReceipts.check3826 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3827 EarlyJoinBridgePairReceipts.check3827 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3828 EarlyJoinBridgePairReceipts.check3828 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3829 EarlyJoinBridgePairReceipts.check3829 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3830 EarlyJoinBridgePairReceipts.check3830 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3831 EarlyJoinBridgePairReceipts.check3831 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3832 EarlyJoinBridgePairReceipts.check3832 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3833 EarlyJoinBridgePairReceipts.check3833 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3834 EarlyJoinBridgePairReceipts.check3834 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3835 EarlyJoinBridgePairReceipts.check3835 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3836 EarlyJoinBridgePairReceipts.check3836 (none),
    trivial⟩)
theorem case96: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,54,some 54⟩:=EarlyJoinBridgePairRoute.start _ allAxes434
private theorem allAxes546:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,55,some 55⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 55 ⟨
    (EarlyJoinBridgePairReceipts.route3726 0),
    (EarlyJoinBridgePairReceipts.route3726 1),
    (EarlyJoinBridgePairReceipts.route3726 2),
    (EarlyJoinBridgePairReceipts.route3726 3),
    (EarlyJoinBridgePairReceipts.route3726 4),
    (EarlyJoinBridgePairReceipts.route3726 5),
    (EarlyJoinBridgePairReceipts.route3726 6),
    (EarlyJoinBridgePairReceipts.route3726 7),
    (EarlyJoinBridgePairReceipts.route3726 8),
    (EarlyJoinBridgePairReceipts.route3726 9),
    (EarlyJoinBridgePairReceipts.route3726 10),
    (EarlyJoinBridgePairReceipts.route3726 11),
    (EarlyJoinBridgePairReceipts.route3726 12),
    (EarlyJoinBridgePairReceipts.route3726 13),
    (EarlyJoinBridgePairReceipts.route3740 0),
    (EarlyJoinBridgePairReceipts.route3740 1),
    (EarlyJoinBridgePairReceipts.route3740 2),
    (EarlyJoinBridgePairReceipts.route3740 3),
    (EarlyJoinBridgePairReceipts.route3740 4),
    (EarlyJoinBridgePairReceipts.route3740 5),
    (EarlyJoinBridgePairReceipts.route3740 6),
    (EarlyJoinBridgePairReceipts.route3740 7),
    (EarlyJoinBridgePairReceipts.route3740 8),
    (EarlyJoinBridgePairReceipts.route3740 9),
    (EarlyJoinBridgePairReceipts.route3740 10),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3751 EarlyJoinBridgePairReceipts.check3751 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3752 EarlyJoinBridgePairReceipts.check3752 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3753 EarlyJoinBridgePairReceipts.check3753 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3754 EarlyJoinBridgePairReceipts.check3754 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3755 EarlyJoinBridgePairReceipts.check3755 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3756 EarlyJoinBridgePairReceipts.check3756 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3757 EarlyJoinBridgePairReceipts.check3757 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3758 EarlyJoinBridgePairReceipts.check3758 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3759 EarlyJoinBridgePairReceipts.check3759 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3760 EarlyJoinBridgePairReceipts.check3760 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3761 EarlyJoinBridgePairReceipts.check3761 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3762 EarlyJoinBridgePairReceipts.check3762 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3763 EarlyJoinBridgePairReceipts.check3763 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3764 EarlyJoinBridgePairReceipts.check3764 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3765 EarlyJoinBridgePairReceipts.check3765 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3766 EarlyJoinBridgePairReceipts.check3766 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3767 EarlyJoinBridgePairReceipts.check3767 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3768 EarlyJoinBridgePairReceipts.check3768 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3769 EarlyJoinBridgePairReceipts.check3769 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3770 EarlyJoinBridgePairReceipts.check3770 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3771 EarlyJoinBridgePairReceipts.check3771 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3772 EarlyJoinBridgePairReceipts.check3772 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3773 EarlyJoinBridgePairReceipts.check3773 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3774 EarlyJoinBridgePairReceipts.check3774 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3775 EarlyJoinBridgePairReceipts.check3775 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3776 EarlyJoinBridgePairReceipts.check3776 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3777 EarlyJoinBridgePairReceipts.check3777 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3778 EarlyJoinBridgePairReceipts.check3778 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3779 EarlyJoinBridgePairReceipts.check3779 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3780 EarlyJoinBridgePairReceipts.check3780 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3781 EarlyJoinBridgePairReceipts.check3781 (none),
    trivial⟩)
theorem case97: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,55,some 55⟩:=EarlyJoinBridgePairRoute.start _ allAxes546
private theorem allAxes660:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,56,some 56⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 56 ⟨
    (EarlyJoinBridgePairReceipts.route3669 0),
    (EarlyJoinBridgePairReceipts.route3669 1),
    (EarlyJoinBridgePairReceipts.route3669 2),
    (EarlyJoinBridgePairReceipts.route3669 3),
    (EarlyJoinBridgePairReceipts.route3669 4),
    (EarlyJoinBridgePairReceipts.route3669 5),
    (EarlyJoinBridgePairReceipts.route3669 6),
    (EarlyJoinBridgePairReceipts.route3669 7),
    (EarlyJoinBridgePairReceipts.route3669 8),
    (EarlyJoinBridgePairReceipts.route3669 9),
    (EarlyJoinBridgePairReceipts.route3669 10),
    (EarlyJoinBridgePairReceipts.route3680 0),
    (EarlyJoinBridgePairReceipts.route3680 1),
    (EarlyJoinBridgePairReceipts.route3680 2),
    (EarlyJoinBridgePairReceipts.route3680 3),
    (EarlyJoinBridgePairReceipts.route3680 4),
    (EarlyJoinBridgePairReceipts.route3680 5),
    (EarlyJoinBridgePairReceipts.route3680 6),
    (EarlyJoinBridgePairReceipts.route3680 7),
    (EarlyJoinBridgePairReceipts.route3680 8),
    (EarlyJoinBridgePairReceipts.route3680 9),
    (EarlyJoinBridgePairReceipts.route3680 10),
    (EarlyJoinBridgePairReceipts.route3680 11),
    (EarlyJoinBridgePairReceipts.route3680 12),
    (EarlyJoinBridgePairReceipts.route3680 13),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3694 EarlyJoinBridgePairReceipts.check3694 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3695 EarlyJoinBridgePairReceipts.check3695 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3696 EarlyJoinBridgePairReceipts.check3696 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3697 EarlyJoinBridgePairReceipts.check3697 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3698 EarlyJoinBridgePairReceipts.check3698 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3699 EarlyJoinBridgePairReceipts.check3699 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3700 EarlyJoinBridgePairReceipts.check3700 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3701 EarlyJoinBridgePairReceipts.check3701 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3702 EarlyJoinBridgePairReceipts.check3702 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3703 EarlyJoinBridgePairReceipts.check3703 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3704 EarlyJoinBridgePairReceipts.check3704 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3705 EarlyJoinBridgePairReceipts.check3705 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3706 EarlyJoinBridgePairReceipts.check3706 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3707 EarlyJoinBridgePairReceipts.check3707 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3708 EarlyJoinBridgePairReceipts.check3708 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3709 EarlyJoinBridgePairReceipts.check3709 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3710 EarlyJoinBridgePairReceipts.check3710 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3711 EarlyJoinBridgePairReceipts.check3711 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3712 EarlyJoinBridgePairReceipts.check3712 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3713 EarlyJoinBridgePairReceipts.check3713 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3714 EarlyJoinBridgePairReceipts.check3714 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3715 EarlyJoinBridgePairReceipts.check3715 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3716 EarlyJoinBridgePairReceipts.check3716 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3717 EarlyJoinBridgePairReceipts.check3717 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3718 EarlyJoinBridgePairReceipts.check3718 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3719 EarlyJoinBridgePairReceipts.check3719 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3720 EarlyJoinBridgePairReceipts.check3720 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3721 EarlyJoinBridgePairReceipts.check3721 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3722 EarlyJoinBridgePairReceipts.check3722 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3723 EarlyJoinBridgePairReceipts.check3723 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3724 EarlyJoinBridgePairReceipts.check3724 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3725 EarlyJoinBridgePairReceipts.check3725 (none),
    trivial⟩)
theorem case98: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,56,some 56⟩:=EarlyJoinBridgePairRoute.start _ allAxes660
private theorem allAxes776:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,57,some 57⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 57 ⟨
    (EarlyJoinBridgePairReceipts.route3600 11),
    (EarlyJoinBridgePairReceipts.route3600 12),
    (EarlyJoinBridgePairReceipts.route3600 13),
    (EarlyJoinBridgePairReceipts.route3600 14),
    (EarlyJoinBridgePairReceipts.route3600 15),
    (EarlyJoinBridgePairReceipts.route3600 16),
    (EarlyJoinBridgePairReceipts.route3600 17),
    (EarlyJoinBridgePairReceipts.route3600 18),
    (EarlyJoinBridgePairReceipts.route3600 19),
    (EarlyJoinBridgePairReceipts.route3620 0),
    (EarlyJoinBridgePairReceipts.route3620 1),
    (EarlyJoinBridgePairReceipts.route3620 2),
    (EarlyJoinBridgePairReceipts.route3620 3),
    (EarlyJoinBridgePairReceipts.route3620 4),
    (EarlyJoinBridgePairReceipts.route3620 5),
    (EarlyJoinBridgePairReceipts.route3620 6),
    (EarlyJoinBridgePairReceipts.route3620 7),
    (EarlyJoinBridgePairReceipts.route3620 8),
    (EarlyJoinBridgePairReceipts.route3620 9),
    (EarlyJoinBridgePairReceipts.route3620 10),
    (EarlyJoinBridgePairReceipts.route3620 11),
    (EarlyJoinBridgePairReceipts.route3620 12),
    (EarlyJoinBridgePairReceipts.route3620 13),
    (EarlyJoinBridgePairReceipts.route3620 14),
    (EarlyJoinBridgePairReceipts.route3620 15),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3636 EarlyJoinBridgePairReceipts.check3636 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3637 EarlyJoinBridgePairReceipts.check3637 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3638 EarlyJoinBridgePairReceipts.check3638 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3639 EarlyJoinBridgePairReceipts.check3639 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3640 EarlyJoinBridgePairReceipts.check3640 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3641 EarlyJoinBridgePairReceipts.check3641 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3642 EarlyJoinBridgePairReceipts.check3642 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3643 EarlyJoinBridgePairReceipts.check3643 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3644 EarlyJoinBridgePairReceipts.check3644 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3645 EarlyJoinBridgePairReceipts.check3645 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3646 EarlyJoinBridgePairReceipts.check3646 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3647 EarlyJoinBridgePairReceipts.check3647 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3648 EarlyJoinBridgePairReceipts.check3648 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3649 EarlyJoinBridgePairReceipts.check3649 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3650 EarlyJoinBridgePairReceipts.check3650 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3651 EarlyJoinBridgePairReceipts.check3651 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3652 EarlyJoinBridgePairReceipts.check3652 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3653 EarlyJoinBridgePairReceipts.check3653 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3654 EarlyJoinBridgePairReceipts.check3654 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3655 EarlyJoinBridgePairReceipts.check3655 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3656 EarlyJoinBridgePairReceipts.check3656 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3657 EarlyJoinBridgePairReceipts.check3657 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3658 EarlyJoinBridgePairReceipts.check3658 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3659 EarlyJoinBridgePairReceipts.check3659 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3660 EarlyJoinBridgePairReceipts.check3660 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3661 EarlyJoinBridgePairReceipts.check3661 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3662 EarlyJoinBridgePairReceipts.check3662 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3663 EarlyJoinBridgePairReceipts.check3663 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3664 EarlyJoinBridgePairReceipts.check3664 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3665 EarlyJoinBridgePairReceipts.check3665 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3666 EarlyJoinBridgePairReceipts.check3666 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3667 EarlyJoinBridgePairReceipts.check3667 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3668 EarlyJoinBridgePairReceipts.check3668 (none),
    trivial⟩)
theorem case99: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,57,some 57⟩:=EarlyJoinBridgePairRoute.start _ allAxes776
end Research6969.EarlyJoinBridgeHardFit4At090
end Z6969Source2938

-- Source: Research6969.PairReceipts202
section Z6969Source2939
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4040 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test831],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,3,separateIntersection⟩]
private theorem paid4040 : EarlyJoinBridgeStockPairs.checked rows4040 = true := by decide +kernel
theorem route4040 (i : Fin 20) : (rows4040.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4040 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2939

-- Source: Research6969.PairReceipts203
section Z6969Source2940
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4060 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,16,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test807],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,15,some 15,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 14,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,4,some 8,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test671],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨64,650,12,1,49,some 64,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test5,EarlyJoinBridgeMeasuredChoices.test6],[]⟩,3,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,650,12,1,41,some 48,0,none,128638,[EarlyJoinBridgeMeasuredChoices.test3,EarlyJoinBridgeMeasuredChoices.test4],[]⟩,3,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,650,12,2,52,some 52,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test69],[]⟩,3,⟨(.node 8039102619303260),.intersection,.impossible,288365⟩⟩,
  ⟨⟨64,650,12,2,51,some 51,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩]
private theorem paid4060 : EarlyJoinBridgeStockPairs.checked rows4060 = true := by decide +kernel
theorem route4060 (i : Fin 19) : (rows4060.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4060 i

def cell4074:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,52,some 52,0,none,288365,[EarlyJoinBridgeMeasuredChoices.test116,EarlyJoinBridgeMeasuredChoices.test117],[]⟩
theorem check4074:(cell4074.cap (3:Fin 18)).grade<cell4074.lowerGrade-cell4074.off:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2940

-- Source: Research6969.EarlyJoinBridgeHardFit4At100
section Z6969Source2941
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit4At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route3600 9)
private def leaf1 := (EarlyJoinBridgePairReceipts.route3600 10)
private def weight2 := EarlyJoinBridgePairRoute.weight 283480 leaf0 leaf1
theorem case100: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,58,some 58⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route3600 8)
theorem case101: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,59,some 60⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route3600 7)
theorem case102: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,61,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4060 10)
theorem case103: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4060 9)
theorem case104: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4060 8)
theorem case105: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,13,some 14⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4060 7)
theorem case106: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,15,some 15⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4060 6)
theorem case107: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,16,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf9
private theorem allAxes45:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,3,17,some 17⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinBridgePairReceipts.route4040 8),
    (EarlyJoinBridgePairReceipts.route4040 9),
    (EarlyJoinBridgePairReceipts.route4040 10),
    (EarlyJoinBridgePairReceipts.route4040 11),
    (EarlyJoinBridgePairReceipts.route4040 12),
    (EarlyJoinBridgePairReceipts.route4040 13),
    (EarlyJoinBridgePairReceipts.route4040 14),
    (EarlyJoinBridgePairReceipts.route4040 15),
    (EarlyJoinBridgePairReceipts.route4040 16),
    (EarlyJoinBridgePairReceipts.route4040 17),
    (EarlyJoinBridgePairReceipts.route4040 18),
    (EarlyJoinBridgePairReceipts.route4040 19),
    (EarlyJoinBridgePairReceipts.route4060 0),
    (EarlyJoinBridgePairReceipts.route4060 1),
    (EarlyJoinBridgePairReceipts.route4060 2),
    (EarlyJoinBridgePairReceipts.route4060 3),
    (EarlyJoinBridgePairReceipts.route4060 4),
    (EarlyJoinBridgePairReceipts.route4060 5),
    trivial⟩)
theorem case108: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,17,some 17⟩:=EarlyJoinBridgePairRoute.start _ allAxes45
private def leaf46 := (EarlyJoinBridgePairReceipts.route4040 7)
theorem case109: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,18,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf46
end Research6969.EarlyJoinBridgeHardFit4At100
end Z6969Source2941

-- Source: Research6969.PairReceipts201
section Z6969Source2942
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4020 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,29,some 30,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test977],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,27,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test952],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 26,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,23,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test896],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test882],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test856],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,3,separateIntersection⟩]
private theorem paid4020 : EarlyJoinBridgeStockPairs.checked rows4020 = true := by decide +kernel
theorem route4020 (i : Fin 20) : (rows4020.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4020 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2942

-- Source: Research6969.EarlyJoinBridgeHardFit4At110
section Z6969Source2943
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit4At110
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes39:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨50,63,10,3,19,some 19⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinBridgePairReceipts.route4020 7),
    (EarlyJoinBridgePairReceipts.route4020 8),
    (EarlyJoinBridgePairReceipts.route4020 9),
    (EarlyJoinBridgePairReceipts.route4020 10),
    (EarlyJoinBridgePairReceipts.route4020 11),
    (EarlyJoinBridgePairReceipts.route4020 12),
    (EarlyJoinBridgePairReceipts.route4020 13),
    (EarlyJoinBridgePairReceipts.route4020 14),
    (EarlyJoinBridgePairReceipts.route4020 15),
    (EarlyJoinBridgePairReceipts.route4020 16),
    (EarlyJoinBridgePairReceipts.route4020 17),
    (EarlyJoinBridgePairReceipts.route4020 18),
    (EarlyJoinBridgePairReceipts.route4020 19),
    (EarlyJoinBridgePairReceipts.route4040 0),
    (EarlyJoinBridgePairReceipts.route4040 1),
    (EarlyJoinBridgePairReceipts.route4040 2),
    (EarlyJoinBridgePairReceipts.route4040 3),
    (EarlyJoinBridgePairReceipts.route4040 4),
    (EarlyJoinBridgePairReceipts.route4040 5),
    (EarlyJoinBridgePairReceipts.route4040 6),
    trivial⟩)
theorem case110: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,19,some 19⟩:=EarlyJoinBridgePairRoute.start _ allAxes39
private def leaf40 := (EarlyJoinBridgePairReceipts.route4020 6)
theorem case111: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,20,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf40
private def leaf41 := (EarlyJoinBridgePairReceipts.route4020 5)
theorem case112: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,21,some 21⟩:=EarlyJoinBridgePairRoute.start _ leaf41
private def leaf42 := (EarlyJoinBridgePairReceipts.route4020 4)
theorem case113: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,22,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf42
private def leaf43 := (EarlyJoinBridgePairReceipts.route4020 3)
theorem case114: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf43
private def leaf44 := (EarlyJoinBridgePairReceipts.route4020 2)
theorem case115: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ leaf44
private def leaf45 := (EarlyJoinBridgePairReceipts.route4020 1)
theorem case116: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf45
private def leaf46 := (EarlyJoinBridgePairReceipts.route4020 0)
theorem case117: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,29,some 30⟩:=EarlyJoinBridgePairRoute.start _ leaf46
private def leaf47 := (EarlyJoinBridgePairReceipts.route4000 19)
theorem case118: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,31,some 32⟩:=EarlyJoinBridgePairRoute.start _ leaf47
private def leaf48 := (EarlyJoinBridgePairReceipts.route4000 18)
theorem case119: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ leaf48
end Research6969.EarlyJoinBridgeHardFit4At110
end Z6969Source2943

-- Source: Research6969.PairReceipts209
section Z6969Source2944
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4180 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,650,12,2,47,some 48,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test57,EarlyJoinBridgeMeasuredChoices.test58],[]⟩,3,⟨(.node 30268515783660603),.intersection,.impossible,303832⟩⟩,
  ⟨⟨64,650,12,2,47,some 48,0,none,303832,[EarlyJoinBridgeMeasuredChoices.test170,EarlyJoinBridgeMeasuredChoices.test171],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,45,some 46,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test55,EarlyJoinBridgeMeasuredChoices.test56],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,41,some 44,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test49,EarlyJoinBridgeMeasuredChoices.test50],[]⟩,3,⟨(.node 8042552035299629),.intersection,.impossible,294050⟩⟩,
  ⟨⟨64,650,12,2,41,some 44,0,none,294050,[EarlyJoinBridgeMeasuredChoices.test124,EarlyJoinBridgeMeasuredChoices.test140],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,37,some 40,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test45,EarlyJoinBridgeMeasuredChoices.test46],[]⟩,3,⟨(.node 8044989044962216),.intersection,.impossible,296537⟩⟩,
  ⟨⟨64,650,12,2,37,some 40,0,none,296537,[EarlyJoinBridgeMeasuredChoices.test158],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,33,some 36,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test43,EarlyJoinBridgeMeasuredChoices.test44],[]⟩,3,⟨(.node 8048174067813451),.intersection,.impossible,298787⟩⟩,
  ⟨⟨64,650,12,2,33,some 36,0,none,298787,[EarlyJoinBridgeMeasuredChoices.test156,EarlyJoinBridgeMeasuredChoices.test161],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,29,some 32,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test39],[]⟩,3,⟨(.node 8052473072710244),.intersection,.impossible,300800⟩⟩,
  ⟨⟨64,650,12,2,29,some 32,0,none,300800,[EarlyJoinBridgeMeasuredChoices.test164,EarlyJoinBridgeMeasuredChoices.test165],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,27,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test37],[]⟩,3,⟨(.node 8059959167344767),.intersection,.impossible,302577⟩⟩,
  ⟨⟨64,650,12,2,27,some 28,0,none,302577,[EarlyJoinBridgeMeasuredChoices.test168,EarlyJoinBridgeMeasuredChoices.test169],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,25,some 26,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test35,EarlyJoinBridgeMeasuredChoices.test36],[]⟩,3,⟨(.node 8066455423319456),.intersection,.impossible,303376⟩⟩,
  ⟨⟨64,650,12,2,25,some 26,0,none,303376,[EarlyJoinBridgeMeasuredChoices.test167,EarlyJoinBridgeMeasuredChoices.test172],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,23,some 24,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test29,EarlyJoinBridgeMeasuredChoices.test32],[]⟩,3,⟨(.node 30786469546942771),.intersection,.impossible,307238⟩⟩,
  ⟨⟨64,650,12,2,23,some 24,0,none,307238,[EarlyJoinBridgeMeasuredChoices.test425],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,21,some 22,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test25,EarlyJoinBridgeMeasuredChoices.test26],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,17,some 20,0,none,257277,[],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,13,some 16,0,none,257277,[],[]⟩,3,surfaceWhole⟩]
private theorem paid4180 : EarlyJoinBridgeStockPairs.checked rows4180 = true := by decide +kernel
theorem route4180 (i : Fin 20) : (rows4180.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4180 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2944

-- Source: Research6969.PairReceipts210
section Z6969Source2945
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4200 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,650,12,2,9,some 12,0,none,257277,[],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,4,some 8,0,none,257277,[],[]⟩,3,⟨.surface,.whole,.surface,0⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,4,markedIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,4,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,4,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,4,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,4,markedAxisIntersection⟩]
private theorem paid4200 : EarlyJoinBridgeStockPairs.checked rows4200 = true := by decide +kernel
theorem route4200 (i : Fin 20) : (rows4200.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4200 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2945

-- Source: Research6969.EarlyJoinBridgeHardFit4At120
section Z6969Source2946
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit4At120
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4000 17)
theorem case120: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,37,some 38⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4000 16)
theorem case121: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,39,some 40⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4060 12)
theorem case122: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,1,41,some 48⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4060 11)
theorem case123: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,1,49,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4200 1)
theorem case124: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4200 0)
theorem case125: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4180 19)
theorem case126: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4180 18)
theorem case127: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4180 17)
theorem case128: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,21,some 22⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4180 15)
private def leaf10 := (EarlyJoinBridgePairReceipts.route4180 16)
private def weight11 := EarlyJoinBridgePairRoute.weight 307238 leaf9 leaf10
theorem case129: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,23,some 24⟩:=EarlyJoinBridgePairRoute.start _ weight11
end Research6969.EarlyJoinBridgeHardFit4At120
end Z6969Source2946

-- Source: Research6969.PairReceipts206
section Z6969Source2947
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4120:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4120:(cell4120.cap (3:Fin 18)).grade<cell4120.lowerGrade-cell4120.off:=by decide +kernel
def cell4121:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4121:(cell4121.cap (3:Fin 18)).grade<cell4121.lowerGrade-cell4121.off:=by decide +kernel
def cell4122:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4122:(cell4122.cap (3:Fin 18)).grade<cell4122.lowerGrade-cell4122.off:=by decide +kernel
def cell4123:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4123:(cell4123.cap (3:Fin 18)).grade<cell4123.lowerGrade-cell4123.off:=by decide +kernel
def cell4124:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4124:(cell4124.cap (3:Fin 18)).grade<cell4124.lowerGrade-cell4124.off:=by decide +kernel
def cell4125:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4125:(cell4125.cap (3:Fin 18)).grade<cell4125.lowerGrade-cell4125.off:=by decide +kernel
def cell4126:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,51,some 51,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1813,EarlyJoinBridgeAxisChoices.test1814]⟩
theorem check4126:(cell4126.cap (3:Fin 18)).grade<cell4126.lowerGrade-cell4126.off:=by decide +kernel
private def rows4127 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,650,12,2,50,some 50,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1774]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1775]⟩,3,separateWhole⟩]
private theorem paid4127 : EarlyJoinBridgeStockPairs.checked rows4127 = true := by decide +kernel
theorem route4127 (i : Fin 13) : (rows4127.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4127 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2947

-- Source: Research6969.PairReceipts207
section Z6969Source2948
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4140 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,650,12,2,50,some 50,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1776]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1777]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1778]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1779]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1780]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1781]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1782]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1783]⟩,3,markedAxisWhole⟩]
private theorem paid4140 : EarlyJoinBridgeStockPairs.checked rows4140 = true := by decide +kernel
theorem route4140 (i : Fin 8) : (rows4140.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4140 i

def cell4148:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4148:(cell4148.cap (3:Fin 18)).grade<cell4148.lowerGrade-cell4148.off:=by decide +kernel
def cell4149:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4149:(cell4149.cap (3:Fin 18)).grade<cell4149.lowerGrade-cell4149.off:=by decide +kernel
def cell4150:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4150:(cell4150.cap (3:Fin 18)).grade<cell4150.lowerGrade-cell4150.off:=by decide +kernel
def cell4151:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4151:(cell4151.cap (3:Fin 18)).grade<cell4151.lowerGrade-cell4151.off:=by decide +kernel
def cell4152:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4152:(cell4152.cap (3:Fin 18)).grade<cell4152.lowerGrade-cell4152.off:=by decide +kernel
def cell4153:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4153:(cell4153.cap (3:Fin 18)).grade<cell4153.lowerGrade-cell4153.off:=by decide +kernel
def cell4154:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4154:(cell4154.cap (3:Fin 18)).grade<cell4154.lowerGrade-cell4154.off:=by decide +kernel
def cell4155:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4155:(cell4155.cap (3:Fin 18)).grade<cell4155.lowerGrade-cell4155.off:=by decide +kernel
def cell4156:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4156:(cell4156.cap (3:Fin 18)).grade<cell4156.lowerGrade-cell4156.off:=by decide +kernel
def cell4157:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4157:(cell4157.cap (3:Fin 18)).grade<cell4157.lowerGrade-cell4157.off:=by decide +kernel
def cell4158:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4158:(cell4158.cap (3:Fin 18)).grade<cell4158.lowerGrade-cell4158.off:=by decide +kernel
def cell4159:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4159:(cell4159.cap (3:Fin 18)).grade<cell4159.lowerGrade-cell4159.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2948

-- Source: Research6969.PairReceipts208
section Z6969Source2949
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4160:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4160:(cell4160.cap (3:Fin 18)).grade<cell4160.lowerGrade-cell4160.off:=by decide +kernel
def cell4161:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4161:(cell4161.cap (3:Fin 18)).grade<cell4161.lowerGrade-cell4161.off:=by decide +kernel
def cell4162:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4162:(cell4162.cap (3:Fin 18)).grade<cell4162.lowerGrade-cell4162.off:=by decide +kernel
def cell4163:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4163:(cell4163.cap (3:Fin 18)).grade<cell4163.lowerGrade-cell4163.off:=by decide +kernel
def cell4164:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4164:(cell4164.cap (3:Fin 18)).grade<cell4164.lowerGrade-cell4164.off:=by decide +kernel
def cell4165:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4165:(cell4165.cap (3:Fin 18)).grade<cell4165.lowerGrade-cell4165.off:=by decide +kernel
def cell4166:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4166:(cell4166.cap (3:Fin 18)).grade<cell4166.lowerGrade-cell4166.off:=by decide +kernel
def cell4167:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4167:(cell4167.cap (3:Fin 18)).grade<cell4167.lowerGrade-cell4167.off:=by decide +kernel
def cell4168:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4168:(cell4168.cap (3:Fin 18)).grade<cell4168.lowerGrade-cell4168.off:=by decide +kernel
def cell4169:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4169:(cell4169.cap (3:Fin 18)).grade<cell4169.lowerGrade-cell4169.off:=by decide +kernel
def cell4170:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4170:(cell4170.cap (3:Fin 18)).grade<cell4170.lowerGrade-cell4170.off:=by decide +kernel
def cell4171:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4171:(cell4171.cap (3:Fin 18)).grade<cell4171.lowerGrade-cell4171.off:=by decide +kernel
def cell4172:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,45,some 45,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1808]⟩
theorem check4172:(cell4172.cap (3:Fin 18)).grade<cell4172.lowerGrade-cell4172.off:=by decide +kernel
def cell4173:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,46,some 46,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4173:(cell4173.cap (3:Fin 18)).grade<cell4173.lowerGrade-cell4173.off:=by decide +kernel
def cell4174:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,47,some 47,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1809]⟩
theorem check4174:(cell4174.cap (3:Fin 18)).grade<cell4174.lowerGrade-cell4174.off:=by decide +kernel
def cell4175:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,48,some 48,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1809,EarlyJoinBridgeAxisChoices.test1811]⟩
theorem check4175:(cell4175.cap (3:Fin 18)).grade<cell4175.lowerGrade-cell4175.off:=by decide +kernel
def cell4176:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,49,some 49,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1812]⟩
theorem check4176:(cell4176.cap (3:Fin 18)).grade<cell4176.lowerGrade-cell4176.off:=by decide +kernel
def cell4177:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,50,some 50,50,some 50,257277,[EarlyJoinBridgeMeasuredChoices.test64],[EarlyJoinBridgeAxisChoices.test1813]⟩
theorem check4177:(cell4177.cap (3:Fin 18)).grade<cell4177.lowerGrade-cell4177.off:=by decide +kernel
private def rows4178 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,650,12,2,49,some 49,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test58,EarlyJoinBridgeMeasuredChoices.test62],[]⟩,3,⟨(.node 8040237412336816),.intersection,.impossible,290608⟩⟩,
  ⟨⟨64,650,12,2,49,some 49,0,none,290608,[EarlyJoinBridgeMeasuredChoices.test104,EarlyJoinBridgeMeasuredChoices.test120],[]⟩,3,surfaceWhole⟩]
private theorem paid4178 : EarlyJoinBridgeStockPairs.checked rows4178 = true := by decide +kernel
theorem route4178 (i : Fin 2) : (rows4178.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4178 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2949

-- Source: Research6969.EarlyJoinBridgeHardFit4At130
section Z6969Source2950
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit4At130
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4180 13)
private def leaf1 := (EarlyJoinBridgePairReceipts.route4180 14)
private def weight2 := EarlyJoinBridgePairRoute.weight 303376 leaf0 leaf1
theorem case130: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,25,some 26⟩:=EarlyJoinBridgePairRoute.start _ weight2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4180 11)
private def leaf4 := (EarlyJoinBridgePairReceipts.route4180 12)
private def weight5 := EarlyJoinBridgePairRoute.weight 302577 leaf3 leaf4
theorem case131: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,27,some 28⟩:=EarlyJoinBridgePairRoute.start _ weight5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4180 9)
private def leaf7 := (EarlyJoinBridgePairReceipts.route4180 10)
private def weight8 := EarlyJoinBridgePairRoute.weight 300800 leaf6 leaf7
theorem case132: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,29,some 32⟩:=EarlyJoinBridgePairRoute.start _ weight8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4180 7)
private def leaf10 := (EarlyJoinBridgePairReceipts.route4180 8)
private def weight11 := EarlyJoinBridgePairRoute.weight 298787 leaf9 leaf10
theorem case133: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,33,some 36⟩:=EarlyJoinBridgePairRoute.start _ weight11
private def leaf12 := (EarlyJoinBridgePairReceipts.route4180 5)
private def leaf13 := (EarlyJoinBridgePairReceipts.route4180 6)
private def weight14 := EarlyJoinBridgePairRoute.weight 296537 leaf12 leaf13
theorem case134: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,37,some 40⟩:=EarlyJoinBridgePairRoute.start _ weight14
private def leaf15 := (EarlyJoinBridgePairReceipts.route4180 3)
private def leaf16 := (EarlyJoinBridgePairReceipts.route4180 4)
private def weight17 := EarlyJoinBridgePairRoute.weight 294050 leaf15 leaf16
theorem case135: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,41,some 44⟩:=EarlyJoinBridgePairRoute.start _ weight17
private def leaf18 := (EarlyJoinBridgePairReceipts.route4180 2)
theorem case136: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,45,some 46⟩:=EarlyJoinBridgePairRoute.start _ leaf18
private def leaf19 := (EarlyJoinBridgePairReceipts.route4180 0)
private def leaf20 := (EarlyJoinBridgePairReceipts.route4180 1)
private def weight21 := EarlyJoinBridgePairRoute.weight 303832 leaf19 leaf20
theorem case137: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,47,some 48⟩:=EarlyJoinBridgePairRoute.start _ weight21
private def leaf22 := (EarlyJoinBridgePairReceipts.route4178 0)
private def leaf23 := (EarlyJoinBridgePairReceipts.route4178 1)
private def weight24 := EarlyJoinBridgePairRoute.weight 290608 leaf22 leaf23
theorem case138: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,49,some 49⟩:=EarlyJoinBridgePairRoute.start _ weight24
private theorem allAxes126:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨64,650,12,2,50,some 50⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinBridgePairReceipts.route4127 0),
    (EarlyJoinBridgePairReceipts.route4127 1),
    (EarlyJoinBridgePairReceipts.route4127 2),
    (EarlyJoinBridgePairReceipts.route4127 3),
    (EarlyJoinBridgePairReceipts.route4127 4),
    (EarlyJoinBridgePairReceipts.route4127 5),
    (EarlyJoinBridgePairReceipts.route4127 6),
    (EarlyJoinBridgePairReceipts.route4127 7),
    (EarlyJoinBridgePairReceipts.route4127 8),
    (EarlyJoinBridgePairReceipts.route4127 9),
    (EarlyJoinBridgePairReceipts.route4127 10),
    (EarlyJoinBridgePairReceipts.route4127 11),
    (EarlyJoinBridgePairReceipts.route4127 12),
    (EarlyJoinBridgePairReceipts.route4140 0),
    (EarlyJoinBridgePairReceipts.route4140 1),
    (EarlyJoinBridgePairReceipts.route4140 2),
    (EarlyJoinBridgePairReceipts.route4140 3),
    (EarlyJoinBridgePairReceipts.route4140 4),
    (EarlyJoinBridgePairReceipts.route4140 5),
    (EarlyJoinBridgePairReceipts.route4140 6),
    (EarlyJoinBridgePairReceipts.route4140 7),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4148 EarlyJoinBridgePairReceipts.check4148 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4149 EarlyJoinBridgePairReceipts.check4149 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4150 EarlyJoinBridgePairReceipts.check4150 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4151 EarlyJoinBridgePairReceipts.check4151 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4152 EarlyJoinBridgePairReceipts.check4152 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4153 EarlyJoinBridgePairReceipts.check4153 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4154 EarlyJoinBridgePairReceipts.check4154 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4155 EarlyJoinBridgePairReceipts.check4155 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4156 EarlyJoinBridgePairReceipts.check4156 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4157 EarlyJoinBridgePairReceipts.check4157 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4158 EarlyJoinBridgePairReceipts.check4158 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4159 EarlyJoinBridgePairReceipts.check4159 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4160 EarlyJoinBridgePairReceipts.check4160 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4161 EarlyJoinBridgePairReceipts.check4161 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4162 EarlyJoinBridgePairReceipts.check4162 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4163 EarlyJoinBridgePairReceipts.check4163 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4164 EarlyJoinBridgePairReceipts.check4164 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4165 EarlyJoinBridgePairReceipts.check4165 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4166 EarlyJoinBridgePairReceipts.check4166 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4167 EarlyJoinBridgePairReceipts.check4167 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4168 EarlyJoinBridgePairReceipts.check4168 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4169 EarlyJoinBridgePairReceipts.check4169 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4170 EarlyJoinBridgePairReceipts.check4170 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4171 EarlyJoinBridgePairReceipts.check4171 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4172 EarlyJoinBridgePairReceipts.check4172 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4173 EarlyJoinBridgePairReceipts.check4173 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4174 EarlyJoinBridgePairReceipts.check4174 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4175 EarlyJoinBridgePairReceipts.check4175 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4176 EarlyJoinBridgePairReceipts.check4176 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4177 EarlyJoinBridgePairReceipts.check4177 (none),
    trivial⟩)
theorem case139: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,50,some 50⟩:=EarlyJoinBridgePairRoute.start _ allAxes126
end Research6969.EarlyJoinBridgeHardFit4At130
end Z6969Source2950

-- Source: Research6969.PairReceipts204
section Z6969Source2951
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4080 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨64,650,12,2,51,some 51,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,6,some 6,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,7,some 7,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,8,some 8,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,9,some 9,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,10,some 10,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,11,some 11,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1774]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,12,some 12,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1775]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,13,some 13,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1776]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,14,some 14,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1777]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,15,some 15,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1778]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,16,some 16,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1779]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,17,some 17,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1780]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,18,some 18,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1781]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,19,some 19,257277,[EarlyJoinBridgeMeasuredChoices.test64,EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1782]⟩,3,markedAxisWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,20,some 20,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1783]⟩,3,markedAxisWhole⟩]
private theorem paid4080 : EarlyJoinBridgeStockPairs.checked rows4080 = true := by decide +kernel
theorem route4080 (i : Fin 16) : (rows4080.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4080 i

def cell4096:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,21,some 21,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784]⟩
theorem check4096:(cell4096.cap (3:Fin 18)).grade<cell4096.lowerGrade-cell4096.off:=by decide +kernel
def cell4097:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,22,some 22,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1785]⟩
theorem check4097:(cell4097.cap (3:Fin 18)).grade<cell4097.lowerGrade-cell4097.off:=by decide +kernel
def cell4098:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,23,some 23,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1784,EarlyJoinBridgeAxisChoices.test1786]⟩
theorem check4098:(cell4098.cap (3:Fin 18)).grade<cell4098.lowerGrade-cell4098.off:=by decide +kernel
def cell4099:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,24,some 24,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1787]⟩
theorem check4099:(cell4099.cap (3:Fin 18)).grade<cell4099.lowerGrade-cell4099.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2951

-- Source: Research6969.PairReceipts205
section Z6969Source2952
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4100:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,25,some 25,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788]⟩
theorem check4100:(cell4100.cap (3:Fin 18)).grade<cell4100.lowerGrade-cell4100.off:=by decide +kernel
def cell4101:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,26,some 26,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1789]⟩
theorem check4101:(cell4101.cap (3:Fin 18)).grade<cell4101.lowerGrade-cell4101.off:=by decide +kernel
def cell4102:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,27,some 27,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1788,EarlyJoinBridgeAxisChoices.test1790]⟩
theorem check4102:(cell4102.cap (3:Fin 18)).grade<cell4102.lowerGrade-cell4102.off:=by decide +kernel
def cell4103:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,28,some 28,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791]⟩
theorem check4103:(cell4103.cap (3:Fin 18)).grade<cell4103.lowerGrade-cell4103.off:=by decide +kernel
def cell4104:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,29,some 29,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1791,EarlyJoinBridgeAxisChoices.test1792]⟩
theorem check4104:(cell4104.cap (3:Fin 18)).grade<cell4104.lowerGrade-cell4104.off:=by decide +kernel
def cell4105:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,30,some 30,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1792,EarlyJoinBridgeAxisChoices.test1793]⟩
theorem check4105:(cell4105.cap (3:Fin 18)).grade<cell4105.lowerGrade-cell4105.off:=by decide +kernel
def cell4106:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,31,some 31,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1793,EarlyJoinBridgeAxisChoices.test1794]⟩
theorem check4106:(cell4106.cap (3:Fin 18)).grade<cell4106.lowerGrade-cell4106.off:=by decide +kernel
def cell4107:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,32,some 32,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795]⟩
theorem check4107:(cell4107.cap (3:Fin 18)).grade<cell4107.lowerGrade-cell4107.off:=by decide +kernel
def cell4108:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,33,some 33,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1796]⟩
theorem check4108:(cell4108.cap (3:Fin 18)).grade<cell4108.lowerGrade-cell4108.off:=by decide +kernel
def cell4109:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,34,some 34,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1795,EarlyJoinBridgeAxisChoices.test1797]⟩
theorem check4109:(cell4109.cap (3:Fin 18)).grade<cell4109.lowerGrade-cell4109.off:=by decide +kernel
def cell4110:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,35,some 35,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798]⟩
theorem check4110:(cell4110.cap (3:Fin 18)).grade<cell4110.lowerGrade-cell4110.off:=by decide +kernel
def cell4111:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,36,some 36,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1799]⟩
theorem check4111:(cell4111.cap (3:Fin 18)).grade<cell4111.lowerGrade-cell4111.off:=by decide +kernel
def cell4112:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,37,some 37,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4112:(cell4112.cap (3:Fin 18)).grade<cell4112.lowerGrade-cell4112.off:=by decide +kernel
def cell4113:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,38,some 38,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1798,EarlyJoinBridgeAxisChoices.test1800]⟩
theorem check4113:(cell4113.cap (3:Fin 18)).grade<cell4113.lowerGrade-cell4113.off:=by decide +kernel
def cell4114:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,39,some 39,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802]⟩
theorem check4114:(cell4114.cap (3:Fin 18)).grade<cell4114.lowerGrade-cell4114.off:=by decide +kernel
def cell4115:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,40,some 40,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1803]⟩
theorem check4115:(cell4115.cap (3:Fin 18)).grade<cell4115.lowerGrade-cell4115.off:=by decide +kernel
def cell4116:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,41,some 41,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4116:(cell4116.cap (3:Fin 18)).grade<cell4116.lowerGrade-cell4116.off:=by decide +kernel
def cell4117:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,42,some 42,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1804]⟩
theorem check4117:(cell4117.cap (3:Fin 18)).grade<cell4117.lowerGrade-cell4117.off:=by decide +kernel
def cell4118:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,43,some 43,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1806]⟩
theorem check4118:(cell4118.cap (3:Fin 18)).grade<cell4118.lowerGrade-cell4118.off:=by decide +kernel
def cell4119:EarlyJoinBridgePairCell.Row:=⟨64,650,12,2,51,some 51,44,some 44,257277,[EarlyJoinBridgeMeasuredChoices.test66],[EarlyJoinBridgeAxisChoices.test1802,EarlyJoinBridgeAxisChoices.test1807]⟩
theorem check4119:(cell4119.cap (3:Fin 18)).grade<cell4119.lowerGrade-cell4119.off:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2952

-- Source: Research6969.EarlyJoinBridgeHardFit4At140
section Z6969Source2953
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit4At140
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes103:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨64,650,12,2,51,some 51⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinBridgePairReceipts.route4060 14),
    (EarlyJoinBridgePairReceipts.route4060 15),
    (EarlyJoinBridgePairReceipts.route4060 16),
    (EarlyJoinBridgePairReceipts.route4060 17),
    (EarlyJoinBridgePairReceipts.route4060 18),
    (EarlyJoinBridgePairReceipts.route4080 0),
    (EarlyJoinBridgePairReceipts.route4080 1),
    (EarlyJoinBridgePairReceipts.route4080 2),
    (EarlyJoinBridgePairReceipts.route4080 3),
    (EarlyJoinBridgePairReceipts.route4080 4),
    (EarlyJoinBridgePairReceipts.route4080 5),
    (EarlyJoinBridgePairReceipts.route4080 6),
    (EarlyJoinBridgePairReceipts.route4080 7),
    (EarlyJoinBridgePairReceipts.route4080 8),
    (EarlyJoinBridgePairReceipts.route4080 9),
    (EarlyJoinBridgePairReceipts.route4080 10),
    (EarlyJoinBridgePairReceipts.route4080 11),
    (EarlyJoinBridgePairReceipts.route4080 12),
    (EarlyJoinBridgePairReceipts.route4080 13),
    (EarlyJoinBridgePairReceipts.route4080 14),
    (EarlyJoinBridgePairReceipts.route4080 15),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4096 EarlyJoinBridgePairReceipts.check4096 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4097 EarlyJoinBridgePairReceipts.check4097 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4098 EarlyJoinBridgePairReceipts.check4098 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4099 EarlyJoinBridgePairReceipts.check4099 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4100 EarlyJoinBridgePairReceipts.check4100 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4101 EarlyJoinBridgePairReceipts.check4101 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4102 EarlyJoinBridgePairReceipts.check4102 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4103 EarlyJoinBridgePairReceipts.check4103 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4104 EarlyJoinBridgePairReceipts.check4104 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4105 EarlyJoinBridgePairReceipts.check4105 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4106 EarlyJoinBridgePairReceipts.check4106 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4107 EarlyJoinBridgePairReceipts.check4107 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4108 EarlyJoinBridgePairReceipts.check4108 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4109 EarlyJoinBridgePairReceipts.check4109 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4110 EarlyJoinBridgePairReceipts.check4110 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4111 EarlyJoinBridgePairReceipts.check4111 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4112 EarlyJoinBridgePairReceipts.check4112 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4113 EarlyJoinBridgePairReceipts.check4113 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4114 EarlyJoinBridgePairReceipts.check4114 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4115 EarlyJoinBridgePairReceipts.check4115 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4116 EarlyJoinBridgePairReceipts.check4116 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4117 EarlyJoinBridgePairReceipts.check4117 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4118 EarlyJoinBridgePairReceipts.check4118 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4119 EarlyJoinBridgePairReceipts.check4119 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4120 EarlyJoinBridgePairReceipts.check4120 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4121 EarlyJoinBridgePairReceipts.check4121 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4122 EarlyJoinBridgePairReceipts.check4122 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4123 EarlyJoinBridgePairReceipts.check4123 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4124 EarlyJoinBridgePairReceipts.check4124 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4125 EarlyJoinBridgePairReceipts.check4125 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4126 EarlyJoinBridgePairReceipts.check4126 (none),
    trivial⟩)
theorem case140: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,51,some 51⟩:=EarlyJoinBridgePairRoute.start _ allAxes103
private def leaf104 := (EarlyJoinBridgePairReceipts.route4060 13)
private theorem leaf105:EarlyJoinBridgePairRoute.Done (3:Fin 18) ⟨⟨64,650,12,2,52,some 52⟩,0,none,288365,none⟩:=EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell4074 EarlyJoinBridgePairReceipts.check4074 (none)
private def weight106 := EarlyJoinBridgePairRoute.weight 288365 leaf104 leaf105
theorem case141: EarlyJoinBridgeNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,52,some 52⟩:=EarlyJoinBridgePairRoute.start _ weight106
end Research6969.EarlyJoinBridgeHardFit4At140
end Z6969Source2953

-- Source: Research6969.EarlyJoinBridgeHardComplete4
section Z6969Source2954
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardComplete4
open EarlyJoinBridgeNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_8 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<8):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At000.case0
  · exact EarlyJoinBridgeHardFit4At000.case1
  · exact EarlyJoinBridgeHardFit4At000.case2
  · exact EarlyJoinBridgeHardFit4At000.case3
  · exact EarlyJoinBridgeHardFit4At000.case4
  · exact EarlyJoinBridgeHardFit4At000.case5
  · exact EarlyJoinBridgeHardFit4At000.case6
  · exact EarlyJoinBridgeHardFit4At000.case7
private theorem covered8_12 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:8≤j.val) (h:j.val<12):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At000.case8
  · exact EarlyJoinBridgeHardFit4At000.case9
  · exact EarlyJoinBridgeHardFit4At010.case10
  · exact EarlyJoinBridgeHardFit4At010.case11
private theorem covered12_17 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:12≤j.val) (h:j.val<17):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At010.case12
  · exact EarlyJoinBridgeHardFit4At010.case13
  · exact EarlyJoinBridgeHardFit4At010.case14
  · exact EarlyJoinBridgeHardFit4At010.case15
  · exact EarlyJoinBridgeHardFit4At010.case16
private theorem covered8_17 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:8≤j.val) (h:j.val<17):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<12
  · exact covered8_12 j l low
  · exact covered12_17 j (by omega) h
private theorem covered0_17 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<17):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<8
  · exact covered0_8 j l low
  · exact covered8_17 j (by omega) h
private theorem covered17_21 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:17≤j.val) (h:j.val<21):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At010.case17
  · exact EarlyJoinBridgeHardFit4At010.case18
  · exact EarlyJoinBridgeHardFit4At010.case19
  · exact EarlyJoinBridgeHardFit4At020.case20
private theorem covered21_26 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:21≤j.val) (h:j.val<26):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At020.case21
  · exact EarlyJoinBridgeHardFit4At020.case22
  · exact EarlyJoinBridgeHardFit4At020.case23
  · exact EarlyJoinBridgeHardFit4At020.case24
  · exact EarlyJoinBridgeHardFit4At020.case25
private theorem covered17_26 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:17≤j.val) (h:j.val<26):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<21
  · exact covered17_21 j l low
  · exact covered21_26 j (by omega) h
private theorem covered26_30 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:26≤j.val) (h:j.val<30):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At020.case26
  · exact EarlyJoinBridgeHardFit4At020.case27
  · exact EarlyJoinBridgeHardFit4At020.case28
  · exact EarlyJoinBridgeHardFit4At020.case29
private theorem covered30_35 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:30≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At030.case30
  · exact EarlyJoinBridgeHardFit4At030.case31
  · exact EarlyJoinBridgeHardFit4At030.case32
  · exact EarlyJoinBridgeHardFit4At030.case33
  · exact EarlyJoinBridgeHardFit4At030.case34
private theorem covered26_35 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:26≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<30
  · exact covered26_30 j l low
  · exact covered30_35 j (by omega) h
private theorem covered17_35 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:17≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<26
  · exact covered17_26 j l low
  · exact covered26_35 j (by omega) h
private theorem covered0_35 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<35):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<17
  · exact covered0_17 j l low
  · exact covered17_35 j (by omega) h
private theorem covered35_39 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<39):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At030.case35
  · exact EarlyJoinBridgeHardFit4At030.case36
  · exact EarlyJoinBridgeHardFit4At030.case37
  · exact EarlyJoinBridgeHardFit4At030.case38
private theorem covered39_44 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:39≤j.val) (h:j.val<44):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At030.case39
  · exact EarlyJoinBridgeHardFit4At040.case40
  · exact EarlyJoinBridgeHardFit4At040.case41
  · exact EarlyJoinBridgeHardFit4At040.case42
  · exact EarlyJoinBridgeHardFit4At040.case43
private theorem covered35_44 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<44):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<39
  · exact covered35_39 j l low
  · exact covered39_44 j (by omega) h
private theorem covered44_48 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:44≤j.val) (h:j.val<48):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At040.case44
  · exact EarlyJoinBridgeHardFit4At040.case45
  · exact EarlyJoinBridgeHardFit4At040.case46
  · exact EarlyJoinBridgeHardFit4At040.case47
private theorem covered48_53 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:48≤j.val) (h:j.val<53):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At040.case48
  · exact EarlyJoinBridgeHardFit4At040.case49
  · exact EarlyJoinBridgeHardFit4At050.case50
  · exact EarlyJoinBridgeHardFit4At050.case51
  · exact EarlyJoinBridgeHardFit4At050.case52
private theorem covered44_53 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:44≤j.val) (h:j.val<53):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<48
  · exact covered44_48 j l low
  · exact covered48_53 j (by omega) h
private theorem covered35_53 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<53):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<44
  · exact covered35_44 j l low
  · exact covered44_53 j (by omega) h
private theorem covered53_57 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:53≤j.val) (h:j.val<57):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At050.case53
  · exact EarlyJoinBridgeHardFit4At050.case54
  · exact EarlyJoinBridgeHardFit4At050.case55
  · exact EarlyJoinBridgeHardFit4At050.case56
private theorem covered57_62 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:57≤j.val) (h:j.val<62):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At050.case57
  · exact EarlyJoinBridgeHardFit4At050.case58
  · exact EarlyJoinBridgeHardFit4At050.case59
  · exact EarlyJoinBridgeHardFit4At060.case60
  · exact EarlyJoinBridgeHardFit4At060.case61
private theorem covered53_62 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:53≤j.val) (h:j.val<62):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<57
  · exact covered53_57 j l low
  · exact covered57_62 j (by omega) h
private theorem covered62_66 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:62≤j.val) (h:j.val<66):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At060.case62
  · exact EarlyJoinBridgeHardFit4At060.case63
  · exact EarlyJoinBridgeHardFit4At060.case64
  · exact EarlyJoinBridgeHardFit4At060.case65
private theorem covered66_71 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:66≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At060.case66
  · exact EarlyJoinBridgeHardFit4At060.case67
  · exact EarlyJoinBridgeHardFit4At060.case68
  · exact EarlyJoinBridgeHardFit4At060.case69
  · exact EarlyJoinBridgeHardFit4At070.case70
private theorem covered62_71 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:62≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<66
  · exact covered62_66 j l low
  · exact covered66_71 j (by omega) h
private theorem covered53_71 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:53≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<62
  · exact covered53_62 j l low
  · exact covered62_71 j (by omega) h
private theorem covered35_71 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:35≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<53
  · exact covered35_53 j l low
  · exact covered53_71 j (by omega) h
private theorem covered0_71 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<71):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<35
  · exact covered0_35 j l low
  · exact covered35_71 j (by omega) h
private theorem covered71_79 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<79):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At070.case71
  · exact EarlyJoinBridgeHardFit4At070.case72
  · exact EarlyJoinBridgeHardFit4At070.case73
  · exact EarlyJoinBridgeHardFit4At070.case74
  · exact EarlyJoinBridgeHardFit4At070.case75
  · exact EarlyJoinBridgeHardFit4At070.case76
  · exact EarlyJoinBridgeHardFit4At070.case77
  · exact EarlyJoinBridgeHardFit4At070.case78
private theorem covered79_83 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:79≤j.val) (h:j.val<83):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At070.case79
  · exact EarlyJoinBridgeHardFit4At080.case80
  · exact EarlyJoinBridgeHardFit4At080.case81
  · exact EarlyJoinBridgeHardFit4At080.case82
private theorem covered83_88 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:83≤j.val) (h:j.val<88):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At080.case83
  · exact EarlyJoinBridgeHardFit4At080.case84
  · exact EarlyJoinBridgeHardFit4At080.case85
  · exact EarlyJoinBridgeHardFit4At080.case86
  · exact EarlyJoinBridgeHardFit4At080.case87
private theorem covered79_88 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:79≤j.val) (h:j.val<88):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<83
  · exact covered79_83 j l low
  · exact covered83_88 j (by omega) h
private theorem covered71_88 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<88):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<79
  · exact covered71_79 j l low
  · exact covered79_88 j (by omega) h
private theorem covered88_92 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:88≤j.val) (h:j.val<92):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At080.case88
  · exact EarlyJoinBridgeHardFit4At080.case89
  · exact EarlyJoinBridgeHardFit4At090.case90
  · exact EarlyJoinBridgeHardFit4At090.case91
private theorem covered92_97 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:92≤j.val) (h:j.val<97):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At090.case92
  · exact EarlyJoinBridgeHardFit4At090.case93
  · exact EarlyJoinBridgeHardFit4At090.case94
  · exact EarlyJoinBridgeHardFit4At090.case95
  · exact EarlyJoinBridgeHardFit4At090.case96
private theorem covered88_97 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:88≤j.val) (h:j.val<97):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<92
  · exact covered88_92 j l low
  · exact covered92_97 j (by omega) h
private theorem covered97_101 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:97≤j.val) (h:j.val<101):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At090.case97
  · exact EarlyJoinBridgeHardFit4At090.case98
  · exact EarlyJoinBridgeHardFit4At090.case99
  · exact EarlyJoinBridgeHardFit4At100.case100
private theorem covered101_106 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:101≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At100.case101
  · exact EarlyJoinBridgeHardFit4At100.case102
  · exact EarlyJoinBridgeHardFit4At100.case103
  · exact EarlyJoinBridgeHardFit4At100.case104
  · exact EarlyJoinBridgeHardFit4At100.case105
private theorem covered97_106 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:97≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<101
  · exact covered97_101 j l low
  · exact covered101_106 j (by omega) h
private theorem covered88_106 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:88≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<97
  · exact covered88_97 j l low
  · exact covered97_106 j (by omega) h
private theorem covered71_106 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<106):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<88
  · exact covered71_88 j l low
  · exact covered88_106 j (by omega) h
private theorem covered106_110 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<110):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At100.case106
  · exact EarlyJoinBridgeHardFit4At100.case107
  · exact EarlyJoinBridgeHardFit4At100.case108
  · exact EarlyJoinBridgeHardFit4At100.case109
private theorem covered110_115 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:110≤j.val) (h:j.val<115):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At110.case110
  · exact EarlyJoinBridgeHardFit4At110.case111
  · exact EarlyJoinBridgeHardFit4At110.case112
  · exact EarlyJoinBridgeHardFit4At110.case113
  · exact EarlyJoinBridgeHardFit4At110.case114
private theorem covered106_115 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<115):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<110
  · exact covered106_110 j l low
  · exact covered110_115 j (by omega) h
private theorem covered115_119 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:115≤j.val) (h:j.val<119):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At110.case115
  · exact EarlyJoinBridgeHardFit4At110.case116
  · exact EarlyJoinBridgeHardFit4At110.case117
  · exact EarlyJoinBridgeHardFit4At110.case118
private theorem covered119_124 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:119≤j.val) (h:j.val<124):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At110.case119
  · exact EarlyJoinBridgeHardFit4At120.case120
  · exact EarlyJoinBridgeHardFit4At120.case121
  · exact EarlyJoinBridgeHardFit4At120.case122
  · exact EarlyJoinBridgeHardFit4At120.case123
private theorem covered115_124 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:115≤j.val) (h:j.val<124):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<119
  · exact covered115_119 j l low
  · exact covered119_124 j (by omega) h
private theorem covered106_124 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<124):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<115
  · exact covered106_115 j l low
  · exact covered115_124 j (by omega) h
private theorem covered124_128 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:124≤j.val) (h:j.val<128):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At120.case124
  · exact EarlyJoinBridgeHardFit4At120.case125
  · exact EarlyJoinBridgeHardFit4At120.case126
  · exact EarlyJoinBridgeHardFit4At120.case127
private theorem covered128_133 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:128≤j.val) (h:j.val<133):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At120.case128
  · exact EarlyJoinBridgeHardFit4At120.case129
  · exact EarlyJoinBridgeHardFit4At130.case130
  · exact EarlyJoinBridgeHardFit4At130.case131
  · exact EarlyJoinBridgeHardFit4At130.case132
private theorem covered124_133 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:124≤j.val) (h:j.val<133):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<128
  · exact covered124_128 j l low
  · exact covered128_133 j (by omega) h
private theorem covered133_137 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:133≤j.val) (h:j.val<137):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At130.case133
  · exact EarlyJoinBridgeHardFit4At130.case134
  · exact EarlyJoinBridgeHardFit4At130.case135
  · exact EarlyJoinBridgeHardFit4At130.case136
private theorem covered137_142 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:137≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinBridgeHardFit4At130.case137
  · exact EarlyJoinBridgeHardFit4At130.case138
  · exact EarlyJoinBridgeHardFit4At130.case139
  · exact EarlyJoinBridgeHardFit4At140.case140
  · exact EarlyJoinBridgeHardFit4At140.case141
private theorem covered133_142 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:133≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<137
  · exact covered133_137 j l low
  · exact covered137_142 j (by omega) h
private theorem covered124_142 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:124≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<133
  · exact covered124_133 j l low
  · exact covered133_142 j (by omega) h
private theorem covered106_142 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:106≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<124
  · exact covered106_124 j l low
  · exact covered124_142 j (by omega) h
private theorem covered71_142 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:71≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<106
  · exact covered71_106 j l low
  · exact covered106_142 j (by omega) h
private theorem covered0_142 (j:Fin EarlyJoinBridgeHighPendingSeed4.regions.size) (l:0≤j.val) (h:j.val<142):Done (3:Fin 18) (EarlyJoinBridgeHighPendingSeed4.atIndex j):=by
  by_cases low:j.val<71
  · exact covered0_71 j l low
  · exact covered71_142 j (by omega) h
theorem required:EarlyJoinBridgeHighPendingSeed4.Required:=fun j=>covered0_142 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinBridgeHardComplete4
end Z6969Source2954

-- Source: Research6969.PairReceipts211
section Z6969Source2955
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4220 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨25,27,9,3,17,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1839]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1840]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1841]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,19,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩]
private theorem paid4220 : EarlyJoinBridgeStockPairs.checked rows4220 = true := by decide +kernel
theorem route4220 (i : Fin 20) : (rows4220.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4220 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2955

-- Source: Research6969.EarlyJoinBridgeHardFit5At000
section Z6969Source2956
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4200 6)
theorem case0: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4200 5)
theorem case1: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4200 4)
theorem case2: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4200 3)
theorem case3: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4200 2)
theorem case4: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4220 10)
theorem case5: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4220 9)
theorem case6: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private theorem allAxes48:EarlyJoinBridgePairRoute.Done (4:Fin 18) ⟨⟨25,27,9,3,17,some 20⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 20 ⟨
    (EarlyJoinBridgePairReceipts.route4200 8),
    (EarlyJoinBridgePairReceipts.route4200 9),
    (EarlyJoinBridgePairReceipts.route4200 10),
    (EarlyJoinBridgePairReceipts.route4200 11),
    (EarlyJoinBridgePairReceipts.route4200 12),
    (EarlyJoinBridgePairReceipts.route4200 13),
    (EarlyJoinBridgePairReceipts.route4200 14),
    (EarlyJoinBridgePairReceipts.route4200 15),
    (EarlyJoinBridgePairReceipts.route4200 16),
    (EarlyJoinBridgePairReceipts.route4200 17),
    (EarlyJoinBridgePairReceipts.route4200 18),
    (EarlyJoinBridgePairReceipts.route4200 19),
    (EarlyJoinBridgePairReceipts.route4220 0),
    (EarlyJoinBridgePairReceipts.route4220 1),
    (EarlyJoinBridgePairReceipts.route4220 2),
    (EarlyJoinBridgePairReceipts.route4220 3),
    (EarlyJoinBridgePairReceipts.route4220 4),
    (EarlyJoinBridgePairReceipts.route4220 5),
    (EarlyJoinBridgePairReceipts.route4220 6),
    (EarlyJoinBridgePairReceipts.route4220 7),
    (EarlyJoinBridgePairReceipts.route4220 8),
    trivial⟩)
theorem case7: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ allAxes48
private def leaf49 := (EarlyJoinBridgePairReceipts.route4200 7)
theorem case8: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨25,27,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf49
private def leaf50 := (EarlyJoinBridgePairReceipts.route4220 15)
theorem case9: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf50
end Research6969.EarlyJoinBridgeHardFit5At000
end Z6969Source2956

-- Source: Research6969.PairReceipts212
section Z6969Source2957
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4240 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨28,32,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257277,[EarlyJoinBridgeMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257277,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257277,[],[]⟩,4,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,3,33,some 40,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test1029],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,25,some 28,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test924],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test869],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,19,some 20,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test843],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 18,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test821],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 16,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test770],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test724],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,some 0,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,1,some 1,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,2,some 2,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,3,some 3,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,4,some 4,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,5,some 5,257277,[EarlyJoinBridgeMeasuredChoices.test62],[]⟩,4,separateIntersection⟩]
private theorem paid4240 : EarlyJoinBridgeStockPairs.checked rows4240 = true := by decide +kernel
theorem route4240 (i : Fin 20) : (rows4240.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid4240 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2957

-- Source: Research6969.EarlyJoinBridgeHardFit5At010
section Z6969Source2958
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4220 14)
theorem case10: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4220 13)
theorem case11: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4220 12)
theorem case12: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4220 11)
theorem case13: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4240 0)
theorem case14: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4220 19)
theorem case15: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4220 18)
theorem case16: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,17,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4220 17)
theorem case17: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,19,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4220 16)
theorem case18: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨28,32,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4240 6)
theorem case19: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit5At010
end Z6969Source2958

-- Source: Research6969.EarlyJoinBridgeHardFit5At020
section Z6969Source2959
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit5At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinBridgePairReceipts.route4240 5)
theorem case20: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf0
private def leaf1 := (EarlyJoinBridgePairReceipts.route4240 4)
theorem case21: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf1
private def leaf2 := (EarlyJoinBridgePairReceipts.route4240 3)
theorem case22: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,17,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf2
private def leaf3 := (EarlyJoinBridgePairReceipts.route4240 2)
theorem case23: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf3
private def leaf4 := (EarlyJoinBridgePairReceipts.route4240 1)
theorem case24: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,2,25,some 28⟩:=EarlyJoinBridgePairRoute.start _ leaf4
private def leaf5 := (EarlyJoinBridgePairReceipts.route4240 13)
theorem case25: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf5
private def leaf6 := (EarlyJoinBridgePairReceipts.route4240 12)
theorem case26: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,13,some 16⟩:=EarlyJoinBridgePairRoute.start _ leaf6
private def leaf7 := (EarlyJoinBridgePairReceipts.route4240 11)
theorem case27: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,17,some 18⟩:=EarlyJoinBridgePairRoute.start _ leaf7
private def leaf8 := (EarlyJoinBridgePairReceipts.route4240 10)
theorem case28: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,19,some 20⟩:=EarlyJoinBridgePairRoute.start _ leaf8
private def leaf9 := (EarlyJoinBridgePairReceipts.route4240 9)
theorem case29: EarlyJoinBridgeNormalRoute.Done (4:Fin 18) ⟨33,40,9,3,21,some 24⟩:=EarlyJoinBridgePairRoute.start _ leaf9
end Research6969.EarlyJoinBridgeHardFit5At020
end Z6969Source2959
