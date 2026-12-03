import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes45
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts198
section Z6969Source2936
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3960 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,51,some 51,16,some 16,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1779]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,17,some 17,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1780]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,18,some 18,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1781]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,19,some 19,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1782]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,20,some 20,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1783]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,21,some 21,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,22,some 22,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,23,some 23,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,2,51,some 51,24,some 24,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1787]⟩,3,markedAxisIntersection⟩]
private theorem paid3960 : EarlyJoinStockPairs.checked rows3960 = true := by decide +kernel
theorem route3960 (i : Fin 9) : (rows3960.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3960 i

def cell3969:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,25,some 25,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788]⟩
theorem check3969:(cell3969.cap (3:Fin 18)).grade<cell3969.lowerGrade-cell3969.off:=by decide +kernel
def cell3970:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,26,some 26,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check3970:(cell3970.cap (3:Fin 18)).grade<cell3970.lowerGrade-cell3970.off:=by decide +kernel
def cell3971:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,27,some 27,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check3971:(cell3971.cap (3:Fin 18)).grade<cell3971.lowerGrade-cell3971.off:=by decide +kernel
def cell3972:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,28,some 28,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791]⟩
theorem check3972:(cell3972.cap (3:Fin 18)).grade<cell3972.lowerGrade-cell3972.off:=by decide +kernel
def cell3973:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,29,some 29,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check3973:(cell3973.cap (3:Fin 18)).grade<cell3973.lowerGrade-cell3973.off:=by decide +kernel
def cell3974:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,30,some 30,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check3974:(cell3974.cap (3:Fin 18)).grade<cell3974.lowerGrade-cell3974.off:=by decide +kernel
def cell3975:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,31,some 31,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check3975:(cell3975.cap (3:Fin 18)).grade<cell3975.lowerGrade-cell3975.off:=by decide +kernel
def cell3976:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,32,some 32,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795]⟩
theorem check3976:(cell3976.cap (3:Fin 18)).grade<cell3976.lowerGrade-cell3976.off:=by decide +kernel
def cell3977:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,33,some 33,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check3977:(cell3977.cap (3:Fin 18)).grade<cell3977.lowerGrade-cell3977.off:=by decide +kernel
def cell3978:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,34,some 34,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check3978:(cell3978.cap (3:Fin 18)).grade<cell3978.lowerGrade-cell3978.off:=by decide +kernel
def cell3979:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,35,some 35,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798]⟩
theorem check3979:(cell3979.cap (3:Fin 18)).grade<cell3979.lowerGrade-cell3979.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2936

-- Source: Research6969.PairReceipts199
section Z6969Source2937
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell3980:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,36,some 36,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check3980:(cell3980.cap (3:Fin 18)).grade<cell3980.lowerGrade-cell3980.off:=by decide +kernel
def cell3981:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,37,some 37,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3981:(cell3981.cap (3:Fin 18)).grade<cell3981.lowerGrade-cell3981.off:=by decide +kernel
def cell3982:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,38,some 38,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check3982:(cell3982.cap (3:Fin 18)).grade<cell3982.lowerGrade-cell3982.off:=by decide +kernel
def cell3983:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,39,some 39,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802]⟩
theorem check3983:(cell3983.cap (3:Fin 18)).grade<cell3983.lowerGrade-cell3983.off:=by decide +kernel
def cell3984:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,40,some 40,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check3984:(cell3984.cap (3:Fin 18)).grade<cell3984.lowerGrade-cell3984.off:=by decide +kernel
def cell3985:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,41,some 41,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3985:(cell3985.cap (3:Fin 18)).grade<cell3985.lowerGrade-cell3985.off:=by decide +kernel
def cell3986:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,42,some 42,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check3986:(cell3986.cap (3:Fin 18)).grade<cell3986.lowerGrade-cell3986.off:=by decide +kernel
def cell3987:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,43,some 43,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check3987:(cell3987.cap (3:Fin 18)).grade<cell3987.lowerGrade-cell3987.off:=by decide +kernel
def cell3988:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,44,some 44,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check3988:(cell3988.cap (3:Fin 18)).grade<cell3988.lowerGrade-cell3988.off:=by decide +kernel
def cell3989:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,45,some 45,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check3989:(cell3989.cap (3:Fin 18)).grade<cell3989.lowerGrade-cell3989.off:=by decide +kernel
def cell3990:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,46,some 46,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3990:(cell3990.cap (3:Fin 18)).grade<cell3990.lowerGrade-cell3990.off:=by decide +kernel
def cell3991:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,47,some 47,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check3991:(cell3991.cap (3:Fin 18)).grade<cell3991.lowerGrade-cell3991.off:=by decide +kernel
def cell3992:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,48,some 48,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check3992:(cell3992.cap (3:Fin 18)).grade<cell3992.lowerGrade-cell3992.off:=by decide +kernel
def cell3993:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,49,some 49,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1812]⟩
theorem check3993:(cell3993.cap (3:Fin 18)).grade<cell3993.lowerGrade-cell3993.off:=by decide +kernel
def cell3994:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,50,some 50,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813]⟩
theorem check3994:(cell3994.cap (3:Fin 18)).grade<cell3994.lowerGrade-cell3994.off:=by decide +kernel
def cell3995:EarlyJoinPairCell.Row:=⟨50,63,10,2,51,some 51,51,some 51,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check3995:(cell3995.cap (3:Fin 18)).grade<cell3995.lowerGrade-cell3995.off:=by decide +kernel
private def rows3996 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,2,49,some 50,0,none,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,3,⟨(.node 8039080995555595),.intersection,.impossible,289917⟩⟩,
  ⟨⟨50,63,10,2,49,some 50,0,none,289917,[EarlyJoinMeasuredChoices.test104,EarlyJoinMeasuredChoices.test118],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,2,45,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test56],[]⟩,3,⟨(.node 30356177069092645),.intersection,.impossible,303874⟩⟩,
  ⟨⟨50,63,10,2,45,some 48,0,none,303874,[EarlyJoinMeasuredChoices.test174,EarlyJoinMeasuredChoices.test175],[]⟩,3,surfaceIntersection⟩]
private theorem paid3996 : EarlyJoinStockPairs.checked rows3996 = true := by decide +kernel
theorem route3996 (i : Fin 4) : (rows3996.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3996 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2937

-- Source: Research6969.EarlyJoinHardFit4At090
section Z6969Source2938
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At090
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4000 0)
theorem case90: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,41,some 44⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route3996 2)
private def leaf2 := (EarlyJoinPairReceipts.route3996 3)
private def weight3 := EarlyJoinPairRoute.weight 303874 leaf1 leaf2
theorem case91: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,45,some 48⟩:=EarlyJoinPairRoute.start _ weight3
private def leaf4 := (EarlyJoinPairReceipts.route3996 0)
private def leaf5 := (EarlyJoinPairReceipts.route3996 1)
private def weight6 := EarlyJoinPairRoute.weight 289917 leaf4 leaf5
theorem case92: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,49,some 50⟩:=EarlyJoinPairRoute.start _ weight6
private theorem allAxes110:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,51,some 51⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinPairReceipts.route3944 0),
    (EarlyJoinPairReceipts.route3944 1),
    (EarlyJoinPairReceipts.route3944 2),
    (EarlyJoinPairReceipts.route3944 3),
    (EarlyJoinPairReceipts.route3944 4),
    (EarlyJoinPairReceipts.route3944 5),
    (EarlyJoinPairReceipts.route3944 6),
    (EarlyJoinPairReceipts.route3944 7),
    (EarlyJoinPairReceipts.route3944 8),
    (EarlyJoinPairReceipts.route3944 9),
    (EarlyJoinPairReceipts.route3944 10),
    (EarlyJoinPairReceipts.route3944 11),
    (EarlyJoinPairReceipts.route3944 12),
    (EarlyJoinPairReceipts.route3944 13),
    (EarlyJoinPairReceipts.route3944 14),
    (EarlyJoinPairReceipts.route3944 15),
    (EarlyJoinPairReceipts.route3960 0),
    (EarlyJoinPairReceipts.route3960 1),
    (EarlyJoinPairReceipts.route3960 2),
    (EarlyJoinPairReceipts.route3960 3),
    (EarlyJoinPairReceipts.route3960 4),
    (EarlyJoinPairReceipts.route3960 5),
    (EarlyJoinPairReceipts.route3960 6),
    (EarlyJoinPairReceipts.route3960 7),
    (EarlyJoinPairReceipts.route3960 8),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3969 EarlyJoinPairReceipts.check3969 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3970 EarlyJoinPairReceipts.check3970 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3971 EarlyJoinPairReceipts.check3971 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3972 EarlyJoinPairReceipts.check3972 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3973 EarlyJoinPairReceipts.check3973 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3974 EarlyJoinPairReceipts.check3974 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3975 EarlyJoinPairReceipts.check3975 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3976 EarlyJoinPairReceipts.check3976 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3977 EarlyJoinPairReceipts.check3977 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3978 EarlyJoinPairReceipts.check3978 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3979 EarlyJoinPairReceipts.check3979 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3980 EarlyJoinPairReceipts.check3980 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3981 EarlyJoinPairReceipts.check3981 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3982 EarlyJoinPairReceipts.check3982 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3983 EarlyJoinPairReceipts.check3983 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3984 EarlyJoinPairReceipts.check3984 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3985 EarlyJoinPairReceipts.check3985 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3986 EarlyJoinPairReceipts.check3986 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3987 EarlyJoinPairReceipts.check3987 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3988 EarlyJoinPairReceipts.check3988 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3989 EarlyJoinPairReceipts.check3989 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3990 EarlyJoinPairReceipts.check3990 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3991 EarlyJoinPairReceipts.check3991 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3992 EarlyJoinPairReceipts.check3992 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3993 EarlyJoinPairReceipts.check3993 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3994 EarlyJoinPairReceipts.check3994 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3995 EarlyJoinPairReceipts.check3995 (none),
    trivial⟩)
theorem case93: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,51,some 51⟩:=EarlyJoinPairRoute.start _ allAxes110
private theorem allAxes216:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,52,some 52⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 52 ⟨
    (EarlyJoinPairReceipts.route3891 0),
    (EarlyJoinPairReceipts.route3891 1),
    (EarlyJoinPairReceipts.route3891 2),
    (EarlyJoinPairReceipts.route3891 3),
    (EarlyJoinPairReceipts.route3891 4),
    (EarlyJoinPairReceipts.route3891 5),
    (EarlyJoinPairReceipts.route3891 6),
    (EarlyJoinPairReceipts.route3891 7),
    (EarlyJoinPairReceipts.route3891 8),
    (EarlyJoinPairReceipts.route3900 0),
    (EarlyJoinPairReceipts.route3900 1),
    (EarlyJoinPairReceipts.route3900 2),
    (EarlyJoinPairReceipts.route3900 3),
    (EarlyJoinPairReceipts.route3900 4),
    (EarlyJoinPairReceipts.route3900 5),
    (EarlyJoinPairReceipts.route3900 6),
    (EarlyJoinPairReceipts.route3900 7),
    (EarlyJoinPairReceipts.route3900 8),
    (EarlyJoinPairReceipts.route3900 9),
    (EarlyJoinPairReceipts.route3900 10),
    (EarlyJoinPairReceipts.route3900 11),
    (EarlyJoinPairReceipts.route3900 12),
    (EarlyJoinPairReceipts.route3900 13),
    (EarlyJoinPairReceipts.route3900 14),
    (EarlyJoinPairReceipts.route3900 15),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3916 EarlyJoinPairReceipts.check3916 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3917 EarlyJoinPairReceipts.check3917 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3918 EarlyJoinPairReceipts.check3918 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3919 EarlyJoinPairReceipts.check3919 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3920 EarlyJoinPairReceipts.check3920 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3921 EarlyJoinPairReceipts.check3921 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3922 EarlyJoinPairReceipts.check3922 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3923 EarlyJoinPairReceipts.check3923 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3924 EarlyJoinPairReceipts.check3924 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3925 EarlyJoinPairReceipts.check3925 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3926 EarlyJoinPairReceipts.check3926 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3927 EarlyJoinPairReceipts.check3927 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3928 EarlyJoinPairReceipts.check3928 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3929 EarlyJoinPairReceipts.check3929 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3930 EarlyJoinPairReceipts.check3930 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3931 EarlyJoinPairReceipts.check3931 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3932 EarlyJoinPairReceipts.check3932 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3933 EarlyJoinPairReceipts.check3933 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3934 EarlyJoinPairReceipts.check3934 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3935 EarlyJoinPairReceipts.check3935 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3936 EarlyJoinPairReceipts.check3936 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3937 EarlyJoinPairReceipts.check3937 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3938 EarlyJoinPairReceipts.check3938 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3939 EarlyJoinPairReceipts.check3939 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3940 EarlyJoinPairReceipts.check3940 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3941 EarlyJoinPairReceipts.check3941 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3942 EarlyJoinPairReceipts.check3942 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3943 EarlyJoinPairReceipts.check3943 (none),
    trivial⟩)
theorem case94: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,52,some 52⟩:=EarlyJoinPairRoute.start _ allAxes216
private theorem allAxes324:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,53,some 53⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 53 ⟨
    (EarlyJoinPairReceipts.route3837 0),
    (EarlyJoinPairReceipts.route3837 1),
    (EarlyJoinPairReceipts.route3837 2),
    (EarlyJoinPairReceipts.route3840 0),
    (EarlyJoinPairReceipts.route3840 1),
    (EarlyJoinPairReceipts.route3840 2),
    (EarlyJoinPairReceipts.route3840 3),
    (EarlyJoinPairReceipts.route3840 4),
    (EarlyJoinPairReceipts.route3840 5),
    (EarlyJoinPairReceipts.route3840 6),
    (EarlyJoinPairReceipts.route3840 7),
    (EarlyJoinPairReceipts.route3840 8),
    (EarlyJoinPairReceipts.route3840 9),
    (EarlyJoinPairReceipts.route3840 10),
    (EarlyJoinPairReceipts.route3840 11),
    (EarlyJoinPairReceipts.route3840 12),
    (EarlyJoinPairReceipts.route3840 13),
    (EarlyJoinPairReceipts.route3840 14),
    (EarlyJoinPairReceipts.route3840 15),
    (EarlyJoinPairReceipts.route3840 16),
    (EarlyJoinPairReceipts.route3840 17),
    (EarlyJoinPairReceipts.route3840 18),
    (EarlyJoinPairReceipts.route3840 19),
    (EarlyJoinPairReceipts.route3860 0),
    (EarlyJoinPairReceipts.route3860 1),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3862 EarlyJoinPairReceipts.check3862 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3863 EarlyJoinPairReceipts.check3863 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3864 EarlyJoinPairReceipts.check3864 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3865 EarlyJoinPairReceipts.check3865 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3866 EarlyJoinPairReceipts.check3866 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3867 EarlyJoinPairReceipts.check3867 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3868 EarlyJoinPairReceipts.check3868 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3869 EarlyJoinPairReceipts.check3869 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3870 EarlyJoinPairReceipts.check3870 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3871 EarlyJoinPairReceipts.check3871 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3872 EarlyJoinPairReceipts.check3872 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3873 EarlyJoinPairReceipts.check3873 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3874 EarlyJoinPairReceipts.check3874 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3875 EarlyJoinPairReceipts.check3875 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3876 EarlyJoinPairReceipts.check3876 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3877 EarlyJoinPairReceipts.check3877 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3878 EarlyJoinPairReceipts.check3878 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3879 EarlyJoinPairReceipts.check3879 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3880 EarlyJoinPairReceipts.check3880 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3881 EarlyJoinPairReceipts.check3881 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3882 EarlyJoinPairReceipts.check3882 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3883 EarlyJoinPairReceipts.check3883 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3884 EarlyJoinPairReceipts.check3884 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3885 EarlyJoinPairReceipts.check3885 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3886 EarlyJoinPairReceipts.check3886 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3887 EarlyJoinPairReceipts.check3887 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3888 EarlyJoinPairReceipts.check3888 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3889 EarlyJoinPairReceipts.check3889 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3890 EarlyJoinPairReceipts.check3890 (none),
    trivial⟩)
theorem case95: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,53,some 53⟩:=EarlyJoinPairRoute.start _ allAxes324
private theorem allAxes434:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,54,some 54⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 54 ⟨
    (EarlyJoinPairReceipts.route3782 0),
    (EarlyJoinPairReceipts.route3782 1),
    (EarlyJoinPairReceipts.route3782 2),
    (EarlyJoinPairReceipts.route3782 3),
    (EarlyJoinPairReceipts.route3782 4),
    (EarlyJoinPairReceipts.route3782 5),
    (EarlyJoinPairReceipts.route3782 6),
    (EarlyJoinPairReceipts.route3782 7),
    (EarlyJoinPairReceipts.route3782 8),
    (EarlyJoinPairReceipts.route3782 9),
    (EarlyJoinPairReceipts.route3782 10),
    (EarlyJoinPairReceipts.route3782 11),
    (EarlyJoinPairReceipts.route3782 12),
    (EarlyJoinPairReceipts.route3782 13),
    (EarlyJoinPairReceipts.route3782 14),
    (EarlyJoinPairReceipts.route3782 15),
    (EarlyJoinPairReceipts.route3782 16),
    (EarlyJoinPairReceipts.route3782 17),
    (EarlyJoinPairReceipts.route3800 0),
    (EarlyJoinPairReceipts.route3800 1),
    (EarlyJoinPairReceipts.route3800 2),
    (EarlyJoinPairReceipts.route3800 3),
    (EarlyJoinPairReceipts.route3800 4),
    (EarlyJoinPairReceipts.route3800 5),
    (EarlyJoinPairReceipts.route3800 6),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3807 EarlyJoinPairReceipts.check3807 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3808 EarlyJoinPairReceipts.check3808 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3809 EarlyJoinPairReceipts.check3809 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3810 EarlyJoinPairReceipts.check3810 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3811 EarlyJoinPairReceipts.check3811 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3812 EarlyJoinPairReceipts.check3812 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3813 EarlyJoinPairReceipts.check3813 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3814 EarlyJoinPairReceipts.check3814 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3815 EarlyJoinPairReceipts.check3815 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3816 EarlyJoinPairReceipts.check3816 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3817 EarlyJoinPairReceipts.check3817 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3818 EarlyJoinPairReceipts.check3818 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3819 EarlyJoinPairReceipts.check3819 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3820 EarlyJoinPairReceipts.check3820 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3821 EarlyJoinPairReceipts.check3821 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3822 EarlyJoinPairReceipts.check3822 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3823 EarlyJoinPairReceipts.check3823 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3824 EarlyJoinPairReceipts.check3824 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3825 EarlyJoinPairReceipts.check3825 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3826 EarlyJoinPairReceipts.check3826 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3827 EarlyJoinPairReceipts.check3827 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3828 EarlyJoinPairReceipts.check3828 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3829 EarlyJoinPairReceipts.check3829 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3830 EarlyJoinPairReceipts.check3830 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3831 EarlyJoinPairReceipts.check3831 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3832 EarlyJoinPairReceipts.check3832 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3833 EarlyJoinPairReceipts.check3833 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3834 EarlyJoinPairReceipts.check3834 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3835 EarlyJoinPairReceipts.check3835 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3836 EarlyJoinPairReceipts.check3836 (none),
    trivial⟩)
theorem case96: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,54,some 54⟩:=EarlyJoinPairRoute.start _ allAxes434
private theorem allAxes546:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,55,some 55⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 55 ⟨
    (EarlyJoinPairReceipts.route3726 0),
    (EarlyJoinPairReceipts.route3726 1),
    (EarlyJoinPairReceipts.route3726 2),
    (EarlyJoinPairReceipts.route3726 3),
    (EarlyJoinPairReceipts.route3726 4),
    (EarlyJoinPairReceipts.route3726 5),
    (EarlyJoinPairReceipts.route3726 6),
    (EarlyJoinPairReceipts.route3726 7),
    (EarlyJoinPairReceipts.route3726 8),
    (EarlyJoinPairReceipts.route3726 9),
    (EarlyJoinPairReceipts.route3726 10),
    (EarlyJoinPairReceipts.route3726 11),
    (EarlyJoinPairReceipts.route3726 12),
    (EarlyJoinPairReceipts.route3726 13),
    (EarlyJoinPairReceipts.route3740 0),
    (EarlyJoinPairReceipts.route3740 1),
    (EarlyJoinPairReceipts.route3740 2),
    (EarlyJoinPairReceipts.route3740 3),
    (EarlyJoinPairReceipts.route3740 4),
    (EarlyJoinPairReceipts.route3740 5),
    (EarlyJoinPairReceipts.route3740 6),
    (EarlyJoinPairReceipts.route3740 7),
    (EarlyJoinPairReceipts.route3740 8),
    (EarlyJoinPairReceipts.route3740 9),
    (EarlyJoinPairReceipts.route3740 10),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3751 EarlyJoinPairReceipts.check3751 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3752 EarlyJoinPairReceipts.check3752 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3753 EarlyJoinPairReceipts.check3753 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3754 EarlyJoinPairReceipts.check3754 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3755 EarlyJoinPairReceipts.check3755 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3756 EarlyJoinPairReceipts.check3756 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3757 EarlyJoinPairReceipts.check3757 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3758 EarlyJoinPairReceipts.check3758 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3759 EarlyJoinPairReceipts.check3759 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3760 EarlyJoinPairReceipts.check3760 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3761 EarlyJoinPairReceipts.check3761 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3762 EarlyJoinPairReceipts.check3762 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3763 EarlyJoinPairReceipts.check3763 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3764 EarlyJoinPairReceipts.check3764 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3765 EarlyJoinPairReceipts.check3765 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3766 EarlyJoinPairReceipts.check3766 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3767 EarlyJoinPairReceipts.check3767 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3768 EarlyJoinPairReceipts.check3768 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3769 EarlyJoinPairReceipts.check3769 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3770 EarlyJoinPairReceipts.check3770 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3771 EarlyJoinPairReceipts.check3771 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3772 EarlyJoinPairReceipts.check3772 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3773 EarlyJoinPairReceipts.check3773 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3774 EarlyJoinPairReceipts.check3774 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3775 EarlyJoinPairReceipts.check3775 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3776 EarlyJoinPairReceipts.check3776 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3777 EarlyJoinPairReceipts.check3777 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3778 EarlyJoinPairReceipts.check3778 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3779 EarlyJoinPairReceipts.check3779 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3780 EarlyJoinPairReceipts.check3780 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3781 EarlyJoinPairReceipts.check3781 (none),
    trivial⟩)
theorem case97: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,55,some 55⟩:=EarlyJoinPairRoute.start _ allAxes546
private theorem allAxes660:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,56,some 56⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 56 ⟨
    (EarlyJoinPairReceipts.route3669 0),
    (EarlyJoinPairReceipts.route3669 1),
    (EarlyJoinPairReceipts.route3669 2),
    (EarlyJoinPairReceipts.route3669 3),
    (EarlyJoinPairReceipts.route3669 4),
    (EarlyJoinPairReceipts.route3669 5),
    (EarlyJoinPairReceipts.route3669 6),
    (EarlyJoinPairReceipts.route3669 7),
    (EarlyJoinPairReceipts.route3669 8),
    (EarlyJoinPairReceipts.route3669 9),
    (EarlyJoinPairReceipts.route3669 10),
    (EarlyJoinPairReceipts.route3680 0),
    (EarlyJoinPairReceipts.route3680 1),
    (EarlyJoinPairReceipts.route3680 2),
    (EarlyJoinPairReceipts.route3680 3),
    (EarlyJoinPairReceipts.route3680 4),
    (EarlyJoinPairReceipts.route3680 5),
    (EarlyJoinPairReceipts.route3680 6),
    (EarlyJoinPairReceipts.route3680 7),
    (EarlyJoinPairReceipts.route3680 8),
    (EarlyJoinPairReceipts.route3680 9),
    (EarlyJoinPairReceipts.route3680 10),
    (EarlyJoinPairReceipts.route3680 11),
    (EarlyJoinPairReceipts.route3680 12),
    (EarlyJoinPairReceipts.route3680 13),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3694 EarlyJoinPairReceipts.check3694 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3695 EarlyJoinPairReceipts.check3695 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3696 EarlyJoinPairReceipts.check3696 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3697 EarlyJoinPairReceipts.check3697 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3698 EarlyJoinPairReceipts.check3698 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3699 EarlyJoinPairReceipts.check3699 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3700 EarlyJoinPairReceipts.check3700 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3701 EarlyJoinPairReceipts.check3701 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3702 EarlyJoinPairReceipts.check3702 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3703 EarlyJoinPairReceipts.check3703 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3704 EarlyJoinPairReceipts.check3704 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3705 EarlyJoinPairReceipts.check3705 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3706 EarlyJoinPairReceipts.check3706 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3707 EarlyJoinPairReceipts.check3707 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3708 EarlyJoinPairReceipts.check3708 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3709 EarlyJoinPairReceipts.check3709 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3710 EarlyJoinPairReceipts.check3710 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3711 EarlyJoinPairReceipts.check3711 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3712 EarlyJoinPairReceipts.check3712 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3713 EarlyJoinPairReceipts.check3713 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3714 EarlyJoinPairReceipts.check3714 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3715 EarlyJoinPairReceipts.check3715 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3716 EarlyJoinPairReceipts.check3716 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3717 EarlyJoinPairReceipts.check3717 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3718 EarlyJoinPairReceipts.check3718 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3719 EarlyJoinPairReceipts.check3719 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3720 EarlyJoinPairReceipts.check3720 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3721 EarlyJoinPairReceipts.check3721 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3722 EarlyJoinPairReceipts.check3722 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3723 EarlyJoinPairReceipts.check3723 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3724 EarlyJoinPairReceipts.check3724 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3725 EarlyJoinPairReceipts.check3725 (none),
    trivial⟩)
theorem case98: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,56,some 56⟩:=EarlyJoinPairRoute.start _ allAxes660
private theorem allAxes776:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,2,57,some 57⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 57 ⟨
    (EarlyJoinPairReceipts.route3600 11),
    (EarlyJoinPairReceipts.route3600 12),
    (EarlyJoinPairReceipts.route3600 13),
    (EarlyJoinPairReceipts.route3600 14),
    (EarlyJoinPairReceipts.route3600 15),
    (EarlyJoinPairReceipts.route3600 16),
    (EarlyJoinPairReceipts.route3600 17),
    (EarlyJoinPairReceipts.route3600 18),
    (EarlyJoinPairReceipts.route3600 19),
    (EarlyJoinPairReceipts.route3620 0),
    (EarlyJoinPairReceipts.route3620 1),
    (EarlyJoinPairReceipts.route3620 2),
    (EarlyJoinPairReceipts.route3620 3),
    (EarlyJoinPairReceipts.route3620 4),
    (EarlyJoinPairReceipts.route3620 5),
    (EarlyJoinPairReceipts.route3620 6),
    (EarlyJoinPairReceipts.route3620 7),
    (EarlyJoinPairReceipts.route3620 8),
    (EarlyJoinPairReceipts.route3620 9),
    (EarlyJoinPairReceipts.route3620 10),
    (EarlyJoinPairReceipts.route3620 11),
    (EarlyJoinPairReceipts.route3620 12),
    (EarlyJoinPairReceipts.route3620 13),
    (EarlyJoinPairReceipts.route3620 14),
    (EarlyJoinPairReceipts.route3620 15),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3636 EarlyJoinPairReceipts.check3636 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3637 EarlyJoinPairReceipts.check3637 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3638 EarlyJoinPairReceipts.check3638 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3639 EarlyJoinPairReceipts.check3639 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3640 EarlyJoinPairReceipts.check3640 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3641 EarlyJoinPairReceipts.check3641 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3642 EarlyJoinPairReceipts.check3642 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3643 EarlyJoinPairReceipts.check3643 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3644 EarlyJoinPairReceipts.check3644 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3645 EarlyJoinPairReceipts.check3645 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3646 EarlyJoinPairReceipts.check3646 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3647 EarlyJoinPairReceipts.check3647 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3648 EarlyJoinPairReceipts.check3648 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3649 EarlyJoinPairReceipts.check3649 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3650 EarlyJoinPairReceipts.check3650 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3651 EarlyJoinPairReceipts.check3651 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3652 EarlyJoinPairReceipts.check3652 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3653 EarlyJoinPairReceipts.check3653 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3654 EarlyJoinPairReceipts.check3654 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3655 EarlyJoinPairReceipts.check3655 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3656 EarlyJoinPairReceipts.check3656 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3657 EarlyJoinPairReceipts.check3657 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3658 EarlyJoinPairReceipts.check3658 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3659 EarlyJoinPairReceipts.check3659 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3660 EarlyJoinPairReceipts.check3660 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3661 EarlyJoinPairReceipts.check3661 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3662 EarlyJoinPairReceipts.check3662 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3663 EarlyJoinPairReceipts.check3663 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3664 EarlyJoinPairReceipts.check3664 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3665 EarlyJoinPairReceipts.check3665 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3666 EarlyJoinPairReceipts.check3666 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3667 EarlyJoinPairReceipts.check3667 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3668 EarlyJoinPairReceipts.check3668 (none),
    trivial⟩)
theorem case99: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,57,some 57⟩:=EarlyJoinPairRoute.start _ allAxes776
end Research6969.EarlyJoinHardFit4At090
end Z6969Source2938

-- Source: Research6969.PairReceipts202
section Z6969Source2939
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4040 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,0,none,385979,[EarlyJoinMeasuredChoices.test831],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,3,separateIntersection⟩]
private theorem paid4040 : EarlyJoinStockPairs.checked rows4040 = true := by decide +kernel
theorem route4040 (i : Fin 20) : (rows4040.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4040 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2939

-- Source: Research6969.PairReceipts203
section Z6969Source2940
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4060 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩,3,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,16,some 16,0,none,385979,[EarlyJoinMeasuredChoices.test807],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,15,some 15,0,none,385979,[EarlyJoinMeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,13,some 14,0,none,385979,[EarlyJoinMeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,9,some 12,0,none,385979,[EarlyJoinMeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,4,some 8,0,none,385979,[EarlyJoinMeasuredChoices.test671],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨64,650,12,1,49,some 64,0,none,128659,[EarlyJoinMeasuredChoices.test5,EarlyJoinMeasuredChoices.test6],[]⟩,3,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,650,12,1,41,some 48,0,none,128659,[EarlyJoinMeasuredChoices.test3,EarlyJoinMeasuredChoices.test4],[]⟩,3,⟨.affine,.whole,.impossible,0⟩⟩,
  ⟨⟨64,650,12,2,52,some 52,0,none,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test69],[]⟩,3,⟨(.node 8037717589341619),.intersection,.impossible,288407⟩⟩,
  ⟨⟨64,650,12,2,51,some 51,0,some 0,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,1,some 1,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,2,some 2,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,3,some 3,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,51,some 51,4,some 4,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,3,separateWhole⟩]
private theorem paid4060 : EarlyJoinStockPairs.checked rows4060 = true := by decide +kernel
theorem route4060 (i : Fin 19) : (rows4060.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4060 i

def cell4074:EarlyJoinPairCell.Row:=⟨64,650,12,2,52,some 52,0,none,288407,[EarlyJoinMeasuredChoices.test116,EarlyJoinMeasuredChoices.test117],[]⟩
theorem check4074:(cell4074.cap (3:Fin 18)).grade<cell4074.lowerGrade-cell4074.off:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2940

-- Source: Research6969.EarlyJoinHardFit4At100
section Z6969Source2941
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At100
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route3600 9)
private def leaf1 := (EarlyJoinPairReceipts.route3600 10)
private def weight2 := EarlyJoinPairRoute.weight 283522 leaf0 leaf1
theorem case100: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,58,some 58⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route3600 8)
theorem case101: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,59,some 60⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route3600 7)
theorem case102: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,2,61,some 64⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4060 10)
theorem case103: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4060 9)
theorem case104: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4060 8)
theorem case105: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,13,some 14⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4060 7)
theorem case106: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,15,some 15⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4060 6)
theorem case107: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,16,some 16⟩:=EarlyJoinPairRoute.start _ leaf9
private theorem allAxes45:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,3,17,some 17⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 17 ⟨
    (EarlyJoinPairReceipts.route4040 8),
    (EarlyJoinPairReceipts.route4040 9),
    (EarlyJoinPairReceipts.route4040 10),
    (EarlyJoinPairReceipts.route4040 11),
    (EarlyJoinPairReceipts.route4040 12),
    (EarlyJoinPairReceipts.route4040 13),
    (EarlyJoinPairReceipts.route4040 14),
    (EarlyJoinPairReceipts.route4040 15),
    (EarlyJoinPairReceipts.route4040 16),
    (EarlyJoinPairReceipts.route4040 17),
    (EarlyJoinPairReceipts.route4040 18),
    (EarlyJoinPairReceipts.route4040 19),
    (EarlyJoinPairReceipts.route4060 0),
    (EarlyJoinPairReceipts.route4060 1),
    (EarlyJoinPairReceipts.route4060 2),
    (EarlyJoinPairReceipts.route4060 3),
    (EarlyJoinPairReceipts.route4060 4),
    (EarlyJoinPairReceipts.route4060 5),
    trivial⟩)
theorem case108: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,17,some 17⟩:=EarlyJoinPairRoute.start _ allAxes45
private def leaf46 := (EarlyJoinPairReceipts.route4040 7)
theorem case109: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,18,some 18⟩:=EarlyJoinPairRoute.start _ leaf46
end Research6969.EarlyJoinHardFit4At100
end Z6969Source2941

-- Source: Research6969.PairReceipts201
section Z6969Source2942
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4020 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,29,some 30,0,none,385979,[EarlyJoinMeasuredChoices.test977],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,27,some 28,0,none,385979,[EarlyJoinMeasuredChoices.test952],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,25,some 26,0,none,385979,[EarlyJoinMeasuredChoices.test924],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,23,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test896],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,0,none,385979,[EarlyJoinMeasuredChoices.test882],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,0,none,385979,[EarlyJoinMeasuredChoices.test856],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,3,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,3,separateIntersection⟩]
private theorem paid4020 : EarlyJoinStockPairs.checked rows4020 = true := by decide +kernel
theorem route4020 (i : Fin 20) : (rows4020.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4020 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2942

-- Source: Research6969.EarlyJoinHardFit4At110
section Z6969Source2943
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At110
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes39:EarlyJoinPairRoute.Done (3:Fin 18) ⟨⟨50,63,10,3,19,some 19⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 19 ⟨
    (EarlyJoinPairReceipts.route4020 7),
    (EarlyJoinPairReceipts.route4020 8),
    (EarlyJoinPairReceipts.route4020 9),
    (EarlyJoinPairReceipts.route4020 10),
    (EarlyJoinPairReceipts.route4020 11),
    (EarlyJoinPairReceipts.route4020 12),
    (EarlyJoinPairReceipts.route4020 13),
    (EarlyJoinPairReceipts.route4020 14),
    (EarlyJoinPairReceipts.route4020 15),
    (EarlyJoinPairReceipts.route4020 16),
    (EarlyJoinPairReceipts.route4020 17),
    (EarlyJoinPairReceipts.route4020 18),
    (EarlyJoinPairReceipts.route4020 19),
    (EarlyJoinPairReceipts.route4040 0),
    (EarlyJoinPairReceipts.route4040 1),
    (EarlyJoinPairReceipts.route4040 2),
    (EarlyJoinPairReceipts.route4040 3),
    (EarlyJoinPairReceipts.route4040 4),
    (EarlyJoinPairReceipts.route4040 5),
    (EarlyJoinPairReceipts.route4040 6),
    trivial⟩)
theorem case110: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,19,some 19⟩:=EarlyJoinPairRoute.start _ allAxes39
private def leaf40 := (EarlyJoinPairReceipts.route4020 6)
theorem case111: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,20,some 20⟩:=EarlyJoinPairRoute.start _ leaf40
private def leaf41 := (EarlyJoinPairReceipts.route4020 5)
theorem case112: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,21,some 21⟩:=EarlyJoinPairRoute.start _ leaf41
private def leaf42 := (EarlyJoinPairReceipts.route4020 4)
theorem case113: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,22,some 22⟩:=EarlyJoinPairRoute.start _ leaf42
private def leaf43 := (EarlyJoinPairReceipts.route4020 3)
theorem case114: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,23,some 24⟩:=EarlyJoinPairRoute.start _ leaf43
private def leaf44 := (EarlyJoinPairReceipts.route4020 2)
theorem case115: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,25,some 26⟩:=EarlyJoinPairRoute.start _ leaf44
private def leaf45 := (EarlyJoinPairReceipts.route4020 1)
theorem case116: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,27,some 28⟩:=EarlyJoinPairRoute.start _ leaf45
private def leaf46 := (EarlyJoinPairReceipts.route4020 0)
theorem case117: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,29,some 30⟩:=EarlyJoinPairRoute.start _ leaf46
private def leaf47 := (EarlyJoinPairReceipts.route4000 19)
theorem case118: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,31,some 32⟩:=EarlyJoinPairRoute.start _ leaf47
private def leaf48 := (EarlyJoinPairReceipts.route4000 18)
theorem case119: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,33,some 36⟩:=EarlyJoinPairRoute.start _ leaf48
end Research6969.EarlyJoinHardFit4At110
end Z6969Source2943

-- Source: Research6969.PairReceipts209
section Z6969Source2944
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4180 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,650,12,2,47,some 48,0,none,257319,[EarlyJoinMeasuredChoices.test57,EarlyJoinMeasuredChoices.test58],[]⟩,3,⟨(.node 30356177069092645),.intersection,.impossible,303874⟩⟩,
  ⟨⟨64,650,12,2,47,some 48,0,none,303874,[EarlyJoinMeasuredChoices.test170,EarlyJoinMeasuredChoices.test171],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,45,some 46,0,none,257319,[EarlyJoinMeasuredChoices.test55,EarlyJoinMeasuredChoices.test56],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,41,some 44,0,none,257319,[EarlyJoinMeasuredChoices.test49,EarlyJoinMeasuredChoices.test50],[]⟩,3,⟨(.node 8044526736652215),.intersection,.impossible,294092⟩⟩,
  ⟨⟨64,650,12,2,41,some 44,0,none,294092,[EarlyJoinMeasuredChoices.test124,EarlyJoinMeasuredChoices.test140],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,37,some 40,0,none,257319,[EarlyJoinMeasuredChoices.test45,EarlyJoinMeasuredChoices.test46],[]⟩,3,⟨(.node 8049453123893304),.intersection,.impossible,296579⟩⟩,
  ⟨⟨64,650,12,2,37,some 40,0,none,296579,[EarlyJoinMeasuredChoices.test158],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,33,some 36,0,none,257319,[EarlyJoinMeasuredChoices.test43,EarlyJoinMeasuredChoices.test44],[]⟩,3,⟨(.node 8056009602344155),.intersection,.impossible,298829⟩⟩,
  ⟨⟨64,650,12,2,33,some 36,0,none,298829,[EarlyJoinMeasuredChoices.test156,EarlyJoinMeasuredChoices.test161],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,29,some 32,0,none,257319,[EarlyJoinMeasuredChoices.test39],[]⟩,3,⟨(.node 8065035025852054),.intersection,.impossible,300842⟩⟩,
  ⟨⟨64,650,12,2,29,some 32,0,none,300842,[EarlyJoinMeasuredChoices.test164,EarlyJoinMeasuredChoices.test165],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,27,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test37],[]⟩,3,⟨(.node 8079402342570558),.intersection,.impossible,302619⟩⟩,
  ⟨⟨64,650,12,2,27,some 28,0,none,302619,[EarlyJoinMeasuredChoices.test168,EarlyJoinMeasuredChoices.test169],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,25,some 26,0,none,257319,[EarlyJoinMeasuredChoices.test35,EarlyJoinMeasuredChoices.test36],[]⟩,3,⟨(.node 8088170404923184),.intersection,.impossible,303418⟩⟩,
  ⟨⟨64,650,12,2,25,some 26,0,none,303418,[EarlyJoinMeasuredChoices.test167,EarlyJoinMeasuredChoices.test172],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,23,some 24,0,none,257319,[EarlyJoinMeasuredChoices.test29,EarlyJoinMeasuredChoices.test32],[]⟩,3,⟨(.node 31087326890584276),.intersection,.impossible,307280⟩⟩,
  ⟨⟨64,650,12,2,23,some 24,0,none,307280,[EarlyJoinMeasuredChoices.test425],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,21,some 22,0,none,257319,[EarlyJoinMeasuredChoices.test25,EarlyJoinMeasuredChoices.test26],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,17,some 20,0,none,257319,[],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,13,some 16,0,none,257319,[],[]⟩,3,surfaceWhole⟩]
private theorem paid4180 : EarlyJoinStockPairs.checked rows4180 = true := by decide +kernel
theorem route4180 (i : Fin 20) : (rows4180.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4180 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2944

-- Source: Research6969.PairReceipts210
section Z6969Source2945
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4200 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,650,12,2,9,some 12,0,none,257319,[],[]⟩,3,surfaceWhole⟩,
  ⟨⟨64,650,12,2,4,some 8,0,none,257319,[],[]⟩,3,⟨.surface,.whole,.surface,0⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257319,[EarlyJoinMeasuredChoices.test36],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257319,[],[]⟩,4,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,21,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test869],[]⟩,4,markedIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,4,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,4,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,4,separateIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,4,markedAxisIntersection⟩,
  ⟨⟨25,27,9,3,17,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,4,markedAxisIntersection⟩]
private theorem paid4200 : EarlyJoinStockPairs.checked rows4200 = true := by decide +kernel
theorem route4200 (i : Fin 20) : (rows4200.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4200 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2945

-- Source: Research6969.EarlyJoinHardFit4At120
section Z6969Source2946
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit4At120
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4000 17)
theorem case120: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,37,some 38⟩:=EarlyJoinPairRoute.start _ leaf0
private def leaf1 := (EarlyJoinPairReceipts.route4000 16)
theorem case121: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨50,63,10,3,39,some 40⟩:=EarlyJoinPairRoute.start _ leaf1
private def leaf2 := (EarlyJoinPairReceipts.route4060 12)
theorem case122: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,1,41,some 48⟩:=EarlyJoinPairRoute.start _ leaf2
private def leaf3 := (EarlyJoinPairReceipts.route4060 11)
theorem case123: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,1,49,some 64⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4200 1)
theorem case124: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf4
private def leaf5 := (EarlyJoinPairReceipts.route4200 0)
theorem case125: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf5
private def leaf6 := (EarlyJoinPairReceipts.route4180 19)
theorem case126: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,13,some 16⟩:=EarlyJoinPairRoute.start _ leaf6
private def leaf7 := (EarlyJoinPairReceipts.route4180 18)
theorem case127: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,17,some 20⟩:=EarlyJoinPairRoute.start _ leaf7
private def leaf8 := (EarlyJoinPairReceipts.route4180 17)
theorem case128: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,21,some 22⟩:=EarlyJoinPairRoute.start _ leaf8
private def leaf9 := (EarlyJoinPairReceipts.route4180 15)
private def leaf10 := (EarlyJoinPairReceipts.route4180 16)
private def weight11 := EarlyJoinPairRoute.weight 307280 leaf9 leaf10
theorem case129: EarlyJoinNormalRoute.Done (3:Fin 18) ⟨64,650,12,2,23,some 24⟩:=EarlyJoinPairRoute.start _ weight11
end Research6969.EarlyJoinHardFit4At120
end Z6969Source2946

-- Source: Research6969.PairReceipts206
section Z6969Source2947
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4120:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,45,some 45,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4120:(cell4120.cap (3:Fin 18)).grade<cell4120.lowerGrade-cell4120.off:=by decide +kernel
def cell4121:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,46,some 46,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4121:(cell4121.cap (3:Fin 18)).grade<cell4121.lowerGrade-cell4121.off:=by decide +kernel
def cell4122:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,47,some 47,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4122:(cell4122.cap (3:Fin 18)).grade<cell4122.lowerGrade-cell4122.off:=by decide +kernel
def cell4123:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,48,some 48,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4123:(cell4123.cap (3:Fin 18)).grade<cell4123.lowerGrade-cell4123.off:=by decide +kernel
def cell4124:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,49,some 49,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1812]⟩
theorem check4124:(cell4124.cap (3:Fin 18)).grade<cell4124.lowerGrade-cell4124.off:=by decide +kernel
def cell4125:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,50,some 50,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813]⟩
theorem check4125:(cell4125.cap (3:Fin 18)).grade<cell4125.lowerGrade-cell4125.off:=by decide +kernel
def cell4126:EarlyJoinPairCell.Row:=⟨64,650,12,2,51,some 51,51,some 51,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4126:(cell4126.cap (3:Fin 18)).grade<cell4126.lowerGrade-cell4126.off:=by decide +kernel
private def rows4127 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,650,12,2,50,some 50,0,some 0,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,1,some 1,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,2,some 2,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,3,some 3,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,4,some 4,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,5,some 5,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,6,some 6,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,7,some 7,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,8,some 8,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,9,some 9,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,10,some 10,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,11,some 11,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1774]⟩,3,separateWhole⟩,
  ⟨⟨64,650,12,2,50,some 50,12,some 12,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1775]⟩,3,separateWhole⟩]
private theorem paid4127 : EarlyJoinStockPairs.checked rows4127 = true := by decide +kernel
theorem route4127 (i : Fin 13) : (rows4127.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4127 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2947
