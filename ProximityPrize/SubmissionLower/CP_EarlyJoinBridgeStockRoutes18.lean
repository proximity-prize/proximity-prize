import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockPairs
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeStockRoutes17
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows0_bf4a0cc067250fc3
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeMeasuresRows3_79ee3913c221bd43

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts342
section Z6969Source2816
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6840 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨62,62,10,3,14,some 14,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,14,some 14,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6840 : EarlyJoinBridgeStockPairs.checked rows6840 = true := by decide +kernel
theorem route6840 (i : Fin 14) : (rows6840.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6840 i

def cell6842:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,14,some 14,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6842:EarlyJoinBridgeThreeRule.check cell6842 (2:Fin 18)=true:=by decide +kernel
def cell6843:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,14,some 14,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6843:EarlyJoinBridgeThreeRule.check cell6843 (2:Fin 18)=true:=by decide +kernel
def cell6844:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,14,some 14,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6844:EarlyJoinBridgeThreeRule.check cell6844 (2:Fin 18)=true:=by decide +kernel

def cell6857:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,14,some 14,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6857:EarlyJoinBridgeThreeRule.check cell6857 (2:Fin 18)=true:=by decide +kernel
def cell6858:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,14,some 14,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6858:EarlyJoinBridgeThreeRule.check cell6858 (2:Fin 18)=true:=by decide +kernel
def cell6859:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,14,some 14,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test785],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6859:EarlyJoinBridgeThreeRule.check cell6859 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2816

-- Source: Research6969.EarlyJoinBridgeHardFit3At130
section Z6969Source2817
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeHardFit3At130
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes111:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨50,63,10,2,55,some 55⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 55 ⟨
    (EarlyJoinBridgePairReceipts.route3010 0),
    (EarlyJoinBridgePairReceipts.route3010 1),
    (EarlyJoinBridgePairReceipts.route3010 2),
    (EarlyJoinBridgePairReceipts.route3010 3),
    (EarlyJoinBridgePairReceipts.route3010 4),
    (EarlyJoinBridgePairReceipts.route3010 5),
    (EarlyJoinBridgePairReceipts.route3010 6),
    (EarlyJoinBridgePairReceipts.route3010 7),
    (EarlyJoinBridgePairReceipts.route3010 8),
    (EarlyJoinBridgePairReceipts.route3010 9),
    (EarlyJoinBridgePairReceipts.route3020 0),
    (EarlyJoinBridgePairReceipts.route3020 1),
    (EarlyJoinBridgePairReceipts.route3020 2),
    (EarlyJoinBridgePairReceipts.route3020 3),
    (EarlyJoinBridgePairReceipts.route3020 4),
    (EarlyJoinBridgePairReceipts.route3020 5),
    (EarlyJoinBridgePairReceipts.route3020 6),
    (EarlyJoinBridgePairReceipts.route3020 7),
    (EarlyJoinBridgePairReceipts.route3020 8),
    (EarlyJoinBridgePairReceipts.route3020 9),
    (EarlyJoinBridgePairReceipts.route3020 10),
    (EarlyJoinBridgePairReceipts.route3020 11),
    (EarlyJoinBridgePairReceipts.route3020 12),
    (EarlyJoinBridgePairReceipts.route3020 13),
    (EarlyJoinBridgePairReceipts.route3020 14),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3035 EarlyJoinBridgePairReceipts.check3035 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3036 EarlyJoinBridgePairReceipts.check3036 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3037 EarlyJoinBridgePairReceipts.check3037 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3038 EarlyJoinBridgePairReceipts.check3038 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3039 EarlyJoinBridgePairReceipts.check3039 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3040 EarlyJoinBridgePairReceipts.check3040 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3041 EarlyJoinBridgePairReceipts.check3041 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3042 EarlyJoinBridgePairReceipts.check3042 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3043 EarlyJoinBridgePairReceipts.check3043 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3044 EarlyJoinBridgePairReceipts.check3044 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3045 EarlyJoinBridgePairReceipts.check3045 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3046 EarlyJoinBridgePairReceipts.check3046 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3047 EarlyJoinBridgePairReceipts.check3047 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3048 EarlyJoinBridgePairReceipts.check3048 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3049 EarlyJoinBridgePairReceipts.check3049 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3050 EarlyJoinBridgePairReceipts.check3050 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3051 EarlyJoinBridgePairReceipts.check3051 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3052 EarlyJoinBridgePairReceipts.check3052 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3053 EarlyJoinBridgePairReceipts.check3053 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3054 EarlyJoinBridgePairReceipts.check3054 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3055 EarlyJoinBridgePairReceipts.check3055 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3056 EarlyJoinBridgePairReceipts.check3056 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3057 EarlyJoinBridgePairReceipts.check3057 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3058 EarlyJoinBridgePairReceipts.check3058 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3059 EarlyJoinBridgePairReceipts.check3059 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3060 EarlyJoinBridgePairReceipts.check3060 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3061 EarlyJoinBridgePairReceipts.check3061 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3062 EarlyJoinBridgePairReceipts.check3062 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3063 EarlyJoinBridgePairReceipts.check3063 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3064 EarlyJoinBridgePairReceipts.check3064 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3065 EarlyJoinBridgePairReceipts.check3065 (none),
    trivial⟩)
theorem case130: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,55,some 55⟩:=EarlyJoinBridgePairRoute.start _ allAxes111
private theorem allAxes225:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨50,63,10,2,56,some 56⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 56 ⟨
    (EarlyJoinBridgePairReceipts.route2953 0),
    (EarlyJoinBridgePairReceipts.route2953 1),
    (EarlyJoinBridgePairReceipts.route2953 2),
    (EarlyJoinBridgePairReceipts.route2953 3),
    (EarlyJoinBridgePairReceipts.route2953 4),
    (EarlyJoinBridgePairReceipts.route2953 5),
    (EarlyJoinBridgePairReceipts.route2953 6),
    (EarlyJoinBridgePairReceipts.route2960 0),
    (EarlyJoinBridgePairReceipts.route2960 1),
    (EarlyJoinBridgePairReceipts.route2960 2),
    (EarlyJoinBridgePairReceipts.route2960 3),
    (EarlyJoinBridgePairReceipts.route2960 4),
    (EarlyJoinBridgePairReceipts.route2960 5),
    (EarlyJoinBridgePairReceipts.route2960 6),
    (EarlyJoinBridgePairReceipts.route2960 7),
    (EarlyJoinBridgePairReceipts.route2960 8),
    (EarlyJoinBridgePairReceipts.route2960 9),
    (EarlyJoinBridgePairReceipts.route2960 10),
    (EarlyJoinBridgePairReceipts.route2960 11),
    (EarlyJoinBridgePairReceipts.route2960 12),
    (EarlyJoinBridgePairReceipts.route2960 13),
    (EarlyJoinBridgePairReceipts.route2960 14),
    (EarlyJoinBridgePairReceipts.route2960 15),
    (EarlyJoinBridgePairReceipts.route2960 16),
    (EarlyJoinBridgePairReceipts.route2960 17),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2978 EarlyJoinBridgePairReceipts.check2978 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2979 EarlyJoinBridgePairReceipts.check2979 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2980 EarlyJoinBridgePairReceipts.check2980 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2981 EarlyJoinBridgePairReceipts.check2981 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2982 EarlyJoinBridgePairReceipts.check2982 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2983 EarlyJoinBridgePairReceipts.check2983 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2984 EarlyJoinBridgePairReceipts.check2984 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2985 EarlyJoinBridgePairReceipts.check2985 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2986 EarlyJoinBridgePairReceipts.check2986 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2987 EarlyJoinBridgePairReceipts.check2987 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2988 EarlyJoinBridgePairReceipts.check2988 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2989 EarlyJoinBridgePairReceipts.check2989 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2990 EarlyJoinBridgePairReceipts.check2990 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2991 EarlyJoinBridgePairReceipts.check2991 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2992 EarlyJoinBridgePairReceipts.check2992 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2993 EarlyJoinBridgePairReceipts.check2993 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2994 EarlyJoinBridgePairReceipts.check2994 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2995 EarlyJoinBridgePairReceipts.check2995 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2996 EarlyJoinBridgePairReceipts.check2996 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2997 EarlyJoinBridgePairReceipts.check2997 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2998 EarlyJoinBridgePairReceipts.check2998 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2999 EarlyJoinBridgePairReceipts.check2999 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3000 EarlyJoinBridgePairReceipts.check3000 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3001 EarlyJoinBridgePairReceipts.check3001 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3002 EarlyJoinBridgePairReceipts.check3002 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3003 EarlyJoinBridgePairReceipts.check3003 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3004 EarlyJoinBridgePairReceipts.check3004 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3005 EarlyJoinBridgePairReceipts.check3005 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3006 EarlyJoinBridgePairReceipts.check3006 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3007 EarlyJoinBridgePairReceipts.check3007 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3008 EarlyJoinBridgePairReceipts.check3008 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell3009 EarlyJoinBridgePairReceipts.check3009 (none),
    trivial⟩)
theorem case131: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,56,some 56⟩:=EarlyJoinBridgePairRoute.start _ allAxes225
private theorem allAxes341:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨50,63,10,2,57,some 57⟩,0,none,257277,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 57 ⟨
    (EarlyJoinBridgePairReceipts.route2880 15),
    (EarlyJoinBridgePairReceipts.route2880 16),
    (EarlyJoinBridgePairReceipts.route2880 17),
    (EarlyJoinBridgePairReceipts.route2880 18),
    (EarlyJoinBridgePairReceipts.route2880 19),
    (EarlyJoinBridgePairReceipts.route2900 0),
    (EarlyJoinBridgePairReceipts.route2900 1),
    (EarlyJoinBridgePairReceipts.route2900 2),
    (EarlyJoinBridgePairReceipts.route2900 3),
    (EarlyJoinBridgePairReceipts.route2900 4),
    (EarlyJoinBridgePairReceipts.route2900 5),
    (EarlyJoinBridgePairReceipts.route2900 6),
    (EarlyJoinBridgePairReceipts.route2900 7),
    (EarlyJoinBridgePairReceipts.route2900 8),
    (EarlyJoinBridgePairReceipts.route2900 9),
    (EarlyJoinBridgePairReceipts.route2900 10),
    (EarlyJoinBridgePairReceipts.route2900 11),
    (EarlyJoinBridgePairReceipts.route2900 12),
    (EarlyJoinBridgePairReceipts.route2900 13),
    (EarlyJoinBridgePairReceipts.route2900 14),
    (EarlyJoinBridgePairReceipts.route2900 15),
    (EarlyJoinBridgePairReceipts.route2900 16),
    (EarlyJoinBridgePairReceipts.route2900 17),
    (EarlyJoinBridgePairReceipts.route2900 18),
    (EarlyJoinBridgePairReceipts.route2900 19),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2920 EarlyJoinBridgePairReceipts.check2920 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2921 EarlyJoinBridgePairReceipts.check2921 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2922 EarlyJoinBridgePairReceipts.check2922 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2923 EarlyJoinBridgePairReceipts.check2923 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2924 EarlyJoinBridgePairReceipts.check2924 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2925 EarlyJoinBridgePairReceipts.check2925 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2926 EarlyJoinBridgePairReceipts.check2926 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2927 EarlyJoinBridgePairReceipts.check2927 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2928 EarlyJoinBridgePairReceipts.check2928 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2929 EarlyJoinBridgePairReceipts.check2929 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2930 EarlyJoinBridgePairReceipts.check2930 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2931 EarlyJoinBridgePairReceipts.check2931 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2932 EarlyJoinBridgePairReceipts.check2932 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2933 EarlyJoinBridgePairReceipts.check2933 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2934 EarlyJoinBridgePairReceipts.check2934 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2935 EarlyJoinBridgePairReceipts.check2935 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2936 EarlyJoinBridgePairReceipts.check2936 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2937 EarlyJoinBridgePairReceipts.check2937 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2938 EarlyJoinBridgePairReceipts.check2938 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2939 EarlyJoinBridgePairReceipts.check2939 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2940 EarlyJoinBridgePairReceipts.check2940 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2941 EarlyJoinBridgePairReceipts.check2941 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2942 EarlyJoinBridgePairReceipts.check2942 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2943 EarlyJoinBridgePairReceipts.check2943 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2944 EarlyJoinBridgePairReceipts.check2944 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2945 EarlyJoinBridgePairReceipts.check2945 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2946 EarlyJoinBridgePairReceipts.check2946 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2947 EarlyJoinBridgePairReceipts.check2947 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2948 EarlyJoinBridgePairReceipts.check2948 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2949 EarlyJoinBridgePairReceipts.check2949 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2950 EarlyJoinBridgePairReceipts.check2950 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2951 EarlyJoinBridgePairReceipts.check2951 (none),
    EarlyJoinBridgePairLeaves.excluded EarlyJoinBridgePairReceipts.cell2952 EarlyJoinBridgePairReceipts.check2952 (none),
    trivial⟩)
theorem case132: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,57,some 57⟩:=EarlyJoinBridgePairRoute.start _ allAxes341
private def leaf342 := (EarlyJoinBridgePairReceipts.route2880 13)
private def leaf343 := (EarlyJoinBridgePairReceipts.route2880 14)
private def weight344 := EarlyJoinBridgePairRoute.weight 283480 leaf342 leaf343
theorem case133: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,58,some 58⟩:=EarlyJoinBridgePairRoute.start _ weight344
private def leaf345 := (EarlyJoinBridgePairReceipts.route2880 12)
theorem case134: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,59,some 60⟩:=EarlyJoinBridgePairRoute.start _ leaf345
private def leaf346 := (EarlyJoinBridgePairReceipts.route2880 11)
theorem case135: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,61,some 64⟩:=EarlyJoinBridgePairRoute.start _ leaf346
private def leaf347 := (EarlyJoinBridgePairReceipts.route3380 8)
theorem case136: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,4,some 8⟩:=EarlyJoinBridgePairRoute.start _ leaf347
private def leaf348 := (EarlyJoinBridgePairReceipts.route3380 7)
theorem case137: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinBridgePairRoute.start _ leaf348
private def leaf349 := (EarlyJoinBridgePairReceipts.route3380 6)
theorem case138: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,13,some 13⟩:=EarlyJoinBridgePairRoute.start _ leaf349
private theorem allAxes379:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨50,50,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6640 6),
    (EarlyJoinBridgePairReceipts.route6640 7),
    (EarlyJoinBridgePairReceipts.route6640 8),
    (EarlyJoinBridgePairReceipts.route6640 9),
    (EarlyJoinBridgePairReceipts.route6640 10),
    (EarlyJoinBridgePairReceipts.route6640 11),
    (EarlyJoinBridgePairReceipts.route6640 12),
    (EarlyJoinBridgePairReceipts.route6640 13),
    (EarlyJoinBridgePairReceipts.route6640 14),
    (EarlyJoinBridgePairReceipts.route6640 15),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6660 EarlyJoinBridgePairReceipts.check6660 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6661 EarlyJoinBridgePairReceipts.check6661 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6662 EarlyJoinBridgePairReceipts.check6662 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6663 EarlyJoinBridgePairReceipts.check6663 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6664 EarlyJoinBridgePairReceipts.check6664 (by decide) (none),
    trivial⟩)
private theorem allAxes409:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨51,51,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6665 0),
    (EarlyJoinBridgePairReceipts.route6665 1),
    (EarlyJoinBridgePairReceipts.route6665 2),
    (EarlyJoinBridgePairReceipts.route6665 3),
    (EarlyJoinBridgePairReceipts.route6665 4),
    (EarlyJoinBridgePairReceipts.route6665 5),
    (EarlyJoinBridgePairReceipts.route6665 6),
    (EarlyJoinBridgePairReceipts.route6665 7),
    (EarlyJoinBridgePairReceipts.route6665 8),
    (EarlyJoinBridgePairReceipts.route6665 9),
    (EarlyJoinBridgePairReceipts.route6665 10),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6676 EarlyJoinBridgePairReceipts.check6676 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6677 EarlyJoinBridgePairReceipts.check6677 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6678 EarlyJoinBridgePairReceipts.check6678 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6679 EarlyJoinBridgePairReceipts.check6679 (by decide) (none),
    trivial⟩)
private theorem allAxes439:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨52,52,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6680 0),
    (EarlyJoinBridgePairReceipts.route6680 1),
    (EarlyJoinBridgePairReceipts.route6680 2),
    (EarlyJoinBridgePairReceipts.route6680 3),
    (EarlyJoinBridgePairReceipts.route6680 4),
    (EarlyJoinBridgePairReceipts.route6680 5),
    (EarlyJoinBridgePairReceipts.route6680 6),
    (EarlyJoinBridgePairReceipts.route6680 7),
    (EarlyJoinBridgePairReceipts.route6680 8),
    (EarlyJoinBridgePairReceipts.route6680 9),
    (EarlyJoinBridgePairReceipts.route6680 10),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6691 EarlyJoinBridgePairReceipts.check6691 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6692 EarlyJoinBridgePairReceipts.check6692 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6693 EarlyJoinBridgePairReceipts.check6693 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6694 EarlyJoinBridgePairReceipts.check6694 (by decide) (none),
    trivial⟩)
private theorem allAxes469:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨53,53,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6680 11),
    (EarlyJoinBridgePairReceipts.route6680 12),
    (EarlyJoinBridgePairReceipts.route6680 13),
    (EarlyJoinBridgePairReceipts.route6680 14),
    (EarlyJoinBridgePairReceipts.route6680 15),
    (EarlyJoinBridgePairReceipts.route6700 0),
    (EarlyJoinBridgePairReceipts.route6700 1),
    (EarlyJoinBridgePairReceipts.route6700 2),
    (EarlyJoinBridgePairReceipts.route6700 3),
    (EarlyJoinBridgePairReceipts.route6700 4),
    (EarlyJoinBridgePairReceipts.route6700 5),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6706 EarlyJoinBridgePairReceipts.check6706 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6707 EarlyJoinBridgePairReceipts.check6707 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6708 EarlyJoinBridgePairReceipts.check6708 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6709 EarlyJoinBridgePairReceipts.check6709 (by decide) (none),
    trivial⟩)
private theorem allAxes499:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨54,54,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6700 6),
    (EarlyJoinBridgePairReceipts.route6700 7),
    (EarlyJoinBridgePairReceipts.route6700 8),
    (EarlyJoinBridgePairReceipts.route6700 9),
    (EarlyJoinBridgePairReceipts.route6700 10),
    (EarlyJoinBridgePairReceipts.route6700 11),
    (EarlyJoinBridgePairReceipts.route6700 12),
    (EarlyJoinBridgePairReceipts.route6700 13),
    (EarlyJoinBridgePairReceipts.route6700 14),
    (EarlyJoinBridgePairReceipts.route6700 15),
    (EarlyJoinBridgePairReceipts.route6720 0),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6721 EarlyJoinBridgePairReceipts.check6721 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6722 EarlyJoinBridgePairReceipts.check6722 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6723 EarlyJoinBridgePairReceipts.check6723 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6724 EarlyJoinBridgePairReceipts.check6724 (by decide) (none),
    trivial⟩)
private theorem allAxes529:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨55,55,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6720 1),
    (EarlyJoinBridgePairReceipts.route6720 2),
    (EarlyJoinBridgePairReceipts.route6720 3),
    (EarlyJoinBridgePairReceipts.route6720 4),
    (EarlyJoinBridgePairReceipts.route6720 5),
    (EarlyJoinBridgePairReceipts.route6720 6),
    (EarlyJoinBridgePairReceipts.route6720 7),
    (EarlyJoinBridgePairReceipts.route6720 8),
    (EarlyJoinBridgePairReceipts.route6720 9),
    (EarlyJoinBridgePairReceipts.route6720 10),
    (EarlyJoinBridgePairReceipts.route6720 11),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6736 EarlyJoinBridgePairReceipts.check6736 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6737 EarlyJoinBridgePairReceipts.check6737 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6738 EarlyJoinBridgePairReceipts.check6738 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6739 EarlyJoinBridgePairReceipts.check6739 (by decide) (none),
    trivial⟩)
private theorem allAxes559:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨56,56,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6740 0),
    (EarlyJoinBridgePairReceipts.route6740 1),
    (EarlyJoinBridgePairReceipts.route6740 2),
    (EarlyJoinBridgePairReceipts.route6740 3),
    (EarlyJoinBridgePairReceipts.route6740 4),
    (EarlyJoinBridgePairReceipts.route6740 5),
    (EarlyJoinBridgePairReceipts.route6740 6),
    (EarlyJoinBridgePairReceipts.route6740 7),
    (EarlyJoinBridgePairReceipts.route6740 8),
    (EarlyJoinBridgePairReceipts.route6740 9),
    (EarlyJoinBridgePairReceipts.route6740 10),
    (EarlyJoinBridgePairReceipts.route6740 11),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6752 EarlyJoinBridgePairReceipts.check6752 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6753 EarlyJoinBridgePairReceipts.check6753 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6754 EarlyJoinBridgePairReceipts.check6754 (by decide) (none),
    trivial⟩)
private theorem allAxes589:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨57,57,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6740 12),
    (EarlyJoinBridgePairReceipts.route6740 13),
    (EarlyJoinBridgePairReceipts.route6740 14),
    (EarlyJoinBridgePairReceipts.route6740 15),
    (EarlyJoinBridgePairReceipts.route6740 16),
    (EarlyJoinBridgePairReceipts.route6760 0),
    (EarlyJoinBridgePairReceipts.route6760 1),
    (EarlyJoinBridgePairReceipts.route6760 2),
    (EarlyJoinBridgePairReceipts.route6760 3),
    (EarlyJoinBridgePairReceipts.route6760 4),
    (EarlyJoinBridgePairReceipts.route6760 5),
    (EarlyJoinBridgePairReceipts.route6760 6),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6767 EarlyJoinBridgePairReceipts.check6767 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6768 EarlyJoinBridgePairReceipts.check6768 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6769 EarlyJoinBridgePairReceipts.check6769 (by decide) (none),
    trivial⟩)
private theorem allAxes619:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨58,58,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6760 7),
    (EarlyJoinBridgePairReceipts.route6760 8),
    (EarlyJoinBridgePairReceipts.route6760 9),
    (EarlyJoinBridgePairReceipts.route6760 10),
    (EarlyJoinBridgePairReceipts.route6760 11),
    (EarlyJoinBridgePairReceipts.route6760 12),
    (EarlyJoinBridgePairReceipts.route6760 13),
    (EarlyJoinBridgePairReceipts.route6760 14),
    (EarlyJoinBridgePairReceipts.route6760 15),
    (EarlyJoinBridgePairReceipts.route6760 16),
    (EarlyJoinBridgePairReceipts.route6780 0),
    (EarlyJoinBridgePairReceipts.route6780 1),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6782 EarlyJoinBridgePairReceipts.check6782 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6783 EarlyJoinBridgePairReceipts.check6783 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6784 EarlyJoinBridgePairReceipts.check6784 (by decide) (none),
    trivial⟩)
private theorem allAxes649:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨59,59,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6780 2),
    (EarlyJoinBridgePairReceipts.route6780 3),
    (EarlyJoinBridgePairReceipts.route6780 4),
    (EarlyJoinBridgePairReceipts.route6780 5),
    (EarlyJoinBridgePairReceipts.route6780 6),
    (EarlyJoinBridgePairReceipts.route6780 7),
    (EarlyJoinBridgePairReceipts.route6780 8),
    (EarlyJoinBridgePairReceipts.route6780 9),
    (EarlyJoinBridgePairReceipts.route6780 10),
    (EarlyJoinBridgePairReceipts.route6780 11),
    (EarlyJoinBridgePairReceipts.route6780 12),
    (EarlyJoinBridgePairReceipts.route6780 13),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6797 EarlyJoinBridgePairReceipts.check6797 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6798 EarlyJoinBridgePairReceipts.check6798 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6799 EarlyJoinBridgePairReceipts.check6799 (by decide) (none),
    trivial⟩)
private theorem allAxes679:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨60,60,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6800 0),
    (EarlyJoinBridgePairReceipts.route6800 1),
    (EarlyJoinBridgePairReceipts.route6800 2),
    (EarlyJoinBridgePairReceipts.route6800 3),
    (EarlyJoinBridgePairReceipts.route6800 4),
    (EarlyJoinBridgePairReceipts.route6800 5),
    (EarlyJoinBridgePairReceipts.route6800 6),
    (EarlyJoinBridgePairReceipts.route6800 7),
    (EarlyJoinBridgePairReceipts.route6800 8),
    (EarlyJoinBridgePairReceipts.route6800 9),
    (EarlyJoinBridgePairReceipts.route6800 10),
    (EarlyJoinBridgePairReceipts.route6800 11),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6812 EarlyJoinBridgePairReceipts.check6812 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6813 EarlyJoinBridgePairReceipts.check6813 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6814 EarlyJoinBridgePairReceipts.check6814 (by decide) (none),
    trivial⟩)
private theorem allAxes709:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨61,61,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6800 12),
    (EarlyJoinBridgePairReceipts.route6800 13),
    (EarlyJoinBridgePairReceipts.route6800 14),
    (EarlyJoinBridgePairReceipts.route6800 15),
    (EarlyJoinBridgePairReceipts.route6800 16),
    (EarlyJoinBridgePairReceipts.route6820 0),
    (EarlyJoinBridgePairReceipts.route6820 1),
    (EarlyJoinBridgePairReceipts.route6820 2),
    (EarlyJoinBridgePairReceipts.route6820 3),
    (EarlyJoinBridgePairReceipts.route6820 4),
    (EarlyJoinBridgePairReceipts.route6820 5),
    (EarlyJoinBridgePairReceipts.route6820 6),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6827 EarlyJoinBridgePairReceipts.check6827 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6828 EarlyJoinBridgePairReceipts.check6828 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6829 EarlyJoinBridgePairReceipts.check6829 (by decide) (none),
    trivial⟩)
private theorem allAxes739:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨62,62,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6820 7),
    (EarlyJoinBridgePairReceipts.route6820 8),
    (EarlyJoinBridgePairReceipts.route6820 9),
    (EarlyJoinBridgePairReceipts.route6820 10),
    (EarlyJoinBridgePairReceipts.route6820 11),
    (EarlyJoinBridgePairReceipts.route6820 12),
    (EarlyJoinBridgePairReceipts.route6820 13),
    (EarlyJoinBridgePairReceipts.route6820 14),
    (EarlyJoinBridgePairReceipts.route6820 15),
    (EarlyJoinBridgePairReceipts.route6820 16),
    (EarlyJoinBridgePairReceipts.route6840 0),
    (EarlyJoinBridgePairReceipts.route6840 1),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6842 EarlyJoinBridgePairReceipts.check6842 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6843 EarlyJoinBridgePairReceipts.check6843 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6844 EarlyJoinBridgePairReceipts.check6844 (by decide) (none),
    trivial⟩)
private theorem allAxes769:EarlyJoinBridgePairRoute.Done (2:Fin 18) ⟨⟨63,63,10,3,14,some 14⟩,0,none,385916,none⟩:=
  EarlyJoinBridgePairRoute.axes_of_total (EarlyJoinBridgePairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinBridgePairReceipts.route6840 2),
    (EarlyJoinBridgePairReceipts.route6840 3),
    (EarlyJoinBridgePairReceipts.route6840 4),
    (EarlyJoinBridgePairReceipts.route6840 5),
    (EarlyJoinBridgePairReceipts.route6840 6),
    (EarlyJoinBridgePairReceipts.route6840 7),
    (EarlyJoinBridgePairReceipts.route6840 8),
    (EarlyJoinBridgePairReceipts.route6840 9),
    (EarlyJoinBridgePairReceipts.route6840 10),
    (EarlyJoinBridgePairReceipts.route6840 11),
    (EarlyJoinBridgePairReceipts.route6840 12),
    (EarlyJoinBridgePairReceipts.route6840 13),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6857 EarlyJoinBridgePairReceipts.check6857 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6858 EarlyJoinBridgePairReceipts.check6858 (by decide) (none),
    EarlyJoinBridgePairLeaves.three EarlyJoinBridgePairReceipts.cell6859 EarlyJoinBridgePairReceipts.check6859 (by decide) (none),
    trivial⟩)
private def grade770 := EarlyJoinBridgePairRoute.grade 62 allAxes739 allAxes769
private def grade771 := EarlyJoinBridgePairRoute.grade 61 allAxes709 grade770
private def grade772 := EarlyJoinBridgePairRoute.grade 60 allAxes679 grade771
private def grade773 := EarlyJoinBridgePairRoute.grade 59 allAxes649 grade772
private def grade774 := EarlyJoinBridgePairRoute.grade 58 allAxes619 grade773
private def grade775 := EarlyJoinBridgePairRoute.grade 57 allAxes589 grade774
private def grade776 := EarlyJoinBridgePairRoute.grade 56 allAxes559 grade775
private def grade777 := EarlyJoinBridgePairRoute.grade 55 allAxes529 grade776
private def grade778 := EarlyJoinBridgePairRoute.grade 54 allAxes499 grade777
private def grade779 := EarlyJoinBridgePairRoute.grade 53 allAxes469 grade778
private def grade780 := EarlyJoinBridgePairRoute.grade 52 allAxes439 grade779
private def grade781 := EarlyJoinBridgePairRoute.grade 51 allAxes409 grade780
private def grade782 := EarlyJoinBridgePairRoute.grade 50 allAxes379 grade781
theorem case139: EarlyJoinBridgeNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,14,some 14⟩:=EarlyJoinBridgePairRoute.start _ grade782
end Research6969.EarlyJoinBridgeHardFit3At130
end Z6969Source2817

-- Source: Research6969.PairReceipts162
section Z6969Source2818
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3240 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,25,some 25,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test924],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,24,some 24,0,none,385916,[EarlyJoinBridgeMeasuredChoices.test910],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩]
private theorem paid3240 : EarlyJoinBridgeStockPairs.checked rows3240 = true := by decide +kernel
theorem route3240 (i : Fin 20) : (rows3240.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3240 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2818

-- Source: Research6969.PairReceipts163
section Z6969Source2819
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3260 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,23,some 23,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩]
private theorem paid3260 : EarlyJoinBridgeStockPairs.checked rows3260 = true := by decide +kernel
theorem route3260 (i : Fin 20) : (rows3260.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3260 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2819

-- Source: Research6969.PairReceipts164
section Z6969Source2820
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3280 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,23,some 23,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test896],[EarlyJoinBridgeAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩]
private theorem paid3280 : EarlyJoinBridgeStockPairs.checked rows3280 = true := by decide +kernel
theorem route3280 (i : Fin 20) : (rows3280.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3280 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2820

-- Source: Research6969.PairReceipts165
section Z6969Source2821
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3300 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,22,some 22,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test882],[EarlyJoinBridgeAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩]
private theorem paid3300 : EarlyJoinBridgeStockPairs.checked rows3300 = true := by decide +kernel
theorem route3300 (i : Fin 20) : (rows3300.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3300 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2821

-- Source: Research6969.PairReceipts166
section Z6969Source2822
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3320 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,21,some 21,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,21,some 21,385916,[EarlyJoinBridgeMeasuredChoices.test869],[EarlyJoinBridgeAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩]
private theorem paid3320 : EarlyJoinBridgeStockPairs.checked rows3320 = true := by decide +kernel
theorem route3320 (i : Fin 20) : (rows3320.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3320 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2822

-- Source: Research6969.PairReceipts167
section Z6969Source2823
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3340 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,20,some 20,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,20,some 20,385916,[EarlyJoinBridgeMeasuredChoices.test856],[EarlyJoinBridgeAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩]
private theorem paid3340 : EarlyJoinBridgeStockPairs.checked rows3340 = true := by decide +kernel
theorem route3340 (i : Fin 20) : (rows3340.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3340 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2823

-- Source: Research6969.PairReceipts168
section Z6969Source2824
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3360 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,63,10,3,19,some 19,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,18,some 18,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,19,some 19,385916,[EarlyJoinBridgeMeasuredChoices.test843],[EarlyJoinBridgeAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test831],[EarlyJoinBridgeAxisChoices.test1833]⟩,2,separateIntersection⟩]
private theorem paid3360 : EarlyJoinBridgeStockPairs.checked rows3360 = true := by decide +kernel
theorem route3360 (i : Fin 20) : (rows3360.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid3360 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2824

-- Source: Research6969.PairReceipts296
section Z6969Source2825
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5920:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,22,some 22,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1843]⟩
theorem check5920:EarlyJoinBridgeThreeRule.check cell5920 (2:Fin 18)=true:=by decide +kernel
def cell5921:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,23,some 23,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1844]⟩
theorem check5921:EarlyJoinBridgeThreeRule.check cell5921 (2:Fin 18)=true:=by decide +kernel
def cell5922:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,24,some 24,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845]⟩
theorem check5922:EarlyJoinBridgeThreeRule.check cell5922 (2:Fin 18)=true:=by decide +kernel
def cell5923:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,25,some 25,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1845,EarlyJoinBridgeAxisChoices.test1846]⟩
theorem check5923:EarlyJoinBridgeThreeRule.check cell5923 (2:Fin 18)=true:=by decide +kernel
def cell5924:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,26,some 26,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1847]⟩
theorem check5924:EarlyJoinBridgeThreeRule.check cell5924 (2:Fin 18)=true:=by decide +kernel
def cell5925:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,27,some 27,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848]⟩
theorem check5925:EarlyJoinBridgeThreeRule.check cell5925 (2:Fin 18)=true:=by decide +kernel
def cell5926:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,28,some 28,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5926:EarlyJoinBridgeThreeRule.check cell5926 (2:Fin 18)=true:=by decide +kernel
def cell5927:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,29,some 29,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1849]⟩
theorem check5927:EarlyJoinBridgeThreeRule.check cell5927 (2:Fin 18)=true:=by decide +kernel
def cell5928:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,30,some 30,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1848,EarlyJoinBridgeAxisChoices.test1851]⟩
theorem check5928:EarlyJoinBridgeThreeRule.check cell5928 (2:Fin 18)=true:=by decide +kernel
def cell5929:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,31,some 31,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1852]⟩
theorem check5929:EarlyJoinBridgeThreeRule.check cell5929 (2:Fin 18)=true:=by decide +kernel
def cell5930:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,32,some 32,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1853]⟩
theorem check5930:EarlyJoinBridgeThreeRule.check cell5930 (2:Fin 18)=true:=by decide +kernel
def cell5931:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,33,some 33,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854]⟩
theorem check5931:EarlyJoinBridgeThreeRule.check cell5931 (2:Fin 18)=true:=by decide +kernel
def cell5932:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,34,some 34,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1855]⟩
theorem check5932:EarlyJoinBridgeThreeRule.check cell5932 (2:Fin 18)=true:=by decide +kernel
def cell5933:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,35,some 35,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1856]⟩
theorem check5933:EarlyJoinBridgeThreeRule.check cell5933 (2:Fin 18)=true:=by decide +kernel
def cell5934:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,36,some 36,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1854,EarlyJoinBridgeAxisChoices.test1857]⟩
theorem check5934:EarlyJoinBridgeThreeRule.check cell5934 (2:Fin 18)=true:=by decide +kernel
def cell5935:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,37,some 37,37,some 37,385916,[EarlyJoinBridgeMeasuredChoices.test1079],[EarlyJoinBridgeAxisChoices.test1857,EarlyJoinBridgeAxisChoices.test1858]⟩
theorem check5935:EarlyJoinBridgeThreeRule.check cell5935 (2:Fin 18)=true:=by decide +kernel
private def rows5936 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,50,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid5936 : EarlyJoinBridgeStockPairs.checked rows5936 = true := by decide +kernel
theorem route5936 (i : Fin 4) : (rows5936.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5936 i

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2825

-- Source: Research6969.PairReceipts297
section Z6969Source2826
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5940 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨50,50,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid5940 : EarlyJoinBridgeStockPairs.checked rows5940 = true := by decide +kernel
theorem route5940 (i : Fin 12) : (rows5940.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5940 i

def cell5946:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩
theorem check5946:EarlyJoinBridgeThreeRule.check cell5946 (2:Fin 18)=true:=by decide +kernel
def cell5947:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5947:EarlyJoinBridgeThreeRule.check cell5947 (2:Fin 18)=true:=by decide +kernel
def cell5948:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5948:EarlyJoinBridgeThreeRule.check cell5948 (2:Fin 18)=true:=by decide +kernel
def cell5949:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5949:EarlyJoinBridgeThreeRule.check cell5949 (2:Fin 18)=true:=by decide +kernel
def cell5950:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5950:EarlyJoinBridgeThreeRule.check cell5950 (2:Fin 18)=true:=by decide +kernel
def cell5951:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5951:EarlyJoinBridgeThreeRule.check cell5951 (2:Fin 18)=true:=by decide +kernel
def cell5952:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5952:EarlyJoinBridgeThreeRule.check cell5952 (2:Fin 18)=true:=by decide +kernel
def cell5953:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5953:EarlyJoinBridgeThreeRule.check cell5953 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2826

-- Source: Research6969.PairReceipts298
section Z6969Source2827
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5960 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨51,51,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid5960 : EarlyJoinBridgeStockPairs.checked rows5960 = true := by decide +kernel
theorem route5960 (i : Fin 13) : (rows5960.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5960 i

def cell5965:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5965:EarlyJoinBridgeThreeRule.check cell5965 (2:Fin 18)=true:=by decide +kernel
def cell5966:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5966:EarlyJoinBridgeThreeRule.check cell5966 (2:Fin 18)=true:=by decide +kernel
def cell5967:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5967:EarlyJoinBridgeThreeRule.check cell5967 (2:Fin 18)=true:=by decide +kernel
def cell5968:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5968:EarlyJoinBridgeThreeRule.check cell5968 (2:Fin 18)=true:=by decide +kernel
def cell5969:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5969:EarlyJoinBridgeThreeRule.check cell5969 (2:Fin 18)=true:=by decide +kernel
def cell5970:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5970:EarlyJoinBridgeThreeRule.check cell5970 (2:Fin 18)=true:=by decide +kernel
def cell5971:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5971:EarlyJoinBridgeThreeRule.check cell5971 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2827

-- Source: Research6969.PairReceipts299
section Z6969Source2828
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5980 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨52,52,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid5980 : EarlyJoinBridgeStockPairs.checked rows5980 = true := by decide +kernel
theorem route5980 (i : Fin 13) : (rows5980.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid5980 i

def cell5983:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check5983:EarlyJoinBridgeThreeRule.check cell5983 (2:Fin 18)=true:=by decide +kernel
def cell5984:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check5984:EarlyJoinBridgeThreeRule.check cell5984 (2:Fin 18)=true:=by decide +kernel
def cell5985:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check5985:EarlyJoinBridgeThreeRule.check cell5985 (2:Fin 18)=true:=by decide +kernel
def cell5986:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check5986:EarlyJoinBridgeThreeRule.check cell5986 (2:Fin 18)=true:=by decide +kernel
def cell5987:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check5987:EarlyJoinBridgeThreeRule.check cell5987 (2:Fin 18)=true:=by decide +kernel
def cell5988:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check5988:EarlyJoinBridgeThreeRule.check cell5988 (2:Fin 18)=true:=by decide +kernel
def cell5989:EarlyJoinBridgePairCell.Row:=⟨52,52,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check5989:EarlyJoinBridgeThreeRule.check cell5989 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2828

-- Source: Research6969.PairReceipts300
section Z6969Source2829
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6000 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨53,53,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6000 : EarlyJoinBridgeStockPairs.checked rows6000 = true := by decide +kernel
theorem route6000 (i : Fin 12) : (rows6000.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6000 i
def cell6001:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6001:EarlyJoinBridgeThreeRule.check cell6001 (2:Fin 18)=true:=by decide +kernel
def cell6002:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6002:EarlyJoinBridgeThreeRule.check cell6002 (2:Fin 18)=true:=by decide +kernel
def cell6003:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6003:EarlyJoinBridgeThreeRule.check cell6003 (2:Fin 18)=true:=by decide +kernel
def cell6004:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6004:EarlyJoinBridgeThreeRule.check cell6004 (2:Fin 18)=true:=by decide +kernel
def cell6005:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6005:EarlyJoinBridgeThreeRule.check cell6005 (2:Fin 18)=true:=by decide +kernel
def cell6006:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6006:EarlyJoinBridgeThreeRule.check cell6006 (2:Fin 18)=true:=by decide +kernel
def cell6007:EarlyJoinBridgePairCell.Row:=⟨53,53,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6007:EarlyJoinBridgeThreeRule.check cell6007 (2:Fin 18)=true:=by decide +kernel

def cell6019:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6019:EarlyJoinBridgeThreeRule.check cell6019 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2829

-- Source: Research6969.PairReceipts301
section Z6969Source2830
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6020:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6020:EarlyJoinBridgeThreeRule.check cell6020 (2:Fin 18)=true:=by decide +kernel
def cell6021:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6021:EarlyJoinBridgeThreeRule.check cell6021 (2:Fin 18)=true:=by decide +kernel
def cell6022:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6022:EarlyJoinBridgeThreeRule.check cell6022 (2:Fin 18)=true:=by decide +kernel
def cell6023:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6023:EarlyJoinBridgeThreeRule.check cell6023 (2:Fin 18)=true:=by decide +kernel
def cell6024:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6024:EarlyJoinBridgeThreeRule.check cell6024 (2:Fin 18)=true:=by decide +kernel
def cell6025:EarlyJoinBridgePairCell.Row:=⟨54,54,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6025:EarlyJoinBridgeThreeRule.check cell6025 (2:Fin 18)=true:=by decide +kernel
private def rows6026 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨55,55,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6026 : EarlyJoinBridgeStockPairs.checked rows6026 = true := by decide +kernel
theorem route6026 (i : Fin 11) : (rows6026.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6026 i

def cell6037:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6037:EarlyJoinBridgeThreeRule.check cell6037 (2:Fin 18)=true:=by decide +kernel
def cell6038:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6038:EarlyJoinBridgeThreeRule.check cell6038 (2:Fin 18)=true:=by decide +kernel
def cell6039:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6039:EarlyJoinBridgeThreeRule.check cell6039 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2830

-- Source: Research6969.PairReceipts302
section Z6969Source2831
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6040:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6040:EarlyJoinBridgeThreeRule.check cell6040 (2:Fin 18)=true:=by decide +kernel
def cell6041:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6041:EarlyJoinBridgeThreeRule.check cell6041 (2:Fin 18)=true:=by decide +kernel
def cell6042:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6042:EarlyJoinBridgeThreeRule.check cell6042 (2:Fin 18)=true:=by decide +kernel
def cell6043:EarlyJoinBridgePairCell.Row:=⟨55,55,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6043:EarlyJoinBridgeThreeRule.check cell6043 (2:Fin 18)=true:=by decide +kernel
private def rows6044 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨56,56,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6044 : EarlyJoinBridgeStockPairs.checked rows6044 = true := by decide +kernel
theorem route6044 (i : Fin 12) : (rows6044.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6044 i

def cell6056:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6056:EarlyJoinBridgeThreeRule.check cell6056 (2:Fin 18)=true:=by decide +kernel
def cell6057:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6057:EarlyJoinBridgeThreeRule.check cell6057 (2:Fin 18)=true:=by decide +kernel
def cell6058:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6058:EarlyJoinBridgeThreeRule.check cell6058 (2:Fin 18)=true:=by decide +kernel
def cell6059:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6059:EarlyJoinBridgeThreeRule.check cell6059 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2831

-- Source: Research6969.PairReceipts303
section Z6969Source2832
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6060:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6060:EarlyJoinBridgeThreeRule.check cell6060 (2:Fin 18)=true:=by decide +kernel
def cell6061:EarlyJoinBridgePairCell.Row:=⟨56,56,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6061:EarlyJoinBridgeThreeRule.check cell6061 (2:Fin 18)=true:=by decide +kernel
private def rows6062 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨57,57,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6062 : EarlyJoinBridgeStockPairs.checked rows6062 = true := by decide +kernel
theorem route6062 (i : Fin 12) : (rows6062.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6062 i

def cell6074:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6074:EarlyJoinBridgeThreeRule.check cell6074 (2:Fin 18)=true:=by decide +kernel
def cell6075:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6075:EarlyJoinBridgeThreeRule.check cell6075 (2:Fin 18)=true:=by decide +kernel
def cell6076:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6076:EarlyJoinBridgeThreeRule.check cell6076 (2:Fin 18)=true:=by decide +kernel
def cell6077:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6077:EarlyJoinBridgeThreeRule.check cell6077 (2:Fin 18)=true:=by decide +kernel
def cell6078:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6078:EarlyJoinBridgeThreeRule.check cell6078 (2:Fin 18)=true:=by decide +kernel
def cell6079:EarlyJoinBridgePairCell.Row:=⟨57,57,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6079:EarlyJoinBridgeThreeRule.check cell6079 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2832

-- Source: Research6969.PairReceipts304
section Z6969Source2833
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6080 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨58,58,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6080 : EarlyJoinBridgeStockPairs.checked rows6080 = true := by decide +kernel
theorem route6080 (i : Fin 14) : (rows6080.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6080 i

def cell6092:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6092:EarlyJoinBridgeThreeRule.check cell6092 (2:Fin 18)=true:=by decide +kernel
def cell6093:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6093:EarlyJoinBridgeThreeRule.check cell6093 (2:Fin 18)=true:=by decide +kernel
def cell6094:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6094:EarlyJoinBridgeThreeRule.check cell6094 (2:Fin 18)=true:=by decide +kernel
def cell6095:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6095:EarlyJoinBridgeThreeRule.check cell6095 (2:Fin 18)=true:=by decide +kernel
def cell6096:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6096:EarlyJoinBridgeThreeRule.check cell6096 (2:Fin 18)=true:=by decide +kernel
def cell6097:EarlyJoinBridgePairCell.Row:=⟨58,58,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6097:EarlyJoinBridgeThreeRule.check cell6097 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2833

-- Source: Research6969.PairReceipts305
section Z6969Source2834
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6100 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨59,59,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid6100 : EarlyJoinBridgeStockPairs.checked rows6100 = true := by decide +kernel
theorem route6100 (i : Fin 14) : (rows6100.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6100 i

def cell6110:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6110:EarlyJoinBridgeThreeRule.check cell6110 (2:Fin 18)=true:=by decide +kernel
def cell6111:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6111:EarlyJoinBridgeThreeRule.check cell6111 (2:Fin 18)=true:=by decide +kernel
def cell6112:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6112:EarlyJoinBridgeThreeRule.check cell6112 (2:Fin 18)=true:=by decide +kernel
def cell6113:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6113:EarlyJoinBridgeThreeRule.check cell6113 (2:Fin 18)=true:=by decide +kernel
def cell6114:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6114:EarlyJoinBridgeThreeRule.check cell6114 (2:Fin 18)=true:=by decide +kernel
def cell6115:EarlyJoinBridgePairCell.Row:=⟨59,59,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6115:EarlyJoinBridgeThreeRule.check cell6115 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2834

-- Source: Research6969.PairReceipts306
section Z6969Source2835
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6120 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨60,60,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6120 : EarlyJoinBridgeStockPairs.checked rows6120 = true := by decide +kernel
theorem route6120 (i : Fin 14) : (rows6120.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6120 i

def cell6128:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6128:EarlyJoinBridgeThreeRule.check cell6128 (2:Fin 18)=true:=by decide +kernel
def cell6129:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6129:EarlyJoinBridgeThreeRule.check cell6129 (2:Fin 18)=true:=by decide +kernel
def cell6130:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6130:EarlyJoinBridgeThreeRule.check cell6130 (2:Fin 18)=true:=by decide +kernel
def cell6131:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6131:EarlyJoinBridgeThreeRule.check cell6131 (2:Fin 18)=true:=by decide +kernel
def cell6132:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6132:EarlyJoinBridgeThreeRule.check cell6132 (2:Fin 18)=true:=by decide +kernel
def cell6133:EarlyJoinBridgePairCell.Row:=⟨60,60,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6133:EarlyJoinBridgeThreeRule.check cell6133 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2835

-- Source: Research6969.PairReceipts307
section Z6969Source2836
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6140 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨61,61,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid6140 : EarlyJoinBridgeStockPairs.checked rows6140 = true := by decide +kernel
theorem route6140 (i : Fin 14) : (rows6140.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6140 i

def cell6146:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6146:EarlyJoinBridgeThreeRule.check cell6146 (2:Fin 18)=true:=by decide +kernel
def cell6147:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6147:EarlyJoinBridgeThreeRule.check cell6147 (2:Fin 18)=true:=by decide +kernel
def cell6148:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6148:EarlyJoinBridgeThreeRule.check cell6148 (2:Fin 18)=true:=by decide +kernel
def cell6149:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6149:EarlyJoinBridgeThreeRule.check cell6149 (2:Fin 18)=true:=by decide +kernel
def cell6150:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6150:EarlyJoinBridgeThreeRule.check cell6150 (2:Fin 18)=true:=by decide +kernel
def cell6151:EarlyJoinBridgePairCell.Row:=⟨61,61,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6151:EarlyJoinBridgeThreeRule.check cell6151 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2836

-- Source: Research6969.PairReceipts308
section Z6969Source2837
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6160 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨62,62,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6160 : EarlyJoinBridgeStockPairs.checked rows6160 = true := by decide +kernel
theorem route6160 (i : Fin 14) : (rows6160.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6160 i

def cell6164:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6164:EarlyJoinBridgeThreeRule.check cell6164 (2:Fin 18)=true:=by decide +kernel
def cell6165:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6165:EarlyJoinBridgeThreeRule.check cell6165 (2:Fin 18)=true:=by decide +kernel
def cell6166:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6166:EarlyJoinBridgeThreeRule.check cell6166 (2:Fin 18)=true:=by decide +kernel
def cell6167:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6167:EarlyJoinBridgeThreeRule.check cell6167 (2:Fin 18)=true:=by decide +kernel
def cell6168:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6168:EarlyJoinBridgeThreeRule.check cell6168 (2:Fin 18)=true:=by decide +kernel
def cell6169:EarlyJoinBridgePairCell.Row:=⟨62,62,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6169:EarlyJoinBridgeThreeRule.check cell6169 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2837

-- Source: Research6969.PairReceipts309
section Z6969Source2838
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6180 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨63,63,10,3,17,some 17,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6180 : EarlyJoinBridgeStockPairs.checked rows6180 = true := by decide +kernel
theorem route6180 (i : Fin 12) : (rows6180.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6180 i

def cell6182:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,17,some 17,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6182:EarlyJoinBridgeThreeRule.check cell6182 (2:Fin 18)=true:=by decide +kernel
def cell6183:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,17,some 17,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6183:EarlyJoinBridgeThreeRule.check cell6183 (2:Fin 18)=true:=by decide +kernel
def cell6184:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,17,some 17,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6184:EarlyJoinBridgeThreeRule.check cell6184 (2:Fin 18)=true:=by decide +kernel
def cell6185:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,17,some 17,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6185:EarlyJoinBridgeThreeRule.check cell6185 (2:Fin 18)=true:=by decide +kernel
def cell6186:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,17,some 17,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6186:EarlyJoinBridgeThreeRule.check cell6186 (2:Fin 18)=true:=by decide +kernel
def cell6187:EarlyJoinBridgePairCell.Row:=⟨63,63,10,3,17,some 17,17,some 17,385916,[EarlyJoinBridgeMeasuredChoices.test821],[EarlyJoinBridgeAxisChoices.test1838]⟩
theorem check6187:EarlyJoinBridgeThreeRule.check cell6187 (2:Fin 18)=true:=by decide +kernel

def cell6198:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩
theorem check6198:EarlyJoinBridgeThreeRule.check cell6198 (2:Fin 18)=true:=by decide +kernel
def cell6199:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6199:EarlyJoinBridgeThreeRule.check cell6199 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2838

-- Source: Research6969.PairReceipts310
section Z6969Source2839
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairReceipts
open EarlyJoinBridgeStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6200:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6200:EarlyJoinBridgeThreeRule.check cell6200 (2:Fin 18)=true:=by decide +kernel
def cell6201:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6201:EarlyJoinBridgeThreeRule.check cell6201 (2:Fin 18)=true:=by decide +kernel
def cell6202:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6202:EarlyJoinBridgeThreeRule.check cell6202 (2:Fin 18)=true:=by decide +kernel
def cell6203:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,16,some 16,15,some 15,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1836]⟩
theorem check6203:EarlyJoinBridgeThreeRule.check cell6203 (2:Fin 18)=true:=by decide +kernel
def cell6204:EarlyJoinBridgePairCell.Row:=⟨50,50,10,3,16,some 16,16,some 16,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1837]⟩
theorem check6204:EarlyJoinBridgeThreeRule.check cell6204 (2:Fin 18)=true:=by decide +kernel
private def rows6205 : List EarlyJoinBridgeStockPairs.Receipt := [
  ⟨⟨51,51,10,3,16,some 16,0,some 0,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,1,some 1,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,2,some 2,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,3,some 3,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,4,some 4,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,5,some 5,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,6,some 6,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,7,some 7,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,8,some 8,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,9,some 9,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,10,some 10,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6205 : EarlyJoinBridgeStockPairs.checked rows6205 = true := by decide +kernel
theorem route6205 (i : Fin 11) : (rows6205.get i).Done :=
  EarlyJoinBridgeStockPairs.doneAt paid6205 i

def cell6216:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,16,some 16,11,some 11,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1832]⟩
theorem check6216:EarlyJoinBridgeThreeRule.check cell6216 (2:Fin 18)=true:=by decide +kernel
def cell6217:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,16,some 16,12,some 12,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1833]⟩
theorem check6217:EarlyJoinBridgeThreeRule.check cell6217 (2:Fin 18)=true:=by decide +kernel
def cell6218:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,16,some 16,13,some 13,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1834]⟩
theorem check6218:EarlyJoinBridgeThreeRule.check cell6218 (2:Fin 18)=true:=by decide +kernel
def cell6219:EarlyJoinBridgePairCell.Row:=⟨51,51,10,3,16,some 16,14,some 14,385916,[EarlyJoinBridgeMeasuredChoices.test807],[EarlyJoinBridgeAxisChoices.test1835]⟩
theorem check6219:EarlyJoinBridgeThreeRule.check cell6219 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinBridgePairReceipts
end Z6969Source2839
