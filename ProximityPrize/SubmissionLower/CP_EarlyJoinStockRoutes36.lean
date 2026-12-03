import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes35
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts342
section Z6969Source2816
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6840 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨62,62,10,3,14,some 14,10,some 10,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,14,some 14,11,some 11,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,0,some 0,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,1,some 1,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,2,some 2,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,3,some 3,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,4,some 4,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,5,some 5,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,6,some 6,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,7,some 7,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,8,some 8,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,9,some 9,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,10,some 10,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,14,some 14,11,some 11,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6840 : EarlyJoinStockPairs.checked rows6840 = true := by decide +kernel
theorem route6840 (i : Fin 14) : (rows6840.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6840 i

def cell6842:EarlyJoinPairCell.Row:=⟨62,62,10,3,14,some 14,12,some 12,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1833]⟩
theorem check6842:EarlyJoinThreeRule.check cell6842 (2:Fin 18)=true:=by decide +kernel
def cell6843:EarlyJoinPairCell.Row:=⟨62,62,10,3,14,some 14,13,some 13,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1834]⟩
theorem check6843:EarlyJoinThreeRule.check cell6843 (2:Fin 18)=true:=by decide +kernel
def cell6844:EarlyJoinPairCell.Row:=⟨62,62,10,3,14,some 14,14,some 14,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1835]⟩
theorem check6844:EarlyJoinThreeRule.check cell6844 (2:Fin 18)=true:=by decide +kernel

def cell6857:EarlyJoinPairCell.Row:=⟨63,63,10,3,14,some 14,12,some 12,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1833]⟩
theorem check6857:EarlyJoinThreeRule.check cell6857 (2:Fin 18)=true:=by decide +kernel
def cell6858:EarlyJoinPairCell.Row:=⟨63,63,10,3,14,some 14,13,some 13,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1834]⟩
theorem check6858:EarlyJoinThreeRule.check cell6858 (2:Fin 18)=true:=by decide +kernel
def cell6859:EarlyJoinPairCell.Row:=⟨63,63,10,3,14,some 14,14,some 14,385979,[EarlyJoinMeasuredChoices.test785],[EarlyJoinAxisChoices.test1835]⟩
theorem check6859:EarlyJoinThreeRule.check cell6859 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2816

-- Source: Research6969.EarlyJoinHardFit3At130
section Z6969Source2817
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit3At130
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes111:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨50,63,10,2,55,some 55⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 55 ⟨
    (EarlyJoinPairReceipts.route3010 0),
    (EarlyJoinPairReceipts.route3010 1),
    (EarlyJoinPairReceipts.route3010 2),
    (EarlyJoinPairReceipts.route3010 3),
    (EarlyJoinPairReceipts.route3010 4),
    (EarlyJoinPairReceipts.route3010 5),
    (EarlyJoinPairReceipts.route3010 6),
    (EarlyJoinPairReceipts.route3010 7),
    (EarlyJoinPairReceipts.route3010 8),
    (EarlyJoinPairReceipts.route3010 9),
    (EarlyJoinPairReceipts.route3020 0),
    (EarlyJoinPairReceipts.route3020 1),
    (EarlyJoinPairReceipts.route3020 2),
    (EarlyJoinPairReceipts.route3020 3),
    (EarlyJoinPairReceipts.route3020 4),
    (EarlyJoinPairReceipts.route3020 5),
    (EarlyJoinPairReceipts.route3020 6),
    (EarlyJoinPairReceipts.route3020 7),
    (EarlyJoinPairReceipts.route3020 8),
    (EarlyJoinPairReceipts.route3020 9),
    (EarlyJoinPairReceipts.route3020 10),
    (EarlyJoinPairReceipts.route3020 11),
    (EarlyJoinPairReceipts.route3020 12),
    (EarlyJoinPairReceipts.route3020 13),
    (EarlyJoinPairReceipts.route3020 14),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3035 EarlyJoinPairReceipts.check3035 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3036 EarlyJoinPairReceipts.check3036 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3037 EarlyJoinPairReceipts.check3037 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3038 EarlyJoinPairReceipts.check3038 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3039 EarlyJoinPairReceipts.check3039 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3040 EarlyJoinPairReceipts.check3040 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3041 EarlyJoinPairReceipts.check3041 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3042 EarlyJoinPairReceipts.check3042 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3043 EarlyJoinPairReceipts.check3043 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3044 EarlyJoinPairReceipts.check3044 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3045 EarlyJoinPairReceipts.check3045 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3046 EarlyJoinPairReceipts.check3046 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3047 EarlyJoinPairReceipts.check3047 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3048 EarlyJoinPairReceipts.check3048 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3049 EarlyJoinPairReceipts.check3049 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3050 EarlyJoinPairReceipts.check3050 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3051 EarlyJoinPairReceipts.check3051 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3052 EarlyJoinPairReceipts.check3052 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3053 EarlyJoinPairReceipts.check3053 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3054 EarlyJoinPairReceipts.check3054 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3055 EarlyJoinPairReceipts.check3055 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3056 EarlyJoinPairReceipts.check3056 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3057 EarlyJoinPairReceipts.check3057 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3058 EarlyJoinPairReceipts.check3058 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3059 EarlyJoinPairReceipts.check3059 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3060 EarlyJoinPairReceipts.check3060 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3061 EarlyJoinPairReceipts.check3061 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3062 EarlyJoinPairReceipts.check3062 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3063 EarlyJoinPairReceipts.check3063 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3064 EarlyJoinPairReceipts.check3064 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3065 EarlyJoinPairReceipts.check3065 (none),
    trivial⟩)
theorem case130: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,55,some 55⟩:=EarlyJoinPairRoute.start _ allAxes111
private theorem allAxes225:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨50,63,10,2,56,some 56⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 56 ⟨
    (EarlyJoinPairReceipts.route2953 0),
    (EarlyJoinPairReceipts.route2953 1),
    (EarlyJoinPairReceipts.route2953 2),
    (EarlyJoinPairReceipts.route2953 3),
    (EarlyJoinPairReceipts.route2953 4),
    (EarlyJoinPairReceipts.route2953 5),
    (EarlyJoinPairReceipts.route2953 6),
    (EarlyJoinPairReceipts.route2960 0),
    (EarlyJoinPairReceipts.route2960 1),
    (EarlyJoinPairReceipts.route2960 2),
    (EarlyJoinPairReceipts.route2960 3),
    (EarlyJoinPairReceipts.route2960 4),
    (EarlyJoinPairReceipts.route2960 5),
    (EarlyJoinPairReceipts.route2960 6),
    (EarlyJoinPairReceipts.route2960 7),
    (EarlyJoinPairReceipts.route2960 8),
    (EarlyJoinPairReceipts.route2960 9),
    (EarlyJoinPairReceipts.route2960 10),
    (EarlyJoinPairReceipts.route2960 11),
    (EarlyJoinPairReceipts.route2960 12),
    (EarlyJoinPairReceipts.route2960 13),
    (EarlyJoinPairReceipts.route2960 14),
    (EarlyJoinPairReceipts.route2960 15),
    (EarlyJoinPairReceipts.route2960 16),
    (EarlyJoinPairReceipts.route2960 17),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2978 EarlyJoinPairReceipts.check2978 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2979 EarlyJoinPairReceipts.check2979 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2980 EarlyJoinPairReceipts.check2980 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2981 EarlyJoinPairReceipts.check2981 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2982 EarlyJoinPairReceipts.check2982 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2983 EarlyJoinPairReceipts.check2983 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2984 EarlyJoinPairReceipts.check2984 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2985 EarlyJoinPairReceipts.check2985 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2986 EarlyJoinPairReceipts.check2986 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2987 EarlyJoinPairReceipts.check2987 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2988 EarlyJoinPairReceipts.check2988 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2989 EarlyJoinPairReceipts.check2989 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2990 EarlyJoinPairReceipts.check2990 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2991 EarlyJoinPairReceipts.check2991 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2992 EarlyJoinPairReceipts.check2992 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2993 EarlyJoinPairReceipts.check2993 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2994 EarlyJoinPairReceipts.check2994 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2995 EarlyJoinPairReceipts.check2995 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2996 EarlyJoinPairReceipts.check2996 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2997 EarlyJoinPairReceipts.check2997 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2998 EarlyJoinPairReceipts.check2998 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2999 EarlyJoinPairReceipts.check2999 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3000 EarlyJoinPairReceipts.check3000 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3001 EarlyJoinPairReceipts.check3001 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3002 EarlyJoinPairReceipts.check3002 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3003 EarlyJoinPairReceipts.check3003 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3004 EarlyJoinPairReceipts.check3004 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3005 EarlyJoinPairReceipts.check3005 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3006 EarlyJoinPairReceipts.check3006 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3007 EarlyJoinPairReceipts.check3007 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3008 EarlyJoinPairReceipts.check3008 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell3009 EarlyJoinPairReceipts.check3009 (none),
    trivial⟩)
theorem case131: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,56,some 56⟩:=EarlyJoinPairRoute.start _ allAxes225
private theorem allAxes341:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨50,63,10,2,57,some 57⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 57 ⟨
    (EarlyJoinPairReceipts.route2880 15),
    (EarlyJoinPairReceipts.route2880 16),
    (EarlyJoinPairReceipts.route2880 17),
    (EarlyJoinPairReceipts.route2880 18),
    (EarlyJoinPairReceipts.route2880 19),
    (EarlyJoinPairReceipts.route2900 0),
    (EarlyJoinPairReceipts.route2900 1),
    (EarlyJoinPairReceipts.route2900 2),
    (EarlyJoinPairReceipts.route2900 3),
    (EarlyJoinPairReceipts.route2900 4),
    (EarlyJoinPairReceipts.route2900 5),
    (EarlyJoinPairReceipts.route2900 6),
    (EarlyJoinPairReceipts.route2900 7),
    (EarlyJoinPairReceipts.route2900 8),
    (EarlyJoinPairReceipts.route2900 9),
    (EarlyJoinPairReceipts.route2900 10),
    (EarlyJoinPairReceipts.route2900 11),
    (EarlyJoinPairReceipts.route2900 12),
    (EarlyJoinPairReceipts.route2900 13),
    (EarlyJoinPairReceipts.route2900 14),
    (EarlyJoinPairReceipts.route2900 15),
    (EarlyJoinPairReceipts.route2900 16),
    (EarlyJoinPairReceipts.route2900 17),
    (EarlyJoinPairReceipts.route2900 18),
    (EarlyJoinPairReceipts.route2900 19),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2920 EarlyJoinPairReceipts.check2920 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2921 EarlyJoinPairReceipts.check2921 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2922 EarlyJoinPairReceipts.check2922 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2923 EarlyJoinPairReceipts.check2923 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2924 EarlyJoinPairReceipts.check2924 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2925 EarlyJoinPairReceipts.check2925 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2926 EarlyJoinPairReceipts.check2926 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2927 EarlyJoinPairReceipts.check2927 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2928 EarlyJoinPairReceipts.check2928 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2929 EarlyJoinPairReceipts.check2929 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2930 EarlyJoinPairReceipts.check2930 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2931 EarlyJoinPairReceipts.check2931 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2932 EarlyJoinPairReceipts.check2932 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2933 EarlyJoinPairReceipts.check2933 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2934 EarlyJoinPairReceipts.check2934 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2935 EarlyJoinPairReceipts.check2935 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2936 EarlyJoinPairReceipts.check2936 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2937 EarlyJoinPairReceipts.check2937 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2938 EarlyJoinPairReceipts.check2938 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2939 EarlyJoinPairReceipts.check2939 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2940 EarlyJoinPairReceipts.check2940 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2941 EarlyJoinPairReceipts.check2941 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2942 EarlyJoinPairReceipts.check2942 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2943 EarlyJoinPairReceipts.check2943 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2944 EarlyJoinPairReceipts.check2944 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2945 EarlyJoinPairReceipts.check2945 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2946 EarlyJoinPairReceipts.check2946 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2947 EarlyJoinPairReceipts.check2947 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2948 EarlyJoinPairReceipts.check2948 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2949 EarlyJoinPairReceipts.check2949 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2950 EarlyJoinPairReceipts.check2950 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2951 EarlyJoinPairReceipts.check2951 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell2952 EarlyJoinPairReceipts.check2952 (none),
    trivial⟩)
theorem case132: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,57,some 57⟩:=EarlyJoinPairRoute.start _ allAxes341
private def leaf342 := (EarlyJoinPairReceipts.route2880 13)
private def leaf343 := (EarlyJoinPairReceipts.route2880 14)
private def weight344 := EarlyJoinPairRoute.weight 283522 leaf342 leaf343
theorem case133: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,58,some 58⟩:=EarlyJoinPairRoute.start _ weight344
private def leaf345 := (EarlyJoinPairReceipts.route2880 12)
theorem case134: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,59,some 60⟩:=EarlyJoinPairRoute.start _ leaf345
private def leaf346 := (EarlyJoinPairReceipts.route2880 11)
theorem case135: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,2,61,some 64⟩:=EarlyJoinPairRoute.start _ leaf346
private def leaf347 := (EarlyJoinPairReceipts.route3380 8)
theorem case136: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,4,some 8⟩:=EarlyJoinPairRoute.start _ leaf347
private def leaf348 := (EarlyJoinPairReceipts.route3380 7)
theorem case137: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,9,some 12⟩:=EarlyJoinPairRoute.start _ leaf348
private def leaf349 := (EarlyJoinPairReceipts.route3380 6)
theorem case138: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,13,some 13⟩:=EarlyJoinPairRoute.start _ leaf349
private theorem allAxes379:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨50,50,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6640 6),
    (EarlyJoinPairReceipts.route6640 7),
    (EarlyJoinPairReceipts.route6640 8),
    (EarlyJoinPairReceipts.route6640 9),
    (EarlyJoinPairReceipts.route6640 10),
    (EarlyJoinPairReceipts.route6640 11),
    (EarlyJoinPairReceipts.route6640 12),
    (EarlyJoinPairReceipts.route6640 13),
    (EarlyJoinPairReceipts.route6640 14),
    (EarlyJoinPairReceipts.route6640 15),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6660 EarlyJoinPairReceipts.check6660 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6661 EarlyJoinPairReceipts.check6661 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6662 EarlyJoinPairReceipts.check6662 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6663 EarlyJoinPairReceipts.check6663 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6664 EarlyJoinPairReceipts.check6664 (by decide) (none),
    trivial⟩)
private theorem allAxes409:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨51,51,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6665 0),
    (EarlyJoinPairReceipts.route6665 1),
    (EarlyJoinPairReceipts.route6665 2),
    (EarlyJoinPairReceipts.route6665 3),
    (EarlyJoinPairReceipts.route6665 4),
    (EarlyJoinPairReceipts.route6665 5),
    (EarlyJoinPairReceipts.route6665 6),
    (EarlyJoinPairReceipts.route6665 7),
    (EarlyJoinPairReceipts.route6665 8),
    (EarlyJoinPairReceipts.route6665 9),
    (EarlyJoinPairReceipts.route6665 10),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6676 EarlyJoinPairReceipts.check6676 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6677 EarlyJoinPairReceipts.check6677 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6678 EarlyJoinPairReceipts.check6678 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6679 EarlyJoinPairReceipts.check6679 (by decide) (none),
    trivial⟩)
private theorem allAxes439:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨52,52,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6680 0),
    (EarlyJoinPairReceipts.route6680 1),
    (EarlyJoinPairReceipts.route6680 2),
    (EarlyJoinPairReceipts.route6680 3),
    (EarlyJoinPairReceipts.route6680 4),
    (EarlyJoinPairReceipts.route6680 5),
    (EarlyJoinPairReceipts.route6680 6),
    (EarlyJoinPairReceipts.route6680 7),
    (EarlyJoinPairReceipts.route6680 8),
    (EarlyJoinPairReceipts.route6680 9),
    (EarlyJoinPairReceipts.route6680 10),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6691 EarlyJoinPairReceipts.check6691 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6692 EarlyJoinPairReceipts.check6692 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6693 EarlyJoinPairReceipts.check6693 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6694 EarlyJoinPairReceipts.check6694 (by decide) (none),
    trivial⟩)
private theorem allAxes469:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨53,53,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6680 11),
    (EarlyJoinPairReceipts.route6680 12),
    (EarlyJoinPairReceipts.route6680 13),
    (EarlyJoinPairReceipts.route6680 14),
    (EarlyJoinPairReceipts.route6680 15),
    (EarlyJoinPairReceipts.route6700 0),
    (EarlyJoinPairReceipts.route6700 1),
    (EarlyJoinPairReceipts.route6700 2),
    (EarlyJoinPairReceipts.route6700 3),
    (EarlyJoinPairReceipts.route6700 4),
    (EarlyJoinPairReceipts.route6700 5),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6706 EarlyJoinPairReceipts.check6706 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6707 EarlyJoinPairReceipts.check6707 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6708 EarlyJoinPairReceipts.check6708 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6709 EarlyJoinPairReceipts.check6709 (by decide) (none),
    trivial⟩)
private theorem allAxes499:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨54,54,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6700 6),
    (EarlyJoinPairReceipts.route6700 7),
    (EarlyJoinPairReceipts.route6700 8),
    (EarlyJoinPairReceipts.route6700 9),
    (EarlyJoinPairReceipts.route6700 10),
    (EarlyJoinPairReceipts.route6700 11),
    (EarlyJoinPairReceipts.route6700 12),
    (EarlyJoinPairReceipts.route6700 13),
    (EarlyJoinPairReceipts.route6700 14),
    (EarlyJoinPairReceipts.route6700 15),
    (EarlyJoinPairReceipts.route6720 0),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6721 EarlyJoinPairReceipts.check6721 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6722 EarlyJoinPairReceipts.check6722 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6723 EarlyJoinPairReceipts.check6723 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6724 EarlyJoinPairReceipts.check6724 (by decide) (none),
    trivial⟩)
private theorem allAxes529:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨55,55,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6720 1),
    (EarlyJoinPairReceipts.route6720 2),
    (EarlyJoinPairReceipts.route6720 3),
    (EarlyJoinPairReceipts.route6720 4),
    (EarlyJoinPairReceipts.route6720 5),
    (EarlyJoinPairReceipts.route6720 6),
    (EarlyJoinPairReceipts.route6720 7),
    (EarlyJoinPairReceipts.route6720 8),
    (EarlyJoinPairReceipts.route6720 9),
    (EarlyJoinPairReceipts.route6720 10),
    (EarlyJoinPairReceipts.route6720 11),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6736 EarlyJoinPairReceipts.check6736 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6737 EarlyJoinPairReceipts.check6737 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6738 EarlyJoinPairReceipts.check6738 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6739 EarlyJoinPairReceipts.check6739 (by decide) (none),
    trivial⟩)
private theorem allAxes559:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨56,56,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6740 0),
    (EarlyJoinPairReceipts.route6740 1),
    (EarlyJoinPairReceipts.route6740 2),
    (EarlyJoinPairReceipts.route6740 3),
    (EarlyJoinPairReceipts.route6740 4),
    (EarlyJoinPairReceipts.route6740 5),
    (EarlyJoinPairReceipts.route6740 6),
    (EarlyJoinPairReceipts.route6740 7),
    (EarlyJoinPairReceipts.route6740 8),
    (EarlyJoinPairReceipts.route6740 9),
    (EarlyJoinPairReceipts.route6740 10),
    (EarlyJoinPairReceipts.route6740 11),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6752 EarlyJoinPairReceipts.check6752 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6753 EarlyJoinPairReceipts.check6753 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6754 EarlyJoinPairReceipts.check6754 (by decide) (none),
    trivial⟩)
private theorem allAxes589:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨57,57,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6740 12),
    (EarlyJoinPairReceipts.route6740 13),
    (EarlyJoinPairReceipts.route6740 14),
    (EarlyJoinPairReceipts.route6740 15),
    (EarlyJoinPairReceipts.route6740 16),
    (EarlyJoinPairReceipts.route6760 0),
    (EarlyJoinPairReceipts.route6760 1),
    (EarlyJoinPairReceipts.route6760 2),
    (EarlyJoinPairReceipts.route6760 3),
    (EarlyJoinPairReceipts.route6760 4),
    (EarlyJoinPairReceipts.route6760 5),
    (EarlyJoinPairReceipts.route6760 6),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6767 EarlyJoinPairReceipts.check6767 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6768 EarlyJoinPairReceipts.check6768 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6769 EarlyJoinPairReceipts.check6769 (by decide) (none),
    trivial⟩)
private theorem allAxes619:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨58,58,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6760 7),
    (EarlyJoinPairReceipts.route6760 8),
    (EarlyJoinPairReceipts.route6760 9),
    (EarlyJoinPairReceipts.route6760 10),
    (EarlyJoinPairReceipts.route6760 11),
    (EarlyJoinPairReceipts.route6760 12),
    (EarlyJoinPairReceipts.route6760 13),
    (EarlyJoinPairReceipts.route6760 14),
    (EarlyJoinPairReceipts.route6760 15),
    (EarlyJoinPairReceipts.route6760 16),
    (EarlyJoinPairReceipts.route6780 0),
    (EarlyJoinPairReceipts.route6780 1),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6782 EarlyJoinPairReceipts.check6782 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6783 EarlyJoinPairReceipts.check6783 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6784 EarlyJoinPairReceipts.check6784 (by decide) (none),
    trivial⟩)
private theorem allAxes649:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨59,59,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6780 2),
    (EarlyJoinPairReceipts.route6780 3),
    (EarlyJoinPairReceipts.route6780 4),
    (EarlyJoinPairReceipts.route6780 5),
    (EarlyJoinPairReceipts.route6780 6),
    (EarlyJoinPairReceipts.route6780 7),
    (EarlyJoinPairReceipts.route6780 8),
    (EarlyJoinPairReceipts.route6780 9),
    (EarlyJoinPairReceipts.route6780 10),
    (EarlyJoinPairReceipts.route6780 11),
    (EarlyJoinPairReceipts.route6780 12),
    (EarlyJoinPairReceipts.route6780 13),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6797 EarlyJoinPairReceipts.check6797 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6798 EarlyJoinPairReceipts.check6798 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6799 EarlyJoinPairReceipts.check6799 (by decide) (none),
    trivial⟩)
private theorem allAxes679:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨60,60,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6800 0),
    (EarlyJoinPairReceipts.route6800 1),
    (EarlyJoinPairReceipts.route6800 2),
    (EarlyJoinPairReceipts.route6800 3),
    (EarlyJoinPairReceipts.route6800 4),
    (EarlyJoinPairReceipts.route6800 5),
    (EarlyJoinPairReceipts.route6800 6),
    (EarlyJoinPairReceipts.route6800 7),
    (EarlyJoinPairReceipts.route6800 8),
    (EarlyJoinPairReceipts.route6800 9),
    (EarlyJoinPairReceipts.route6800 10),
    (EarlyJoinPairReceipts.route6800 11),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6812 EarlyJoinPairReceipts.check6812 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6813 EarlyJoinPairReceipts.check6813 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6814 EarlyJoinPairReceipts.check6814 (by decide) (none),
    trivial⟩)
private theorem allAxes709:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨61,61,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6800 12),
    (EarlyJoinPairReceipts.route6800 13),
    (EarlyJoinPairReceipts.route6800 14),
    (EarlyJoinPairReceipts.route6800 15),
    (EarlyJoinPairReceipts.route6800 16),
    (EarlyJoinPairReceipts.route6820 0),
    (EarlyJoinPairReceipts.route6820 1),
    (EarlyJoinPairReceipts.route6820 2),
    (EarlyJoinPairReceipts.route6820 3),
    (EarlyJoinPairReceipts.route6820 4),
    (EarlyJoinPairReceipts.route6820 5),
    (EarlyJoinPairReceipts.route6820 6),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6827 EarlyJoinPairReceipts.check6827 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6828 EarlyJoinPairReceipts.check6828 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6829 EarlyJoinPairReceipts.check6829 (by decide) (none),
    trivial⟩)
private theorem allAxes739:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨62,62,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6820 7),
    (EarlyJoinPairReceipts.route6820 8),
    (EarlyJoinPairReceipts.route6820 9),
    (EarlyJoinPairReceipts.route6820 10),
    (EarlyJoinPairReceipts.route6820 11),
    (EarlyJoinPairReceipts.route6820 12),
    (EarlyJoinPairReceipts.route6820 13),
    (EarlyJoinPairReceipts.route6820 14),
    (EarlyJoinPairReceipts.route6820 15),
    (EarlyJoinPairReceipts.route6820 16),
    (EarlyJoinPairReceipts.route6840 0),
    (EarlyJoinPairReceipts.route6840 1),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6842 EarlyJoinPairReceipts.check6842 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6843 EarlyJoinPairReceipts.check6843 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6844 EarlyJoinPairReceipts.check6844 (by decide) (none),
    trivial⟩)
private theorem allAxes769:EarlyJoinPairRoute.Done (2:Fin 18) ⟨⟨63,63,10,3,14,some 14⟩,0,none,385979,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 14 ⟨
    (EarlyJoinPairReceipts.route6840 2),
    (EarlyJoinPairReceipts.route6840 3),
    (EarlyJoinPairReceipts.route6840 4),
    (EarlyJoinPairReceipts.route6840 5),
    (EarlyJoinPairReceipts.route6840 6),
    (EarlyJoinPairReceipts.route6840 7),
    (EarlyJoinPairReceipts.route6840 8),
    (EarlyJoinPairReceipts.route6840 9),
    (EarlyJoinPairReceipts.route6840 10),
    (EarlyJoinPairReceipts.route6840 11),
    (EarlyJoinPairReceipts.route6840 12),
    (EarlyJoinPairReceipts.route6840 13),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6857 EarlyJoinPairReceipts.check6857 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6858 EarlyJoinPairReceipts.check6858 (by decide) (none),
    EarlyJoinPairLeaves.three EarlyJoinPairReceipts.cell6859 EarlyJoinPairReceipts.check6859 (by decide) (none),
    trivial⟩)
private def grade770 := EarlyJoinPairRoute.grade 62 allAxes739 allAxes769
private def grade771 := EarlyJoinPairRoute.grade 61 allAxes709 grade770
private def grade772 := EarlyJoinPairRoute.grade 60 allAxes679 grade771
private def grade773 := EarlyJoinPairRoute.grade 59 allAxes649 grade772
private def grade774 := EarlyJoinPairRoute.grade 58 allAxes619 grade773
private def grade775 := EarlyJoinPairRoute.grade 57 allAxes589 grade774
private def grade776 := EarlyJoinPairRoute.grade 56 allAxes559 grade775
private def grade777 := EarlyJoinPairRoute.grade 55 allAxes529 grade776
private def grade778 := EarlyJoinPairRoute.grade 54 allAxes499 grade777
private def grade779 := EarlyJoinPairRoute.grade 53 allAxes469 grade778
private def grade780 := EarlyJoinPairRoute.grade 52 allAxes439 grade779
private def grade781 := EarlyJoinPairRoute.grade 51 allAxes409 grade780
private def grade782 := EarlyJoinPairRoute.grade 50 allAxes379 grade781
theorem case139: EarlyJoinNormalRoute.Done (2:Fin 18) ⟨50,63,10,3,14,some 14⟩:=EarlyJoinPairRoute.start _ grade782
end Research6969.EarlyJoinHardFit3At130
end Z6969Source2817

-- Source: Research6969.PairReceipts162
section Z6969Source2818
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3240 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,25,some 25,10,some 10,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,11,some 11,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,12,some 12,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,13,some 13,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,14,some 14,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,15,some 15,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,16,some 16,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,17,some 17,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,18,some 18,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,19,some 19,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,20,some 20,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,21,some 21,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,22,some 22,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,23,some 23,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,24,some 24,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1845]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,25,some 25,25,some 25,385979,[EarlyJoinMeasuredChoices.test924],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,24,some 24,0,none,385979,[EarlyJoinMeasuredChoices.test910],[]⟩,2,surfaceIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,0,some 0,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,1,some 1,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,2,some 2,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩]
private theorem paid3240 : EarlyJoinStockPairs.checked rows3240 = true := by decide +kernel
theorem route3240 (i : Fin 20) : (rows3240.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3240 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2818

-- Source: Research6969.PairReceipts163
section Z6969Source2819
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3260 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,23,some 23,3,some 3,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,4,some 4,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,5,some 5,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,6,some 6,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,7,some 7,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,8,some 8,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,9,some 9,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,10,some 10,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,11,some 11,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,12,some 12,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,13,some 13,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,14,some 14,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,15,some 15,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1836]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,16,some 16,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,17,some 17,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,18,some 18,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,19,some 19,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,20,some 20,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,21,some 21,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,23,some 23,22,some 22,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩]
private theorem paid3260 : EarlyJoinStockPairs.checked rows3260 = true := by decide +kernel
theorem route3260 (i : Fin 20) : (rows3260.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3260 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2819

-- Source: Research6969.PairReceipts164
section Z6969Source2820
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3280 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,23,some 23,23,some 23,385979,[EarlyJoinMeasuredChoices.test896],[EarlyJoinAxisChoices.test1844]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,0,some 0,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,1,some 1,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,2,some 2,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,3,some 3,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,4,some 4,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,5,some 5,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,6,some 6,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,7,some 7,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,8,some 8,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,9,some 9,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,10,some 10,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,11,some 11,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,12,some 12,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,13,some 13,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,14,some 14,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,15,some 15,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,16,some 16,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,17,some 17,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,18,some 18,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩]
private theorem paid3280 : EarlyJoinStockPairs.checked rows3280 = true := by decide +kernel
theorem route3280 (i : Fin 20) : (rows3280.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3280 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2820

-- Source: Research6969.PairReceipts165
section Z6969Source2821
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3300 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,22,some 22,19,some 19,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,20,some 20,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,21,some 21,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,22,some 22,22,some 22,385979,[EarlyJoinMeasuredChoices.test882],[EarlyJoinAxisChoices.test1843]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,0,some 0,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,1,some 1,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,2,some 2,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,3,some 3,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,4,some 4,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,5,some 5,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,6,some 6,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,7,some 7,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,8,some 8,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,9,some 9,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,10,some 10,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,11,some 11,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,12,some 12,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,13,some 13,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,14,some 14,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1835]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,15,some 15,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩]
private theorem paid3300 : EarlyJoinStockPairs.checked rows3300 = true := by decide +kernel
theorem route3300 (i : Fin 20) : (rows3300.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3300 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2821

-- Source: Research6969.PairReceipts166
section Z6969Source2822
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3320 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,21,some 21,16,some 16,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,17,some 17,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,18,some 18,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,19,some 19,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,20,some 20,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,21,some 21,21,some 21,385979,[EarlyJoinMeasuredChoices.test869],[EarlyJoinAxisChoices.test1842]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,0,some 0,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,1,some 1,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,2,some 2,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,3,some 3,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,4,some 4,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,5,some 5,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,6,some 6,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,7,some 7,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,8,some 8,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,9,some 9,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,10,some 10,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,11,some 11,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,12,some 12,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,13,some 13,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩]
private theorem paid3320 : EarlyJoinStockPairs.checked rows3320 = true := by decide +kernel
theorem route3320 (i : Fin 20) : (rows3320.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3320 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2822

-- Source: Research6969.PairReceipts167
section Z6969Source2823
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3340 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,20,some 20,14,some 14,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,15,some 15,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,16,some 16,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,17,some 17,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,18,some 18,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,19,some 19,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,20,some 20,20,some 20,385979,[EarlyJoinMeasuredChoices.test856],[EarlyJoinAxisChoices.test1841]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,0,some 0,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,1,some 1,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,2,some 2,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,3,some 3,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,4,some 4,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,5,some 5,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,6,some 6,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,7,some 7,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,8,some 8,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,9,some 9,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,10,some 10,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,11,some 11,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,12,some 12,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩]
private theorem paid3340 : EarlyJoinStockPairs.checked rows3340 = true := by decide +kernel
theorem route3340 (i : Fin 20) : (rows3340.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3340 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2823

-- Source: Research6969.PairReceipts168
section Z6969Source2824
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3360 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,63,10,3,19,some 19,13,some 13,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1834]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,14,some 14,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1835]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,15,some 15,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1836]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,16,some 16,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1837]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,17,some 17,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1838]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,18,some 18,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1839]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,19,some 19,19,some 19,385979,[EarlyJoinMeasuredChoices.test843],[EarlyJoinAxisChoices.test1840]⟩,2,markedAxisIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,0,some 0,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,1,some 1,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,2,some 2,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,3,some 3,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,4,some 4,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,5,some 5,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,6,some 6,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,7,some 7,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,8,some 8,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,9,some 9,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,10,some 10,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,11,some 11,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,63,10,3,18,some 18,12,some 12,385979,[EarlyJoinMeasuredChoices.test831],[EarlyJoinAxisChoices.test1833]⟩,2,separateIntersection⟩]
private theorem paid3360 : EarlyJoinStockPairs.checked rows3360 = true := by decide +kernel
theorem route3360 (i : Fin 20) : (rows3360.get i).Done :=
  EarlyJoinStockPairs.doneAt paid3360 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2824

-- Source: Research6969.PairReceipts296
section Z6969Source2825
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5920:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5920:EarlyJoinThreeRule.check cell5920 (2:Fin 18)=true:=by decide +kernel
def cell5921:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5921:EarlyJoinThreeRule.check cell5921 (2:Fin 18)=true:=by decide +kernel
def cell5922:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5922:EarlyJoinThreeRule.check cell5922 (2:Fin 18)=true:=by decide +kernel
def cell5923:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5923:EarlyJoinThreeRule.check cell5923 (2:Fin 18)=true:=by decide +kernel
def cell5924:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5924:EarlyJoinThreeRule.check cell5924 (2:Fin 18)=true:=by decide +kernel
def cell5925:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5925:EarlyJoinThreeRule.check cell5925 (2:Fin 18)=true:=by decide +kernel
def cell5926:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5926:EarlyJoinThreeRule.check cell5926 (2:Fin 18)=true:=by decide +kernel
def cell5927:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5927:EarlyJoinThreeRule.check cell5927 (2:Fin 18)=true:=by decide +kernel
def cell5928:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5928:EarlyJoinThreeRule.check cell5928 (2:Fin 18)=true:=by decide +kernel
def cell5929:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5929:EarlyJoinThreeRule.check cell5929 (2:Fin 18)=true:=by decide +kernel
def cell5930:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5930:EarlyJoinThreeRule.check cell5930 (2:Fin 18)=true:=by decide +kernel
def cell5931:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5931:EarlyJoinThreeRule.check cell5931 (2:Fin 18)=true:=by decide +kernel
def cell5932:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5932:EarlyJoinThreeRule.check cell5932 (2:Fin 18)=true:=by decide +kernel
def cell5933:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5933:EarlyJoinThreeRule.check cell5933 (2:Fin 18)=true:=by decide +kernel
def cell5934:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5934:EarlyJoinThreeRule.check cell5934 (2:Fin 18)=true:=by decide +kernel
def cell5935:EarlyJoinPairCell.Row:=⟨63,63,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5935:EarlyJoinThreeRule.check cell5935 (2:Fin 18)=true:=by decide +kernel
private def rows5936 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,50,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid5936 : EarlyJoinStockPairs.checked rows5936 = true := by decide +kernel
theorem route5936 (i : Fin 4) : (rows5936.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5936 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2825

-- Source: Research6969.PairReceipts297
section Z6969Source2826
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5940 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨50,50,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid5940 : EarlyJoinStockPairs.checked rows5940 = true := by decide +kernel
theorem route5940 (i : Fin 12) : (rows5940.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5940 i

def cell5946:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩
theorem check5946:EarlyJoinThreeRule.check cell5946 (2:Fin 18)=true:=by decide +kernel
def cell5947:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩
theorem check5947:EarlyJoinThreeRule.check cell5947 (2:Fin 18)=true:=by decide +kernel
def cell5948:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check5948:EarlyJoinThreeRule.check cell5948 (2:Fin 18)=true:=by decide +kernel
def cell5949:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check5949:EarlyJoinThreeRule.check cell5949 (2:Fin 18)=true:=by decide +kernel
def cell5950:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check5950:EarlyJoinThreeRule.check cell5950 (2:Fin 18)=true:=by decide +kernel
def cell5951:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check5951:EarlyJoinThreeRule.check cell5951 (2:Fin 18)=true:=by decide +kernel
def cell5952:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check5952:EarlyJoinThreeRule.check cell5952 (2:Fin 18)=true:=by decide +kernel
def cell5953:EarlyJoinPairCell.Row:=⟨50,50,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check5953:EarlyJoinThreeRule.check cell5953 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2826

-- Source: Research6969.PairReceipts298
section Z6969Source2827
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5960 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨51,51,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid5960 : EarlyJoinStockPairs.checked rows5960 = true := by decide +kernel
theorem route5960 (i : Fin 13) : (rows5960.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5960 i

def cell5965:EarlyJoinPairCell.Row:=⟨51,51,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩
theorem check5965:EarlyJoinThreeRule.check cell5965 (2:Fin 18)=true:=by decide +kernel
def cell5966:EarlyJoinPairCell.Row:=⟨51,51,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check5966:EarlyJoinThreeRule.check cell5966 (2:Fin 18)=true:=by decide +kernel
def cell5967:EarlyJoinPairCell.Row:=⟨51,51,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check5967:EarlyJoinThreeRule.check cell5967 (2:Fin 18)=true:=by decide +kernel
def cell5968:EarlyJoinPairCell.Row:=⟨51,51,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check5968:EarlyJoinThreeRule.check cell5968 (2:Fin 18)=true:=by decide +kernel
def cell5969:EarlyJoinPairCell.Row:=⟨51,51,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check5969:EarlyJoinThreeRule.check cell5969 (2:Fin 18)=true:=by decide +kernel
def cell5970:EarlyJoinPairCell.Row:=⟨51,51,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check5970:EarlyJoinThreeRule.check cell5970 (2:Fin 18)=true:=by decide +kernel
def cell5971:EarlyJoinPairCell.Row:=⟨51,51,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check5971:EarlyJoinThreeRule.check cell5971 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2827
