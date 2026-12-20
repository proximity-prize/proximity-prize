import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup20
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup23
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup27
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup29
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.AnchorAddedBankRanks
import ProximityPrize.SubmissionLower.Anchor25QCertBanks0
import ProximityPrize.SubmissionLower.Anchor25QCertBanks1
import ProximityPrize.SubmissionLower.Anchor25QCertBanks2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

def yTblLit (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB_u0, yT_u0)
  | 1 => (yB_u1, yT_u1)
  | 2 => (yB_u2, yT_u2)
  | 3 => (yB_u3, yT_u3)
  | 4 => (yB_u4, yT_u4)
  | 5 => (yB_u5, yT_u5)
  | 6 => (yB_u6, yT_u6)
  | 7 => (yB_u7, yT_u7)
  | 8 => (yB_u8, yT_u8)
  | 9 => (yB_u9, yT_u9)
  | 10 => (yB_u10, yT_u10)
  | 11 => (yB_u11, yT_u11)
  | 12 => (yB_u12, yT_u12)
  | 13 => (yB_u13, yT_u13)
  | 14 => (yB_u14, yT_u14)
  | 15 => (yB_u15, yT_u15)
  | 16 => (yB_u16, yT_u16)
  | 17 => (yB_u17, yT_u17)
  | 18 => (yB_u18, yT_u18)
  | 19 => (yB_u19, yT_u19)
  | 20 => (yB_u20, yT_u20)
  | 21 => (yB_u21, yT_u21)
  | 22 => (yB_u22, yT_u22)
  | 23 => (yB_u23, yT_u23)
  | 24 => (yB_u24, yT_u24)
  | 25 => (yB_u25, yT_u25)
  | 26 => (yB_u26, yT_u26)
  | 27 => (yB_u27, yT_u27)
  | 28 => (yB_u28, yT_u28)
  | 29 => (yB_u29, yT_u29)
  | 30 => (yB_u30, yT_u30)
  | 31 => (yB_u31, yT_u31)
  | 32 => (yB_u32, yT_u32)
  | 33 => (yB_u33, yT_u33)
  | 34 => (yB_u34, yT_u34)
  | 35 => (addedBase_35, addedTail_35)
  | 36 => (addedBase_36, addedTail_36)
  | 37 => (addedBase_37, addedTail_37)
  | 38 => (addedBase_38, addedTail_38)
  | 39 => (addedBase_39, addedTail_39)
  | 40 => (addedBase_40, addedTail_40)
  | _ => (BTree.mkConst 0 0, BTree.mkConst 0 0)

theorem hyTblLit_eq : ∀ i < NUM_BANKS, yTblLit i = let bk := getBank i; buildWUTables bk.w bk.u := by
  intro i hi
  match i with
  | 0 => exact hyWU_0.symm
  | 1 => exact hyWU_1.symm
  | 2 => exact hyWU_2.symm
  | 3 => exact hyWU_3.symm
  | 4 => exact hyWU_4.symm
  | 5 => exact hyWU_5.symm
  | 6 => exact hyWU_6.symm
  | 7 => exact hyWU_7.symm
  | 8 => exact hyWU_8.symm
  | 9 => exact hyWU_9.symm
  | 10 => exact hyWU_10.symm
  | 11 => exact hyWU_11.symm
  | 12 => exact hyWU_12.symm
  | 13 => exact hyWU_13.symm
  | 14 => exact hyWU_14.symm
  | 15 => exact hyWU_15.symm
  | 16 => exact hyWU_16.symm
  | 17 => exact hyWU_17.symm
  | 18 => exact hyWU_18.symm
  | 19 => exact hyWU_19.symm
  | 20 => exact hyWU_20.symm
  | 21 => exact hyWU_21.symm
  | 22 => exact hyWU_22.symm
  | 23 => exact hyWU_23.symm
  | 24 => exact hyWU_24.symm
  | 25 => exact hyWU_25.symm
  | 26 => exact hyWU_26.symm
  | 27 => exact hyWU_27.symm
  | 28 => exact hyWU_28.symm
  | 29 => exact hyWU_29.symm
  | 30 => exact hyWU_30.symm
  | 31 => exact hyWU_31.symm
  | 32 => exact hyWU_32.symm
  | 33 => exact hyWU_33.symm
  | 34 => exact hyWU_34.symm
  | 35 => exact addedRank_35.symm
  | 36 => exact addedRank_36.symm
  | 37 => exact addedRank_37.symm
  | 38 => exact addedRank_38.symm
  | 39 => exact addedRank_39.symm
  | 40 => exact addedRank_40.symm
  | _ + 41 => unfold NUM_BANKS at hi; omega

private theorem hySt_0 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := groupStats_180_58_25
private theorem hySt_1 : statsWU 265 68 28 = (275848, 41114431, 12049094, 7394154389) := groupStats_265_68_28
private theorem hySt_2 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := groupStats_210_71_31
private theorem hySt_3 : statsWU 274 78 42 = (377600, 58881200, 19147440, 10984393200) := groupStats_274_78_42
private theorem hySt_4 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) := groupStats_274_91_42
private theorem hySt_5 : statsWU 265 92 39 = (475200, 73487340, 27967880, 13370085540) := groupStats_265_92_39
private theorem hySt_6 : statsWU 360 108 48 = (917623, 189185766, 64033004, 46444684104) := groupStats_360_108_48
private theorem hySt_7 : statsWU 348 121 54 = (1078990, 219192050, 84031090, 52354180560) := groupStats_348_121_54
private theorem hySt_8 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) := groupStats_284_88_43
private theorem hySt_9 : statsWU 302 104 49 = (702800, 123738300, 47222525, 25640019300) := groupStats_302_104_49
private theorem hySt_10 : statsWU 299 108 49 = (738000, 129494750, 51285550, 26630472250) := groupStats_299_108_49
private theorem hySt_11 : statsWU 304 107 49 = (741925, 131884175, 51162825, 27538401925) := groupStats_304_107_49
private theorem hySt_12 : statsWU 305 100 47 = (663552, 117216936, 42927440, 24474067704) := groupStats_305_100_47
private theorem hySt_13 : statsWU 300 93 43 = (571098, 98518706, 34375264, 20185283404) := groupStats_300_93_43
private theorem hySt_14 : statsWU 299 88 40 = (514304, 87861606, 29293516, 17905867434) := groupStats_299_88_40
private theorem hySt_15 : statsWU 284 113 49 = (742625, 125521500, 53573300, 24654181500) := groupStats_284_113_49
private theorem hySt_16 : statsWU 350 108 53 = (898128, 180659556, 62982909, 43167488364) := groupStats_350_108_53
private theorem hySt_17 : statsWU 533 151 67 = (2650130, 803448900, 259135216, 291315563370) := groupStats_533_151_67
private theorem hySt_18 : statsWU 444 120 48 = (1377145, 345888746, 105830592, 104327647634) := groupStats_444_120_48
private theorem hySt_19 : statsWU 744 208 92 = (6974721, 2947155120, 940032778, 1490605686648) := groupStats_744_208_92
private theorem hySt_20 : statsWU 716 216 96 = (7147833, 2933146722, 998914536, 1431688954762) := groupStats_716_216_96
private theorem hySt_21 : statsWU 804 264 120 = (11807785, 5499971510, 2016254460, 3025004437070) := groupStats_804_264_120
private theorem hySt_22 : statsWU 958 338 151 = (22575040, 12651445336, 4918049832, 8318939838872) := groupStats_958_338_151
private theorem hySt_23 : statsWU 369 110 51 = (982800, 207534340, 70097690, 52208109460) := groupStats_369_110_51
private theorem hySt_24 : statsWU 413 122 57 = (1351284, 319023287, 107002199, 89783050511) := groupStats_413_122_57
private theorem hySt_25 : statsWU 384 120 55 = (1201200, 265512940, 93288580, 69635641460) := groupStats_384_120_55
private theorem hySt_26 : statsWU 392 148 68 = (1782891, 412777458, 169817878, 111522771864) := groupStats_392_148_68
private theorem hySt_27 : statsWU 1004 280 134 = (17165925, 9785973015, 3132789705, 6677556593085) := groupStats_1004_280_134
private theorem hySt_28 : statsWU 520 160 72 = (2865177, 855966756, 296600460, 303730669884) := groupStats_520_160_72
private theorem hySt_29 : statsWU 500 168 82 = (3011157, 874908395, 327962299, 299650604833) := groupStats_500_168_82
private theorem hySt_30 : statsWU 370 116 54 = (1084545, 231083160, 81491025, 58405959150) := groupStats_370_116_54
private theorem hySt_31 : statsWU 410 124 61 = (1384832, 325507936, 111612989, 91024220704) := groupStats_410_124_61
private theorem hySt_32 : statsWU 1056 298 137 = (20299248, 12188113011, 3933024610, 8750890181979) := groupStats_1056_298_137
private theorem hySt_33 : statsWU 492 151 74 = (2442375, 690170325, 239709775, 231694061625) := groupStats_492_151_74
private theorem hySt_34 : statsWU 492 186 84 = (3502000, 1017830035, 418824070, 345107610475) := groupStats_492_186_84

def yStLit (idx : Nat) : Nat × Nat × Nat × Nat :=
  match idx with
  | 0 => (134368, 13974051, 4996862, 1722182059)
  | 1 => (275848, 41114431, 12049094, 7394154389)
  | 2 => (230256, 28116160, 10490000, 4050029200)
  | 3 => (377600, 58881200, 19147440, 10984393200)
  | 4 => (493425, 78435225, 28994427, 14722882875)
  | 5 => (475200, 73487340, 27967880, 13370085540)
  | 6 => (917623, 189185766, 64033004, 46444684104)
  | 7 => (1078990, 219192050, 84031090, 52354180560)
  | 8 => (487784, 79655026, 27846962, 15450598174)
  | 9 => (702800, 123738300, 47222525, 25640019300)
  | 10 => (738000, 129494750, 51285550, 26630472250)
  | 11 => (741925, 131884175, 51162825, 27538401925)
  | 12 => (663552, 117216936, 42927440, 24474067704)
  | 13 => (571098, 98518706, 34375264, 20185283404)
  | 14 => (514304, 87861606, 29293516, 17905867434)
  | 15 => (742625, 125521500, 53573300, 24654181500)
  | 16 => (898128, 180659556, 62982909, 43167488364)
  | 17 => (2650130, 803448900, 259135216, 291315563370)
  | 18 => (1377145, 345888746, 105830592, 104327647634)
  | 19 => (6974721, 2947155120, 940032778, 1490605686648)
  | 20 => (7147833, 2933146722, 998914536, 1431688954762)
  | 21 => (11807785, 5499971510, 2016254460, 3025004437070)
  | 22 => (22575040, 12651445336, 4918049832, 8318939838872)
  | 23 => (982800, 207534340, 70097690, 52208109460)
  | 24 => (1351284, 319023287, 107002199, 89783050511)
  | 25 => (1201200, 265512940, 93288580, 69635641460)
  | 26 => (1782891, 412777458, 169817878, 111522771864)
  | 27 => (17165925, 9785973015, 3132789705, 6677556593085)
  | 28 => (2865177, 855966756, 296600460, 303730669884)
  | 29 => (3011157, 874908395, 327962299, 299650604833)
  | 30 => (1084545, 231083160, 81491025, 58405959150)
  | 31 => (1384832, 325507936, 111612989, 91024220704)
  | 32 => (20299248, 12188113011, 3933024610, 8750890181979)
  | 33 => (2442375, 690170325, 239709775, 231694061625)
  | 34 => (3502000, 1017830035, 418824070, 345107610475)
  | 35 => (3147816, 971868674, 335709271, 356645158646)
  | 36 => (1369815, 323717401, 109281512, 91132352187)
  | 37 => (1061280, 214817075, 82041190, 51148216405)
  | 38 => (741925, 131884175, 51162825, 27538401925)
  | 39 => (11491200, 5557302590, 1876022380, 3199572079690)
  | 40 => (19415682, 10676538444, 3919156956, 6931040759214)
  | _ => (0, 0, 0, 0)

theorem hyStLit_eq : ∀ i < NUM_BANKS, yStLit i = let bk := getBank i; statsWU bk.D bk.w bk.u := by
  intro i hi
  match i with
  | 0 => exact hySt_0.symm
  | 1 => exact hySt_1.symm
  | 2 => exact hySt_2.symm
  | 3 => exact hySt_3.symm
  | 4 => exact hySt_4.symm
  | 5 => exact hySt_5.symm
  | 6 => exact hySt_6.symm
  | 7 => exact hySt_7.symm
  | 8 => exact hySt_8.symm
  | 9 => exact hySt_9.symm
  | 10 => exact hySt_10.symm
  | 11 => exact hySt_11.symm
  | 12 => exact hySt_12.symm
  | 13 => exact hySt_13.symm
  | 14 => exact hySt_14.symm
  | 15 => exact hySt_15.symm
  | 16 => exact hySt_16.symm
  | 17 => exact hySt_17.symm
  | 18 => exact hySt_18.symm
  | 19 => exact hySt_19.symm
  | 20 => exact hySt_20.symm
  | 21 => exact hySt_21.symm
  | 22 => exact hySt_22.symm
  | 23 => exact hySt_23.symm
  | 24 => exact hySt_24.symm
  | 25 => exact hySt_25.symm
  | 26 => exact hySt_26.symm
  | 27 => exact hySt_27.symm
  | 28 => exact hySt_28.symm
  | 29 => exact hySt_29.symm
  | 30 => exact hySt_30.symm
  | 31 => exact hySt_31.symm
  | 32 => exact hySt_32.symm
  | 33 => exact hySt_33.symm
  | 34 => exact hySt_34.symm
  | 35 => exact addedStats_35.symm
  | 36 => exact addedStats_36.symm
  | 37 => exact addedStats_37.symm
  | 38 => exact addedStats_38.symm
  | 39 => exact addedStats_39.symm
  | 40 => exact addedStats_40.symm
  | _ + 41 => unfold NUM_BANKS at hi; omega

end Koala7000.Anchor25QCert
