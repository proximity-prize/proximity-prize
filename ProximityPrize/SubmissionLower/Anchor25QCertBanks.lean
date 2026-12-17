import ProximityPrize.SubmissionLower.Anchor25QCertBanks24
import ProximityPrize.SubmissionLower.Anchor25QCertBanks23
import ProximityPrize.SubmissionLower.Anchor25QCertBanks22
import ProximityPrize.SubmissionLower.Anchor25QCertBanks21
import ProximityPrize.SubmissionLower.Anchor25QCertBanks20
import ProximityPrize.SubmissionLower.Anchor25QCertBanks19
import ProximityPrize.SubmissionLower.Anchor25QCertBanks18
import ProximityPrize.SubmissionLower.Anchor25QCertBanks17
import ProximityPrize.SubmissionLower.Anchor25QCertBanks16
import ProximityPrize.SubmissionLower.Anchor25QCertBanks15
import ProximityPrize.SubmissionLower.Anchor25QCertBanks14
import ProximityPrize.SubmissionLower.Anchor25QCertBanks13
import ProximityPrize.SubmissionLower.Anchor25QCertBanks12
import ProximityPrize.SubmissionLower.Anchor25QCertBanks11
import ProximityPrize.SubmissionLower.Anchor25QCertBanks10
import ProximityPrize.SubmissionLower.Anchor25QCertBanks9
import ProximityPrize.SubmissionLower.Anchor25QCertBanks8
import ProximityPrize.SubmissionLower.Anchor25QCertBanks7
import ProximityPrize.SubmissionLower.Anchor25QCertBanks6
import ProximityPrize.SubmissionLower.Anchor25QCertBanks5
import ProximityPrize.SubmissionLower.Anchor25QCertBanks4
import ProximityPrize.SubmissionLower.Anchor25QCertBanks3
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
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
  | 1 => (yB_u0, yT_u0)
  | 2 => (yB_u1, yT_u1)
  | 3 => (yB_u2, yT_u2)
  | 4 => (yB_u3, yT_u3)
  | 5 => (yB_u4, yT_u4)
  | 6 => (yB_u5, yT_u5)
  | 7 => (yB_u6, yT_u6)
  | 8 => (yB_u7, yT_u7)
  | 9 => (yB_u8, yT_u8)
  | 10 => (yB_u9, yT_u9)
  | 11 => (yB_u10, yT_u10)
  | 12 => (yB_u11, yT_u11)
  | 13 => (yB_u12, yT_u12)
  | 14 => (yB_u13, yT_u13)
  | 15 => (yB_u14, yT_u14)
  | 16 => (yB_u15, yT_u15)
  | 17 => (yB_u16, yT_u16)
  | 18 => (yB_u17, yT_u17)
  | 19 => (yB_u18, yT_u18)
  | 20 => (yB_u19, yT_u19)
  | 21 => (yB_u20, yT_u20)
  | 22 => (yB_u21, yT_u21)
  | 23 => (yB_u22, yT_u22)
  | 24 => (yB_u23, yT_u23)
  | 25 => (yB_u24, yT_u24)
  | 26 => (yB_u25, yT_u25)
  | 27 => (yB_u26, yT_u26)
  | 28 => (yB_u27, yT_u27)
  | 29 => (yB_u28, yT_u28)
  | 30 => (yB_u29, yT_u29)
  | 31 => (yB_u30, yT_u30)
  | 32 => (yB_u31, yT_u31)
  | 33 => (yB_u32, yT_u32)
  | 34 => (yB_u33, yT_u33)
  | 35 => (yB_u34, yT_u34)
  | 36 => (yB_u35, yT_u35)
  | 37 => (yB_u36, yT_u36)
  | 38 => (yB_u37, yT_u37)
  | 39 => (yB_u38, yT_u38)
  | 40 => (yB_u39, yT_u39)
  | 41 => (yB_u40, yT_u40)
  | 42 => (yB_u41, yT_u41)
  | 43 => (yB_u42, yT_u42)
  | 44 => (yB_u43, yT_u43)
  | 45 => (yB_u44, yT_u44)
  | 46 => (yB_u45, yT_u45)
  | 47 => (yB_u46, yT_u46)
  | 48 => (yB_u47, yT_u47)
  | 49 => (yB_u48, yT_u48)
  | 50 => (yB_u49, yT_u49)
  | 51 => (yB_u50, yT_u50)
  | 52 => (yB_u51, yT_u51)
  | 53 => (yB_u52, yT_u52)
  | 54 => (yB_u53, yT_u53)
  | 55 => (yB_u54, yT_u54)
  | 56 => (yB_u55, yT_u55)
  | 57 => (yB_u56, yT_u56)
  | 58 => (yB_u57, yT_u57)
  | 59 => (yB_u58, yT_u58)
  | 60 => (yB_u59, yT_u59)
  | 61 => (yB_u60, yT_u60)
  | 62 => (yB_u61, yT_u61)
  | 63 => (yB_u62, yT_u62)
  | 64 => (yB_u63, yT_u63)
  | 65 => (yB_u64, yT_u64)
  | 66 => (yB_u65, yT_u65)
  | 67 => (yB_u66, yT_u66)
  | 68 => (yB_u67, yT_u67)
  | 69 => (yB_u68, yT_u68)
  | 70 => (yB_u69, yT_u69)
  | 71 => (yB_u70, yT_u70)
  | 72 => (yB_u71, yT_u71)
  | 73 => (yB_u72, yT_u72)
  | 74 => (yB_u73, yT_u73)
  | 75 => (yB_u74, yT_u74)
  | 76 => (yB_u75, yT_u75)
  | _ => (yB_u76, yT_u76)

theorem hyTblLit_eq : ∀ i < NUM_BANKS, yTblLit i = let bk := getBank i; buildWUTables bk.w bk.u := by
  intro i hi
  match i with
  | 0 => exact hyWU_0.symm
  | 1 => exact hyWU_0.symm
  | 2 => exact hyWU_1.symm
  | 3 => exact hyWU_2.symm
  | 4 => exact hyWU_3.symm
  | 5 => exact hyWU_4.symm
  | 6 => exact hyWU_5.symm
  | 7 => exact hyWU_6.symm
  | 8 => exact hyWU_7.symm
  | 9 => exact hyWU_8.symm
  | 10 => exact hyWU_9.symm
  | 11 => exact hyWU_10.symm
  | 12 => exact hyWU_11.symm
  | 13 => exact hyWU_12.symm
  | 14 => exact hyWU_13.symm
  | 15 => exact hyWU_14.symm
  | 16 => exact hyWU_15.symm
  | 17 => exact hyWU_16.symm
  | 18 => exact hyWU_17.symm
  | 19 => exact hyWU_18.symm
  | 20 => exact hyWU_19.symm
  | 21 => exact hyWU_20.symm
  | 22 => exact hyWU_21.symm
  | 23 => exact hyWU_22.symm
  | 24 => exact hyWU_23.symm
  | 25 => exact hyWU_24.symm
  | 26 => exact hyWU_25.symm
  | 27 => exact hyWU_26.symm
  | 28 => exact hyWU_27.symm
  | 29 => exact hyWU_28.symm
  | 30 => exact hyWU_29.symm
  | 31 => exact hyWU_30.symm
  | 32 => exact hyWU_31.symm
  | 33 => exact hyWU_32.symm
  | 34 => exact hyWU_33.symm
  | 35 => exact hyWU_34.symm
  | 36 => exact hyWU_35.symm
  | 37 => exact hyWU_36.symm
  | 38 => exact hyWU_37.symm
  | 39 => exact hyWU_38.symm
  | 40 => exact hyWU_39.symm
  | 41 => exact hyWU_40.symm
  | 42 => exact hyWU_41.symm
  | 43 => exact hyWU_42.symm
  | 44 => exact hyWU_43.symm
  | 45 => exact hyWU_44.symm
  | 46 => exact hyWU_45.symm
  | 47 => exact hyWU_46.symm
  | 48 => exact hyWU_47.symm
  | 49 => exact hyWU_48.symm
  | 50 => exact hyWU_49.symm
  | 51 => exact hyWU_50.symm
  | 52 => exact hyWU_51.symm
  | 53 => exact hyWU_52.symm
  | 54 => exact hyWU_53.symm
  | 55 => exact hyWU_54.symm
  | 56 => exact hyWU_55.symm
  | 57 => exact hyWU_56.symm
  | 58 => exact hyWU_57.symm
  | 59 => exact hyWU_58.symm
  | 60 => exact hyWU_59.symm
  | 61 => exact hyWU_60.symm
  | 62 => exact hyWU_61.symm
  | 63 => exact hyWU_62.symm
  | 64 => exact hyWU_63.symm
  | 65 => exact hyWU_64.symm
  | 66 => exact hyWU_65.symm
  | 67 => exact hyWU_66.symm
  | 68 => exact hyWU_67.symm
  | 69 => exact hyWU_68.symm
  | 70 => exact hyWU_69.symm
  | 71 => exact hyWU_70.symm
  | 72 => exact hyWU_71.symm
  | 73 => exact hyWU_72.symm
  | 74 => exact hyWU_73.symm
  | 75 => exact hyWU_74.symm
  | 76 => exact hyWU_75.symm
  | 77 => exact hyWU_76.symm
  | _ + 78 => unfold NUM_BANKS at hi; omega

private theorem hySt_0 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := by decide +kernel
private theorem hySt_1 : statsWU 195 58 25 = (147628, 16466931, 5503277, 2191091019) := by decide +kernel
private theorem hySt_2 : statsWU 210 63 29 = (188475, 22665475, 7677235, 3248356475) := by decide +kernel
private theorem hySt_3 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hySt_4 : statsWU 246 73 34 = (294700, 41461700, 13934130, 6956030200) := by decide +kernel
private theorem hySt_5 : statsWU 230 80 34 = (314195, 42181090, 16074905, 6662773110) := by decide +kernel
private theorem hySt_6 : statsWU 265 68 28 = (275848, 41114431, 12049094, 7394154389) := by decide +kernel
private theorem hySt_7 : statsWU 265 92 39 = (475200, 73487340, 27967880, 13370085540) := by decide +kernel
private theorem hySt_8 : statsWU 320 96 44 = (651105, 119323140, 40472850, 26041989900) := by decide +kernel
private theorem hySt_9 : statsWU 320 110 44 = (801990, 149555055, 56079210, 32834524845) := by decide +kernel
private theorem hySt_10 : statsWU 360 108 48 = (917623, 189185766, 64033004, 46444684104) := by decide +kernel
private theorem hySt_11 : statsWU 380 114 50 = (1074060, 233739545, 79027390, 60567318565) := by decide +kernel

private theorem hySt_12 : statsWU 216 69 31 = (227760, 28394704, 10127808, 4196140832) := by decide +kernel
private theorem hySt_13 : statsWU 216 69 33 = (229585, 28623274, 10249878, 4229835042) := by decide +kernel
private theorem hySt_14 : statsWU 200 73 33 = (229313, 26951596, 10747604, 3711728524) := by decide +kernel
private theorem hySt_15 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) := by decide +kernel
private theorem hySt_16 : statsWU 216 69 34 = (229950, 28668990, 10274880, 4236574020) := by decide +kernel
private theorem hySt_17 : statsWU 255 96 44 = (496080, 74675940, 30607800, 13129027500) := by decide +kernel
private theorem hySt_18 : statsWU 200 73 33 = (229313, 26951596, 10747604, 3711728524) := by decide +kernel
private theorem hySt_19 : statsWU 254 90 42 = (442470, 65776326, 25675902, 11482163924) := by decide +kernel
private theorem hySt_20 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hySt_21 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := by decide +kernel
private theorem hySt_22 : statsWU 265 68 28 = (275848, 41114431, 12049094, 7394154389) := by decide +kernel
private theorem hySt_23 : statsWU 284 90 44 = (507600, 83127255, 29620110, 16139028495) := by decide +kernel
private theorem hySt_24 : statsWU 246 76 34 = (314545, 44472750, 15422435, 7472981180) := by decide +kernel
private theorem hySt_25 : statsWU 246 73 34 = (294700, 41461700, 13934130, 6956030200) := by decide +kernel
private theorem hySt_26 : statsWU 246 72 34 = (288015, 40454050, 13446125, 6783481250) := by decide +kernel
private theorem hySt_27 : statsWU 296 96 44 = (593865, 101664600, 36830370, 20591587560) := by decide +kernel
private theorem hySt_28 : statsWU 274 90 42 = (484610, 76922356, 28192262, 14431690014) := by decide +kernel
private theorem hySt_29 : statsWU 230 80 34 = (314195, 42181090, 16074905, 6662773110) := by decide +kernel
private theorem hySt_30 : statsWU 246 75 34 = (307965, 43471085, 14922355, 7300784155) := by decide +kernel
private theorem hySt_31 : statsWU 265 92 39 = (475200, 73487340, 27967880, 13370085540) := by decide +kernel
private theorem hySt_32 : statsWU 210 63 29 = (188475, 22665475, 7677235, 3248356475) := by decide +kernel
private theorem hySt_33 : statsWU 256 87 39 = (418460, 62337800, 23433900, 10945399500) := by decide +kernel
private theorem hySt_34 : statsWU 195 58 25 = (147628, 16466931, 5503277, 2191091019) := by decide +kernel
private theorem hySt_35 : statsWU 267 94 40 = (498355, 77799755, 29968745, 14271153105) := by decide +kernel
private theorem hySt_36 : statsWU 216 69 33 = (229585, 28623274, 10249878, 4229835042) := by decide +kernel
private theorem hySt_37 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) := by decide +kernel
private theorem hySt_38 : statsWU 360 91 50 = (682111, 137908575, 40488855, 33662939955) := by decide +kernel
private theorem hySt_39 : statsWU 358 101 45 = (808887, 164629262, 52874608, 40101839888) := by decide +kernel
private theorem hySt_40 : statsWU 390 113 53 = (1101843, 245075796, 80856054, 65088180594) := by decide +kernel
private theorem hySt_41 : statsWU 396 126 55 = (1346688, 307667472, 109307576, 83274863952) := by decide +kernel
private theorem hySt_42 : statsWU 390 113 53 = (1101843, 245075796, 80856054, 65088180594) := by decide +kernel
private theorem hySt_43 : statsWU 366 119 52 = (1108230, 234660044, 84894658, 58762068522) := by decide +kernel
private theorem hySt_44 : statsWU 342 122 55 = (1073856, 215151048, 84323064, 50568380744) := by decide +kernel
private theorem hySt_45 : statsWU 360 91 50 = (682111, 137908575, 40488855, 33662939955) := by decide +kernel
private theorem hySt_46 : statsWU 390 113 53 = (1101843, 245075796, 80856054, 65088180594) := by decide +kernel
private theorem hySt_47 : statsWU 432 136 58 = (1701265, 423428545, 148756995, 124961666355) := by decide +kernel
private theorem hySt_48 : statsWU 429 136 60 = (1700314, 420639835, 149163544, 123311162975) := by decide +kernel
private theorem hySt_49 : statsWU 300 75 32 = (382602, 64381196, 18526640, 13095367054) := by decide +kernel
private theorem hySt_50 : statsWU 320 101 44 = (706005, 130201590, 45907500, 28474608450) := by decide +kernel
private theorem hySt_51 : statsWU 311 87 39 = (526260, 92953000, 29639000, 19667281900) := by decide +kernel
private theorem hySt_52 : statsWU 320 96 44 = (651105, 119323140, 40472850, 26041989900) := by decide +kernel
private theorem hySt_53 : statsWU 340 112 50 = (915705, 180430299, 66115023, 41999799429) := by decide +kernel
private theorem hySt_54 : statsWU 310 100 44 = (669465, 119940255, 43112610, 25435214595) := by decide +kernel
private theorem hySt_55 : statsWU 320 110 44 = (801990, 149555055, 56079210, 32834524845) := by decide +kernel
private theorem hySt_56 : statsWU 310 112 50 = (819315, 149055354, 58970433, 31780033614) := by decide +kernel
private theorem hySt_57 : statsWU 416 132 58 = (1553175, 372636625, 132183305, 105935997125) := by decide +kernel
private theorem hySt_58 : statsWU 468 135 60 = (1861354, 496543416, 162629050, 158199195474) := by decide +kernel
private theorem hySt_59 : statsWU 412 129 57 = (1475549, 350016312, 122830196, 98494364948) := by decide +kernel
private theorem hySt_60 : statsWU 413 132 54 = (1512060, 360461200, 127620680, 101772013860) := by decide +kernel
private theorem hySt_61 : statsWU 413 130 56 = (1491975, 355001700, 124824281, 100162788300) := by decide +kernel
private theorem hySt_62 : statsWU 398 133 53 = (1454355, 336047130, 123078240, 91618941240) := by decide +kernel
private theorem hySt_63 : statsWU 400 138 57 = (1578992, 368274915, 139161314, 101058777963) := by decide +kernel
private theorem hySt_64 : statsWU 401 138 57 = (1583748, 370182071, 139592515, 101823547519) := by decide +kernel
private theorem hySt_65 : statsWU 434 145 59 = (1892250, 476783490, 175105480, 141731733060) := by decide +kernel
private theorem hySt_66 : statsWU 434 152 65 = (2085072, 528765644, 203176985, 157533394964) := by decide +kernel
private theorem hySt_67 : statsWU 435 151 64 = (2062060, 523488680, 199470700, 156252653700) := by decide +kernel
private theorem hySt_68 : statsWU 464 161 69 = (2503095, 677792990, 258530580, 215779592000) := by decide +kernel
private theorem hySt_69 : statsWU 485 163 69 = (2689925, 758063425, 281196440, 251866186425) := by decide +kernel
private theorem hySt_70 : statsWU 484 167 70 = (2793637, 788449249, 298610025, 261750500599) := by decide +kernel
private theorem hySt_71 : statsWU 485 167 70 = (2800595, 791823879, 299374908, 263387196149) := by decide +kernel
private theorem hySt_72 : statsWU 425 150 65 = (1992276, 495290125, 191797265, 144557231225) := by decide +kernel
private theorem hySt_73 : statsWU 475 158 63 = (2439168, 672242176, 245372384, 218655998464) := by decide +kernel
private theorem hySt_74 : statsWU 473 164 69 = (2634240, 727049680, 276580360, 235940882800) := by decide +kernel
private theorem hySt_75 : statsWU 474 164 69 = (2640960, 730234960, 277306085, 237450705520) := by decide +kernel
private theorem hySt_76 : statsWU 482 163 70 = (2679611, 751121993, 280512409, 248087052569) := by decide +kernel
private theorem hySt_77 : statsWU 481 166 70 = (2747913, 770765492, 292165426, 254296593502) := by decide +kernel

def yStLit (idx : Nat) : Nat × Nat × Nat × Nat :=
  match idx with
  | 0 => (134368, 13974051, 4996862, 1722182059)
  | 1 => (147628, 16466931, 5503277, 2191091019)
  | 2 => (188475, 22665475, 7677235, 3248356475)
  | 3 => (230256, 28116160, 10490000, 4050029200)
  | 4 => (294700, 41461700, 13934130, 6956030200)
  | 5 => (314195, 42181090, 16074905, 6662773110)
  | 6 => (275848, 41114431, 12049094, 7394154389)
  | 7 => (475200, 73487340, 27967880, 13370085540)
  | 8 => (651105, 119323140, 40472850, 26041989900)
  | 9 => (801990, 149555055, 56079210, 32834524845)
  | 10 => (917623, 189185766, 64033004, 46444684104)
  | 11 => (1074060, 233739545, 79027390, 60567318565)
  | 12 => (227760, 28394704, 10127808, 4196140832)
  | 13 => (229585, 28623274, 10249878, 4229835042)
  | 14 => (229313, 26951596, 10747604, 3711728524)
  | 15 => (265335, 33580925, 12806080, 5003282935)
  | 16 => (229950, 28668990, 10274880, 4236574020)
  | 17 => (496080, 74675940, 30607800, 13129027500)
  | 18 => (229313, 26951596, 10747604, 3711728524)
  | 19 => (442470, 65776326, 25675902, 11482163924)
  | 20 => (230256, 28116160, 10490000, 4050029200)
  | 21 => (134368, 13974051, 4996862, 1722182059)
  | 22 => (275848, 41114431, 12049094, 7394154389)
  | 23 => (507600, 83127255, 29620110, 16139028495)
  | 24 => (314545, 44472750, 15422435, 7472981180)
  | 25 => (294700, 41461700, 13934130, 6956030200)
  | 26 => (288015, 40454050, 13446125, 6783481250)
  | 27 => (593865, 101664600, 36830370, 20591587560)
  | 28 => (484610, 76922356, 28192262, 14431690014)
  | 29 => (314195, 42181090, 16074905, 6662773110)
  | 30 => (307965, 43471085, 14922355, 7300784155)
  | 31 => (475200, 73487340, 27967880, 13370085540)
  | 32 => (188475, 22665475, 7677235, 3248356475)
  | 33 => (418460, 62337800, 23433900, 10945399500)
  | 34 => (147628, 16466931, 5503277, 2191091019)
  | 35 => (498355, 77799755, 29968745, 14271153105)
  | 36 => (229585, 28623274, 10249878, 4229835042)
  | 37 => (553455, 94234350, 33011850, 19052229000)
  | 38 => (682111, 137908575, 40488855, 33662939955)
  | 39 => (808887, 164629262, 52874608, 40101839888)
  | 40 => (1101843, 245075796, 80856054, 65088180594)
  | 41 => (1346688, 307667472, 109307576, 83274863952)
  | 42 => (1101843, 245075796, 80856054, 65088180594)
  | 43 => (1108230, 234660044, 84894658, 58762068522)
  | 44 => (1073856, 215151048, 84323064, 50568380744)
  | 45 => (682111, 137908575, 40488855, 33662939955)
  | 46 => (1101843, 245075796, 80856054, 65088180594)
  | 47 => (1701265, 423428545, 148756995, 124961666355)
  | 48 => (1700314, 420639835, 149163544, 123311162975)
  | 49 => (382602, 64381196, 18526640, 13095367054)
  | 50 => (706005, 130201590, 45907500, 28474608450)
  | 51 => (526260, 92953000, 29639000, 19667281900)
  | 52 => (651105, 119323140, 40472850, 26041989900)
  | 53 => (915705, 180430299, 66115023, 41999799429)
  | 54 => (669465, 119940255, 43112610, 25435214595)
  | 55 => (801990, 149555055, 56079210, 32834524845)
  | 56 => (819315, 149055354, 58970433, 31780033614)
  | 57 => (1553175, 372636625, 132183305, 105935997125)
  | 58 => (1861354, 496543416, 162629050, 158199195474)
  | 59 => (1475549, 350016312, 122830196, 98494364948)
  | 60 => (1512060, 360461200, 127620680, 101772013860)
  | 61 => (1491975, 355001700, 124824281, 100162788300)
  | 62 => (1454355, 336047130, 123078240, 91618941240)
  | 63 => (1578992, 368274915, 139161314, 101058777963)
  | 64 => (1583748, 370182071, 139592515, 101823547519)
  | 65 => (1892250, 476783490, 175105480, 141731733060)
  | 66 => (2085072, 528765644, 203176985, 157533394964)
  | 67 => (2062060, 523488680, 199470700, 156252653700)
  | 68 => (2503095, 677792990, 258530580, 215779592000)
  | 69 => (2689925, 758063425, 281196440, 251866186425)
  | 70 => (2793637, 788449249, 298610025, 261750500599)
  | 71 => (2800595, 791823879, 299374908, 263387196149)
  | 72 => (1992276, 495290125, 191797265, 144557231225)
  | 73 => (2439168, 672242176, 245372384, 218655998464)
  | 74 => (2634240, 727049680, 276580360, 235940882800)
  | 75 => (2640960, 730234960, 277306085, 237450705520)
  | 76 => (2679611, 751121993, 280512409, 248087052569)
  | _ => (2747913, 770765492, 292165426, 254296593502)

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
  | 35 => exact hySt_35.symm
  | 36 => exact hySt_36.symm
  | 37 => exact hySt_37.symm
  | 38 => exact hySt_38.symm
  | 39 => exact hySt_39.symm
  | 40 => exact hySt_40.symm
  | 41 => exact hySt_41.symm
  | 42 => exact hySt_42.symm
  | 43 => exact hySt_43.symm
  | 44 => exact hySt_44.symm
  | 45 => exact hySt_45.symm
  | 46 => exact hySt_46.symm
  | 47 => exact hySt_47.symm
  | 48 => exact hySt_48.symm
  | 49 => exact hySt_49.symm
  | 50 => exact hySt_50.symm
  | 51 => exact hySt_51.symm
  | 52 => exact hySt_52.symm
  | 53 => exact hySt_53.symm
  | 54 => exact hySt_54.symm
  | 55 => exact hySt_55.symm
  | 56 => exact hySt_56.symm
  | 57 => exact hySt_57.symm
  | 58 => exact hySt_58.symm
  | 59 => exact hySt_59.symm
  | 60 => exact hySt_60.symm
  | 61 => exact hySt_61.symm
  | 62 => exact hySt_62.symm
  | 63 => exact hySt_63.symm
  | 64 => exact hySt_64.symm
  | 65 => exact hySt_65.symm
  | 66 => exact hySt_66.symm
  | 67 => exact hySt_67.symm
  | 68 => exact hySt_68.symm
  | 69 => exact hySt_69.symm
  | 70 => exact hySt_70.symm
  | 71 => exact hySt_71.symm
  | 72 => exact hySt_72.symm
  | 73 => exact hySt_73.symm
  | 74 => exact hySt_74.symm
  | 75 => exact hySt_75.symm
  | 76 => exact hySt_76.symm
  | 77 => exact hySt_77.symm
  | _ + 78 => unfold NUM_BANKS at hi; omega

end Koala7000.Anchor25QCert
