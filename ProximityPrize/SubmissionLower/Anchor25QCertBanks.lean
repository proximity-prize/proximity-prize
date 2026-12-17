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
  | _ => (yB_u24, yT_u24)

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
  | _ + 26 => unfold NUM_BANKS at hi; omega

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

private theorem hySt_12 : statsWU 330 113 49 = (892125, 171492750, 64724850, 38816690250) := by decide +kernel
private theorem hySt_13 : statsWU 256 87 39 = (418460, 62337800, 23433900, 10945399500) := by decide +kernel
private theorem hySt_14 : statsWU 327 117 47 = (918456, 175989688, 68262712, 39560937584) := by decide +kernel
private theorem hySt_15 : statsWU 320 101 44 = (706005, 130201590, 45907500, 28474608450) := by decide +kernel
private theorem hySt_16 : statsWU 310 100 44 = (669465, 119940255, 43112610, 25435214595) := by decide +kernel
private theorem hySt_17 : statsWU 246 76 34 = (314545, 44472750, 15422435, 7472981180) := by decide +kernel
private theorem hySt_18 : statsWU 246 72 34 = (288015, 40454050, 13446125, 6783481250) := by decide +kernel
private theorem hySt_19 : statsWU 300 75 32 = (382602, 64381196, 18526640, 13095367054) := by decide +kernel
private theorem hySt_20 : statsWU 390 113 53 = (1101843, 245075796, 80856054, 65088180594) := by decide +kernel
private theorem hySt_21 : statsWU 356 122 52 = (1113848, 231006807, 87101790, 56405070807) := by decide +kernel
private theorem hySt_22 : statsWU 358 119 55 = (1090180, 226458960, 83850060, 55523622700) := by decide +kernel
private theorem hySt_23 : statsWU 338 122 55 = (1058624, 209964552, 83092072, 48802359816) := by decide +kernel
private theorem hySt_24 : statsWU 254 90 42 = (442470, 65776326, 25675902, 11482163924) := by decide +kernel
private theorem hySt_25 : statsWU 274 90 42 = (484610, 76922356, 28192262, 14431690014) := by decide +kernel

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
  | 12 => (892125, 171492750, 64724850, 38816690250)
  | 13 => (418460, 62337800, 23433900, 10945399500)
  | 14 => (918456, 175989688, 68262712, 39560937584)
  | 15 => (706005, 130201590, 45907500, 28474608450)
  | 16 => (669465, 119940255, 43112610, 25435214595)
  | 17 => (314545, 44472750, 15422435, 7472981180)
  | 18 => (288015, 40454050, 13446125, 6783481250)
  | 19 => (382602, 64381196, 18526640, 13095367054)
  | 20 => (1101843, 245075796, 80856054, 65088180594)
  | 21 => (1113848, 231006807, 87101790, 56405070807)
  | 22 => (1090180, 226458960, 83850060, 55523622700)
  | 23 => (1058624, 209964552, 83092072, 48802359816)
  | 24 => (442470, 65776326, 25675902, 11482163924)
  | _ => (484610, 76922356, 28192262, 14431690014)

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
  | _ + 26 => unfold NUM_BANKS at hi; omega

end Koala7000.Anchor25QCert
