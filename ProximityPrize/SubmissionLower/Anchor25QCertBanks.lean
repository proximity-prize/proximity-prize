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
  | 11 => (yB_u9, yT_u9)
  | 12 => (yB_u10, yT_u10)
  | 13 => (yB_u11, yT_u11)
  | 14 => (yB_u12, yT_u12)
  | 15 => (yB_u12, yT_u12)
  | 16 => (yB_u13, yT_u13)
  | 17 => (yB_u14, yT_u14)
  | 18 => (yB_u15, yT_u15)
  | 19 => (yB_u12, yT_u12)
  | 20 => (yB_u16, yT_u16)
  | _ => (yB_u17, yT_u17)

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
  | 11 => exact hyWU_9.symm
  | 12 => exact hyWU_10.symm
  | 13 => exact hyWU_11.symm
  | 14 => exact hyWU_12.symm
  | 15 => exact hyWU_12.symm
  | 16 => exact hyWU_13.symm
  | 17 => exact hyWU_14.symm
  | 18 => exact hyWU_15.symm
  | 19 => exact hyWU_12.symm
  | 20 => exact hyWU_16.symm
  | 21 => exact hyWU_17.symm
  | _ + 22 => unfold NUM_BANKS at hi; omega

private theorem hySt_0 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := by decide +kernel
private theorem hySt_1 : statsWU 195 58 25 = (147628, 16466931, 5503277, 2191091019) := by decide +kernel
private theorem hySt_2 : statsWU 210 63 29 = (188475, 22665475, 7677235, 3248356475) := by decide +kernel
private theorem hySt_3 : statsWU 265 68 28 = (275848, 41114431, 12049094, 7394154389) := by decide +kernel
private theorem hySt_4 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hySt_5 : statsWU 246 73 34 = (294700, 41461700, 13934130, 6956030200) := by decide +kernel
private theorem hySt_6 : statsWU 274 78 42 = (377600, 58881200, 19147440, 10984393200) := by decide +kernel
private theorem hySt_7 : statsWU 230 80 34 = (314195, 42181090, 16074905, 6662773110) := by decide +kernel
private theorem hySt_8 : statsWU 274 82 42 = (412776, 64753059, 21979608, 12101895099) := by decide +kernel
private theorem hySt_9 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) := by decide +kernel
private theorem hySt_10 : statsWU 242 91 42 = (424625, 60650425, 24843035, 10119646875) := by decide +kernel
private theorem hySt_11 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) := by decide +kernel
private theorem hySt_12 : statsWU 265 92 39 = (475200, 73487340, 27967880, 13370085540) := by decide +kernel
private theorem hySt_13 : statsWU 345 98 43 = (731808, 143645656, 46336994, 33729522904) := by decide +kernel
private theorem hySt_14 : statsWU 349 106 53 = (866052, 173368107, 59642649, 41281050195) := by decide +kernel
private theorem hySt_15 : statsWU 390 106 53 = (985608, 217603827, 68071716, 57665004435) := by decide +kernel
private theorem hySt_16 : statsWU 360 108 48 = (917623, 189185766, 64033004, 46444684104) := by decide +kernel
private theorem hySt_17 : statsWU 348 121 54 = (1078990, 219192050, 84031090, 52354180560) := by decide +kernel
private theorem hySt_18 : statsWU 370 126 57 = (1250480, 269331265, 101610838, 68323461325) := by decide +kernel
private theorem hySt_19 : statsWU 390 106 53 = (985608, 217603827, 68071716, 57665004435) := by decide +kernel
private theorem hySt_20 : statsWU 248 95 44 = (471510, 69204720, 28789410, 11845094430) := by decide +kernel
private theorem hySt_21 : statsWU 285 86 43 = (470448, 76841292, 26271366, 14941551900) := by decide +kernel

def yStLit (idx : Nat) : Nat × Nat × Nat × Nat :=
  match idx with
  | 0 => (134368, 13974051, 4996862, 1722182059)
  | 1 => (147628, 16466931, 5503277, 2191091019)
  | 2 => (188475, 22665475, 7677235, 3248356475)
  | 3 => (275848, 41114431, 12049094, 7394154389)
  | 4 => (230256, 28116160, 10490000, 4050029200)
  | 5 => (294700, 41461700, 13934130, 6956030200)
  | 6 => (377600, 58881200, 19147440, 10984393200)
  | 7 => (314195, 42181090, 16074905, 6662773110)
  | 8 => (412776, 64753059, 21979608, 12101895099)
  | 9 => (430817, 67784340, 23486127, 12680297778)
  | 10 => (424625, 60650425, 24843035, 10119646875)
  | 11 => (493425, 78435225, 28994427, 14722882875)
  | 12 => (475200, 73487340, 27967880, 13370085540)
  | 13 => (731808, 143645656, 46336994, 33729522904)
  | 14 => (866052, 173368107, 59642649, 41281050195)
  | 15 => (985608, 217603827, 68071716, 57665004435)
  | 16 => (917623, 189185766, 64033004, 46444684104)
  | 17 => (1078990, 219192050, 84031090, 52354180560)
  | 18 => (1250480, 269331265, 101610838, 68323461325)
  | 19 => (985608, 217603827, 68071716, 57665004435)
  | 20 => (471510, 69204720, 28789410, 11845094430)
  | _ => (470448, 76841292, 26271366, 14941551900)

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
  | _ + 22 => unfold NUM_BANKS at hi; omega

end Koala7000.Anchor25QCert
