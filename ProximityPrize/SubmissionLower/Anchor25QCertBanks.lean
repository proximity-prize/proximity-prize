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
  | 1 => (yB_u1, yT_u1)
  | 2 => (yB_u2, yT_u2)
  | 3 => (yB_u3, yT_u3)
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
  | 20 => (yB_u18, yT_u18)
  | 21 => (yB_u19, yT_u19)
  | 22 => (yB_u20, yT_u20)
  | 23 => (yB_u21, yT_u21)
  | 24 => (yB_u22, yT_u22)
  | _ => (yB_u23, yT_u23)

theorem hyTblLit_eq : ∀ i < NUM_BANKS, yTblLit i = let bk := getBank i; buildWUTables bk.w bk.u := by
  intro i hi
  match i with
  | 0 => exact hyWU_0.symm
  | 1 => exact hyWU_1.symm
  | 2 => exact hyWU_2.symm
  | 3 => exact hyWU_3.symm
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
  | 20 => exact hyWU_18.symm
  | 21 => exact hyWU_19.symm
  | 22 => exact hyWU_20.symm
  | 23 => exact hyWU_21.symm
  | 24 => exact hyWU_22.symm
  | 25 => exact hyWU_23.symm
  | _ + 26 => unfold NUM_BANKS at hi; omega

private theorem hySt_0 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := by decide +kernel
private theorem hySt_1 : statsWU 265 68 28 = (275848, 41114431, 12049094, 7394154389) := by decide +kernel
private theorem hySt_2 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hySt_3 : statsWU 242 91 42 = (424625, 60650425, 24843035, 10119646875) := by decide +kernel
private theorem hySt_4 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) := by decide +kernel
private theorem hySt_5 : statsWU 265 92 39 = (475200, 73487340, 27967880, 13370085540) := by decide +kernel
private theorem hySt_6 : statsWU 390 106 53 = (985608, 217603827, 68071716, 57665004435) := by decide +kernel
private theorem hySt_7 : statsWU 360 108 48 = (917623, 189185766, 64033004, 46444684104) := by decide +kernel
private theorem hySt_8 : statsWU 348 121 54 = (1078990, 219192050, 84031090, 52354180560) := by decide +kernel
private theorem hySt_9 : statsWU 390 108 47 = (1002912, 221884360, 69992584, 58837529048) := by decide +kernel
private theorem hySt_10 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) := by decide +kernel
private theorem hySt_11 : statsWU 504 178 79 = (3328000, 981286000, 381222880, 339598406000) := by decide +kernel
private theorem hySt_12 : statsWU 509 177 77 = (3320577, 986677484, 377691691, 344587472554) := by decide +kernel
private theorem hySt_13 : statsWU 302 104 49 = (702800, 123738300, 47222525, 25640019300) := by decide +kernel
private theorem hySt_14 : statsWU 299 108 49 = (738000, 129494750, 51285550, 26630472250) := by decide +kernel
private theorem hySt_15 : statsWU 305 100 47 = (663552, 117216936, 42927440, 24474067704) := by decide +kernel
private theorem hySt_16 : statsWU 300 93 43 = (571098, 98518706, 34375264, 20185283404) := by decide +kernel
private theorem hySt_17 : statsWU 299 88 40 = (514304, 87861606, 29293516, 17905867434) := by decide +kernel
private theorem hySt_18 : statsWU 430 134 61 = (1670032, 413221661, 144810734, 121330562689) := by decide +kernel
private theorem hySt_19 : statsWU 421 128 57 = (1495008, 361052436, 123676010, 103694023884) := by decide +kernel
private theorem hySt_20 : statsWU 421 128 57 = (1495008, 361052436, 123676010, 103694023884) := by decide +kernel
private theorem hySt_21 : statsWU 284 113 49 = (742625, 125521500, 53573300, 24654181500) := by decide +kernel
private theorem hySt_22 : statsWU 307 118 54 = (890175, 161822375, 67493470, 34283989025) := by decide +kernel
private theorem hySt_23 : statsWU 350 108 53 = (898128, 180659556, 62982909, 43167488364) := by decide +kernel
private theorem hySt_24 : statsWU 533 151 67 = (2650130, 803448900, 259135216, 291315563370) := by decide +kernel
private theorem hySt_25 : statsWU 534 151 66 = (2647639, 804015075, 258534709, 292050124695) := by decide +kernel

def yStLit (idx : Nat) : Nat × Nat × Nat × Nat :=
  match idx with
  | 0 => (134368, 13974051, 4996862, 1722182059)
  | 1 => (275848, 41114431, 12049094, 7394154389)
  | 2 => (230256, 28116160, 10490000, 4050029200)
  | 3 => (424625, 60650425, 24843035, 10119646875)
  | 4 => (493425, 78435225, 28994427, 14722882875)
  | 5 => (475200, 73487340, 27967880, 13370085540)
  | 6 => (985608, 217603827, 68071716, 57665004435)
  | 7 => (917623, 189185766, 64033004, 46444684104)
  | 8 => (1078990, 219192050, 84031090, 52354180560)
  | 9 => (1002912, 221884360, 69992584, 58837529048)
  | 10 => (487784, 79655026, 27846962, 15450598174)
  | 11 => (3328000, 981286000, 381222880, 339598406000)
  | 12 => (3320577, 986677484, 377691691, 344587472554)
  | 13 => (702800, 123738300, 47222525, 25640019300)
  | 14 => (738000, 129494750, 51285550, 26630472250)
  | 15 => (663552, 117216936, 42927440, 24474067704)
  | 16 => (571098, 98518706, 34375264, 20185283404)
  | 17 => (514304, 87861606, 29293516, 17905867434)
  | 18 => (1670032, 413221661, 144810734, 121330562689)
  | 19 => (1495008, 361052436, 123676010, 103694023884)
  | 20 => (1495008, 361052436, 123676010, 103694023884)
  | 21 => (742625, 125521500, 53573300, 24654181500)
  | 22 => (890175, 161822375, 67493470, 34283989025)
  | 23 => (898128, 180659556, 62982909, 43167488364)
  | 24 => (2650130, 803448900, 259135216, 291315563370)
  | _ => (2647639, 804015075, 258534709, 292050124695)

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
