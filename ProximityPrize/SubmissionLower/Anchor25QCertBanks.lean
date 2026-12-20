import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.Anchor25QCertBanks0
import ProximityPrize.SubmissionLower.Anchor25QCertBanks1
import ProximityPrize.SubmissionLower.Anchor25QCertBanks2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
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
  | 26 => (yB_u24, yT_u24)
  | 27 => (yB_u26, yT_u26)
  | 28 => (yB_u27, yT_u27)
  | 29 => (yB_u28, yT_u28)
  | 30 => (yB_u27, yT_u27)
  | 31 => (yB_u29, yT_u29)
  | 32 => (yB_u30, yT_u30)
  | 33 => (yB_u31, yT_u31)
  | 34 => (yB_u8, yT_u8)
  | 35 => (yB_u32, yT_u32)
  | 36 => (yB_u33, yT_u33)
  | 37 => (yB_u30, yT_u30)
  | 38 => (yB_u34, yT_u34)
  | 39 => (yB_u24, yT_u24)
  | 40 => (yB_u35, yT_u35)
  | 41 => (yB_u36, yT_u36)
  | _ => (yB_u28, yT_u28)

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
  | 26 => exact hyWU_24.symm
  | 27 => exact hyWU_26.symm
  | 28 => exact hyWU_27.symm
  | 29 => exact hyWU_28.symm
  | 30 => exact hyWU_27.symm
  | 31 => exact hyWU_29.symm
  | 32 => exact hyWU_30.symm
  | 33 => exact hyWU_31.symm
  | 34 => exact hyWU_8.symm
  | 35 => exact hyWU_32.symm
  | 36 => exact hyWU_33.symm
  | 37 => exact hyWU_30.symm
  | 38 => exact hyWU_34.symm
  | 39 => exact hyWU_24.symm
  | 40 => exact hyWU_35.symm
  | 41 => exact hyWU_36.symm
  | 42 => exact hyWU_28.symm
  | _ + 43 => unfold NUM_BANKS at hi; omega

private theorem hySt_0 : statsWU 305 100 47 = (663552, 117216936, 42927440, 24474067704) := groupStats_305_100_47
private theorem hySt_1 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := groupStats_210_71_31
private theorem hySt_2 : statsWU 300 93 43 = (571098, 98518706, 34375264, 20185283404) := groupStats_300_93_43
private theorem hySt_3 : statsWU 269 73 36 = (328301, 49983300, 15593243, 9139861878) := groupStats_269_73_36
private theorem hySt_4 : statsWU 191 55 25 = (132587, 14430221, 4712500, 1878510751) := groupStats_191_55_25
private theorem hySt_5 : statsWU 259 70 34 = (291375, 42692265, 13265280, 7515886035) := groupStats_259_70_34
private theorem hySt_6 : statsWU 191 60 27 = (154224, 16964878, 5963048, 2215853066) := groupStats_191_60_27
private theorem hySt_7 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) := groupStats_223_83_38
private theorem hySt_8 : statsWU 217 80 36 = (296370, 37848225, 15217212, 5657636145) := groupStats_217_80_36
private theorem hySt_9 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := groupStats_191_71_32
private theorem hySt_10 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := groupStats_180_58_25
private theorem hySt_11 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) := groupStats_284_88_43
private theorem hySt_12 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_38
private theorem hySt_13 : statsWU 217 63 28 = (194706, 24099348, 7916188, 3564468474) := groupStats_217_63_28
private theorem hySt_14 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) := groupStats_274_79_36
private theorem hySt_15 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) := groupStats_191_66_30
private theorem hySt_16 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) := groupStats_267_84_38
private theorem hySt_17 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) := groupStats_217_68_31
private theorem hySt_18 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) := groupStats_274_91_43
private theorem hySt_19 : statsWU 239 69 31 = (256464, 34939216, 11437520, 5689552544) := groupStats_239_69_31
private theorem hySt_20 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) := groupStats_255_74_34
private theorem hySt_21 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) := groupStats_274_91_42
private theorem hySt_22 : statsWU 259 74 36 = (321789, 47451131, 15469885, 8369284079) := groupStats_259_74_36
private theorem hySt_23 : statsWU 289 79 39 = (410820, 67253120, 21119920, 13213871140) := groupStats_289_79_39
private theorem hySt_24 : statsWU 275 112 54 = (713900, 117271055, 51396510, 22335623805) := groupStats_275_112_54
private theorem hySt_25 : statsWU 309 84 41 = (495264, 86634086, 27077120, 18194899954) := groupStats_309_84_41
private theorem hySt_26 : statsWU 377 112 54 = (1044890, 225339290, 76041240, 57906843280) := groupStats_377_112_54
private theorem hySt_27 : statsWU 346 104 50 = (827475, 164010220, 55881465, 38701983760) := groupStats_346_104_50
private theorem hySt_28 : statsWU 377 122 59 = (1217280, 265353280, 96292930, 68426512960) := groupStats_377_122_59
private theorem hySt_29 : statsWU 377 128 62 = (1325394, 290762178, 109855536, 75141881808) := groupStats_377_128_62
private theorem hySt_30 : statsWU 360 122 59 = (1152000, 241264960, 90996920, 59536356160) := groupStats_360_122_59
private theorem hySt_31 : statsWU 289 100 48 = (623280, 105082411, 40291622, 20842890929) := groupStats_289_100_48
private theorem hySt_32 : statsWU 334 99 47 = (726312, 138728560, 46677192, 31585420808) := groupStats_334_99_47
private theorem hySt_33 : statsWU 384 123 57 = (1257121, 278752495, 100081813, 73183466113) := groupStats_384_123_57
private theorem hySt_34 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) := groupStats_255_80_36
private theorem hySt_35 : statsWU 299 85 40 = (485645, 82625660, 26800265, 16817603450) := groupStats_299_85_40
private theorem hySt_36 : statsWU 303 92 44 = (568890, 98864850, 33955170, 20441440740) := groupStats_303_92_44
private theorem hySt_37 : statsWU 306 99 47 = (655080, 115898704, 41993128, 24263804072) := groupStats_306_99_47
private theorem hySt_38 : statsWU 306 89 40 = (538125, 93949450, 30981650, 19585755350) := groupStats_306_89_40
private theorem hySt_39 : statsWU 303 112 54 = (804760, 143575025, 58161730, 29956551735) := groupStats_303_112_54
private theorem hySt_40 : statsWU 303 118 57 = (881020, 158384921, 66965147, 33143633477) := groupStats_303_118_57

private theorem hySt_41 : statsWU 384 121 59 = (1226610, 271422270, 96332540, 71208887400) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 121 59 = (228690, 19447470, 16021100, 1789414200)) (by decide +kernel : tailPlate 121 59 = (3780, 304210)) (by decide +kernel)

private theorem hySt_42 : statsWU 384 128 62 = (1354941, 302019585, 112370853, 79431072063) :=
  statsWU_of_cached (by decide) (by decide +kernel : tailBase 128 62 = (270144, 24311553, 20022786, 2367093183)) (by decide +kernel : tailPlate 128 62 = (4221, 359331)) (by decide +kernel)

def yStLit (idx : Nat) : Nat × Nat × Nat × Nat :=
  match idx with
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | 2 => (571098, 98518706, 34375264, 20185283404)
  | 3 => (328301, 49983300, 15593243, 9139861878)
  | 4 => (132587, 14430221, 4712500, 1878510751)
  | 5 => (291375, 42692265, 13265280, 7515886035)
  | 6 => (154224, 16964878, 5963048, 2215853066)
  | 7 => (327405, 43027595, 17461470, 6612745295)
  | 8 => (296370, 37848225, 15217212, 5657636145)
  | 9 => (206580, 23247400, 9406804, 3060776620)
  | 10 => (134368, 13974051, 4996862, 1722182059)
  | 11 => (487784, 79655026, 27846962, 15450598174)
  | 12 => (361140, 55322540, 18072860, 10134431840)
  | 13 => (194706, 24099348, 7916188, 3564468474)
  | 14 => (383394, 59872956, 19610370, 11174625374)
  | 15 => (182373, 20314517, 7742746, 2664654197)
  | 16 => (414258, 63718135, 22467406, 11627995379)
  | 17 => (223744, 27954928, 9821536, 4146890448)
  | 18 => (494802, 78655192, 29116274, 14764067010)
  | 19 => (256464, 34939216, 11437520, 5689552544)
  | 20 => (314265, 45709055, 15059380, 7942209835)
  | 21 => (493425, 78435225, 28994427, 14722882875)
  | 22 => (321789, 47451131, 15469885, 8369284079)
  | 23 => (410820, 67253120, 21119920, 13213871140)
  | 24 => (713900, 117271055, 51396510, 22335623805)
  | 25 => (495264, 86634086, 27077120, 18194899954)
  | 26 => (1044890, 225339290, 76041240, 57906843280)
  | 27 => (827475, 164010220, 55881465, 38701983760)
  | 28 => (1217280, 265353280, 96292930, 68426512960)
  | 29 => (1325394, 290762178, 109855536, 75141881808)
  | 30 => (1152000, 241264960, 90996920, 59536356160)
  | 31 => (623280, 105082411, 40291622, 20842890929)
  | 32 => (726312, 138728560, 46677192, 31585420808)
  | 33 => (1257121, 278752495, 100081813, 73183466113)
  | 34 => (359640, 52811580, 18566304, 9204077820)
  | 35 => (485645, 82625660, 26800265, 16817603450)
  | 36 => (568890, 98864850, 33955170, 20441440740)
  | 37 => (655080, 115898704, 41993128, 24263804072)
  | 38 => (538125, 93949450, 30981650, 19585755350)
  | 39 => (804760, 143575025, 58161730, 29956551735)
  | 40 => (881020, 158384921, 66965147, 33143633477)
  | 41 => (1226610, 271422270, 96332540, 71208887400)
  | _ => (1354941, 302019585, 112370853, 79431072063)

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
  | _ + 43 => unfold NUM_BANKS at hi; omega

end Koala7000.Anchor25QCert
