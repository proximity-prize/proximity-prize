import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup1
import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup11
import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup14
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup16
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup19
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup33
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup36
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup9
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
  | 23 => (yB_u8, yT_u8)
  | 24 => (yB_u22, yT_u22)
  | 25 => (yB_u23, yT_u23)
  | 26 => (yB_u24, yT_u24)
  | 27 => (yB_u25, yT_u25)
  | 28 => (yB_u26, yT_u26)
  | 29 => (yB_u27, yT_u27)
  | 30 => (yB_u28, yT_u28)
  | 31 => (yB_u29, yT_u29)
  | 32 => (yB_u30, yT_u30)
  | 33 => (yB_u11, yT_u11)
  | 34 => (yB_u22, yT_u22)
  | 35 => (yB_u31, yT_u31)
  | 36 => (yB_u32, yT_u32)
  | 37 => (yB_u11, yT_u11)
  | 38 => (yB_u21, yT_u21)
  | 39 => (yB_u33, yT_u33)
  | 40 => (yB_u34, yT_u34)
  | 41 => (yB_u35, yT_u35)
  | 42 => (yB_u36, yT_u36)
  | 43 => (yB_u37, yT_u37)
  | 44 => (yB_u38, yT_u38)
  | 45 => (yB_u20, yT_u20)
  | 46 => (yB_u11, yT_u11)
  | 47 => (yB_u21, yT_u21)
  | 48 => (yB_u39, yT_u39)
  | 49 => (yB_u40, yT_u40)
  | 50 => (yB_u30, yT_u30)
  | 51 => (yB_u41, yT_u41)
  | 52 => (yB_u25, yT_u25)
  | 53 => (yB_u11, yT_u11)
  | 54 => (yB_u42, yT_u42)
  | 55 => (yB_u43, yT_u43)
  | 56 => (yB_u44, yT_u44)
  | 57 => (yB_u45, yT_u45)
  | 58 => (yB_u46, yT_u46)
  | 59 => (yB_u21, yT_u21)
  | 60 => (yB_u42, yT_u42)
  | 61 => (yB_u39, yT_u39)
  | 62 => (yB_u47, yT_u47)
  | 63 => (yB_u48, yT_u48)
  | 64 => (yB_u49, yT_u49)
  | 65 => (yB_u37, yT_u37)
  | 66 => (yB_u50, yT_u50)
  | 67 => (yB_u51, yT_u51)
  | 68 => (yB_u52, yT_u52)
  | 69 => (yB_u53, yT_u53)
  | 70 => (yB_u31, yT_u31)
  | 71 => (yB_u54, yT_u54)
  | 72 => (yB_u55, yT_u55)
  | 73 => (yB_u56, yT_u56)
  | 74 => (yB_u57, yT_u57)
  | 75 => (yB_u31, yT_u31)
  | 76 => (yB_u58, yT_u58)
  | 77 => (yB_u59, yT_u59)
  | 78 => (yB_u60, yT_u60)
  | 79 => (yB_u61, yT_u61)
  | 80 => (yB_u62, yT_u62)
  | 81 => (yB_u63, yT_u63)
  | 82 => (yB_u55, yT_u55)
  | 83 => (yB_u64, yT_u64)
  | 84 => (yB_u12, yT_u12)
  | 85 => (yB_u65, yT_u65)
  | 86 => (yB_u65, yT_u65)
  | 87 => (yB_u66, yT_u66)
  | 88 => (yB_u67, yT_u67)
  | 89 => (yB_u68, yT_u68)
  | 90 => (yB_u67, yT_u67)
  | _ => (yB_u69, yT_u69)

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
  | 23 => exact hyWU_8.symm
  | 24 => exact hyWU_22.symm
  | 25 => exact hyWU_23.symm
  | 26 => exact hyWU_24.symm
  | 27 => exact hyWU_25.symm
  | 28 => exact hyWU_26.symm
  | 29 => exact hyWU_27.symm
  | 30 => exact hyWU_28.symm
  | 31 => exact hyWU_29.symm
  | 32 => exact hyWU_30.symm
  | 33 => exact hyWU_11.symm
  | 34 => exact hyWU_22.symm
  | 35 => exact hyWU_31.symm
  | 36 => exact hyWU_32.symm
  | 37 => exact hyWU_11.symm
  | 38 => exact hyWU_21.symm
  | 39 => exact hyWU_33.symm
  | 40 => exact hyWU_34.symm
  | 41 => exact hyWU_35.symm
  | 42 => exact hyWU_36.symm
  | 43 => exact hyWU_37.symm
  | 44 => exact hyWU_38.symm
  | 45 => exact hyWU_20.symm
  | 46 => exact hyWU_11.symm
  | 47 => exact hyWU_21.symm
  | 48 => exact hyWU_39.symm
  | 49 => exact hyWU_40.symm
  | 50 => exact hyWU_30.symm
  | 51 => exact hyWU_41.symm
  | 52 => exact hyWU_25.symm
  | 53 => exact hyWU_11.symm
  | 54 => exact hyWU_42.symm
  | 55 => exact hyWU_43.symm
  | 56 => exact hyWU_44.symm
  | 57 => exact hyWU_45.symm
  | 58 => exact hyWU_46.symm
  | 59 => exact hyWU_21.symm
  | 60 => exact hyWU_42.symm
  | 61 => exact hyWU_39.symm
  | 62 => exact hyWU_47.symm
  | 63 => exact hyWU_48.symm
  | 64 => exact hyWU_49.symm
  | 65 => exact hyWU_37.symm
  | 66 => exact hyWU_50.symm
  | 67 => exact hyWU_51.symm
  | 68 => exact hyWU_52.symm
  | 69 => exact hyWU_53.symm
  | 70 => exact hyWU_31.symm
  | 71 => exact hyWU_54.symm
  | 72 => exact hyWU_55.symm
  | 73 => exact hyWU_56.symm
  | 74 => exact hyWU_57.symm
  | 75 => exact hyWU_31.symm
  | 76 => exact hyWU_58.symm
  | 77 => exact hyWU_59.symm
  | 78 => exact hyWU_60.symm
  | 79 => exact hyWU_61.symm
  | 80 => exact hyWU_62.symm
  | 81 => exact hyWU_63.symm
  | 82 => exact hyWU_55.symm
  | 83 => exact hyWU_64.symm
  | 84 => exact hyWU_12.symm
  | 85 => exact hyWU_65.symm
  | 86 => exact hyWU_65.symm
  | 87 => exact hyWU_66.symm
  | 88 => exact hyWU_67.symm
  | 89 => exact hyWU_68.symm
  | 90 => exact hyWU_67.symm
  | 91 => exact hyWU_69.symm
  | _ + 92 => unfold NUM_BANKS at hi; omega

private theorem hySt_0 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) := groupStats_191_71_32
private theorem hySt_1 : statsWU 269 73 36 = (328301, 49983300, 15593243, 9139861878) := groupStats_269_73_36
private theorem hySt_2 : statsWU 259 70 34 = (291375, 42692265, 13265280, 7515886035) := groupStats_259_70_34
private theorem hySt_3 : statsWU 191 55 25 = (132587, 14430221, 4712500, 1878510751) := groupStats_191_55_25
private theorem hySt_4 : statsWU 259 74 36 = (321789, 47451131, 15469885, 8369284079) := groupStats_259_74_36
private theorem hySt_5 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) := groupStats_284_88_43
private theorem hySt_6 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) := groupStats_269_77_38
private theorem hySt_7 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) := groupStats_217_68_31
private theorem hySt_8 : statsWU 360 99 47 = (792456, 161713600, 51026680, 39576442808) := groupStats_360_99_47
private theorem hySt_9 : statsWU 299 85 40 = (485645, 82625660, 26800265, 16817603450) := groupStats_299_85_40
private theorem hySt_10 : statsWU 300 92 43 = (561000, 96646550, 33436150, 19793054050) := groupStats_300_92_43
private theorem hySt_11 : statsWU 303 118 57 = (881020, 158384921, 66965147, 33143633477) := groupStats_303_118_57
private theorem hySt_12 : statsWU 275 118 57 = (780332, 129235745, 59065199, 24698377133) := groupStats_275_118_57
private theorem hySt_13 : statsWU 217 80 36 = (296370, 37848225, 15217212, 5657636145) := groupStats_217_80_36
private theorem hySt_14 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) := groupStats_274_79_36
private theorem hySt_15 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) := groupStats_223_65_29
private theorem hySt_16 : statsWU 191 60 27 = (154224, 16964878, 5963048, 2215853066) := groupStats_191_60_27
private theorem hySt_17 : statsWU 239 69 31 = (256464, 34939216, 11437520, 5689552544) := groupStats_239_69_31
private theorem hySt_18 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) := groupStats_191_66_30
private theorem hySt_19 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) := groupStats_267_84_38
private theorem hySt_20 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) := groupStats_223_83_38
private theorem hySt_21 : statsWU 383 116 54 = (1129590, 248065125, 84959490, 64808790585) := groupStats_383_116_54
private theorem hySt_22 : statsWU 377 112 54 = (1044890, 225339290, 76041240, 57906843280) := groupStats_377_112_54
private theorem hySt_23 : statsWU 306 99 47 = (655080, 115898704, 41993128, 24263804072) := groupStats_306_99_47
private theorem hySt_24 : statsWU 309 101 48 = (686637, 122837022, 44896299, 25979821560) := groupStats_309_101_48
private theorem hySt_25 : statsWU 239 88 40 = (393764, 55376076, 22267756, 9114865144) := groupStats_239_88_40
private theorem hySt_26 : statsWU 259 96 47 = (508800, 77620600, 31512912, 13848437000) := groupStats_259_96_47
private theorem hySt_27 : statsWU 373 116 58 = (1099996, 236039648, 82867152, 60121339604) := groupStats_373_116_58
private theorem hySt_28 : statsWU 383 120 56 = (1200420, 264739540, 93332636, 69259214960) := groupStats_383_120_56
private theorem hySt_29 : statsWU 289 100 48 = (623280, 105082411, 40291622, 20842890929) := groupStats_289_100_48
private theorem hySt_30 : statsWU 378 116 56 = (1116117, 242304017, 84062308, 62509977713) := groupStats_378_116_56
private theorem hySt_31 : statsWU 383 120 58 = (1204308, 265600713, 93789114, 69483978627) := groupStats_383_120_58
private theorem hySt_32 : statsWU 373 122 58 = (1200355, 259246000, 94859020, 66174259580) := groupStats_373_122_58
private theorem hySt_33 : statsWU 360 118 57 = (1085992, 226435625, 83047184, 55791946293) := groupStats_360_118_57
private theorem hySt_34 : statsWU 259 101 48 = (554337, 85197672, 36019949, 15243875010) := groupStats_259_101_48
private theorem hySt_35 : statsWU 383 122 56 = (1233537, 272614223, 97356323, 71369058275) := groupStats_383_122_56
private theorem hySt_36 : statsWU 305 100 47 = (663552, 117216936, 42927440, 24474067704) := groupStats_305_100_47
private theorem hySt_37 : statsWU 324 118 57 = (956536, 182096945, 72890108, 40591977933) := groupStats_324_118_57
private theorem hySt_38 : statsWU 324 112 54 = (872905, 164972555, 63235645, 36677874805) := groupStats_324_112_54
private theorem hySt_39 : statsWU 217 63 28 = (194706, 24099348, 7916188, 3564468474) := groupStats_217_63_28
private theorem hySt_40 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) := groupStats_255_74_34
private theorem hySt_41 : statsWU 336 97 44 = (701055, 134277750, 44044800, 30725503200) := groupStats_336_97_44
private theorem hySt_42 : statsWU 355 103 47 = (833112, 168697200, 55607664, 40788904968) := groupStats_355_103_47
private theorem hySt_43 : statsWU 346 104 50 = (827475, 164010220, 55881465, 38701983760) := groupStats_346_104_50
private theorem hySt_44 : statsWU 355 112 51 = (967200, 197880254, 70040308, 48001409794) := groupStats_355_112_51
private theorem hySt_45 : statsWU 373 116 54 = (1094940, 234950100, 82291440, 59844467760) := groupStats_373_116_54
private theorem hySt_46 : statsWU 377 118 57 = (1147124, 248993333, 87843581, 64117207713) := groupStats_377_118_57
private theorem hySt_47 : statsWU 346 112 54 = (944295, 188923900, 68551175, 44716424500) := groupStats_346_112_54
private theorem hySt_48 : statsWU 355 122 55 = (1123360, 232427944, 88323788, 56598710504) := groupStats_355_122_55
private theorem hySt_49 : statsWU 320 118 54 = (936650, 176415525, 71129960, 38866888775) := groupStats_320_118_54
private theorem hySt_50 : statsWU 383 122 58 = (1238705, 273761475, 97968320, 71668683255) := groupStats_383_122_58
private theorem hySt_51 : statsWU 300 93 43 = (571098, 98518706, 34375264, 20185283404) := groupStats_300_93_43
private theorem hySt_52 : statsWU 383 116 58 = (1134806, 249215233, 85553422, 65108585709) := groupStats_383_116_58
private theorem hySt_53 : statsWU 334 118 57 = (992496, 193945765, 75711518, 44496460793) := groupStats_334_118_57
private theorem hySt_54 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) := groupStats_274_91_43
private theorem hySt_55 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := groupStats_210_71_31
private theorem hySt_56 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := groupStats_180_58_25
private theorem hySt_57 : statsWU 259 90 44 = (454725, 68745255, 26456985, 12224374995) := groupStats_259_90_44
private theorem hySt_58 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) := groupStats_274_91_42
private theorem hySt_59 : statsWU 334 112 54 = (905355, 175664830, 65651795, 40201247130) := groupStats_334_112_54
private theorem hySt_60 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) := groupStats_274_91_43
private theorem hySt_61 : statsWU 336 122 55 = (1051008, 207394152, 82476576, 47934847912) := groupStats_336_122_55
private theorem hySt_62 : statsWU 346 92 44 = (663705, 129679725, 39749850, 30470876625) := groupStats_346_92_44
private theorem hySt_63 : statsWU 366 135 62 = (1396269, 300807003, 121385523, 75788729961) := groupStats_366_135_62
private theorem hySt_64 : statsWU 430 123 60 = (1442528, 353230016, 115474342, 103375864544) := groupStats_430_123_60
private theorem hySt_65 : statsWU 377 104 50 = (914430, 195487930, 61891900, 50103871180) := groupStats_377_104_50
private theorem hySt_66 : statsWU 466 142 69 = (2051280, 548529625, 189298550, 174371639925) := groupStats_466_142_69
private theorem hySt_67 : statsWU 466 148 70 = (2204337, 592534760, 211561753, 188679928238) := groupStats_466_148_70
private theorem hySt_68 : statsWU 440 143 70 = (1941353, 494199121, 180113297, 148740889739) := groupStats_440_143_70
private theorem hySt_69 : statsWU 360 128 62 = (1253637, 264283845, 103746909, 65369654763) := groupStats_360_128_62
private theorem hySt_70 : statsWU 421 122 56 = (1378659, 331025828, 109099653, 94897180208) := groupStats_421_122_56
private theorem hySt_71 : statsWU 466 142 71 = (2052864, 548954928, 189522288, 174506533488) := groupStats_466_142_71
private theorem hySt_72 : statsWU 299 81 38 = (445302, 75342982, 23437544, 15310500920) := groupStats_299_81_38
private theorem hySt_73 : statsWU 466 144 70 = (2103375, 563441800, 196771175, 179212051400) := groupStats_466_144_70
private theorem hySt_74 : statsWU 272 101 46 = (585620, 93845276, 38022812, 17584378840) := groupStats_272_101_46
private theorem hySt_75 : statsWU 387 122 56 = (1248813, 278503121, 98592463, 73639247549) := groupStats_387_122_56
private theorem hySt_76 : statsWU 360 122 59 = (1152000, 241264960, 90996920, 59536356160) := groupStats_360_122_59
private theorem hySt_77 : statsWU 306 89 40 = (538125, 93949450, 30981650, 19585755350) := groupStats_306_89_40
private theorem hySt_78 : statsWU 239 82 37 = (347852, 48440139, 18360251, 7944820379) := groupStats_239_82_37
private theorem hySt_79 : statsWU 255 91 41 = (450891, 67356975, 26382230, 11808733545) := groupStats_255_91_41
private theorem hySt_80 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) := groupStats_269_81_40
private theorem hySt_81 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) := groupStats_269_87_43
private theorem hySt_82 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) := groupStats_269_81_38
private theorem hySt_83 : statsWU 259 84 41 = (402864, 60346286, 21919170, 10696778554) := groupStats_259_84_41
private theorem hySt_84 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) := groupStats_255_80_36
private theorem hySt_85 : statsWU 239 75 34 = (297675, 40970615, 14411530, 6693128785) := groupStats_239_75_34
private theorem hySt_86 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) := groupStats_217_75_34
private theorem hySt_87 : statsWU 490 148 72 = (2343957, 658359625, 225531164, 219978807433) := groupStats_490_148_72
private theorem hySt_88 : statsWU 530 166 81 = (3159296, 964175885, 340713690, 348946914145) := groupStats_530_166_81
private theorem hySt_89 : statsWU 530 166 83 = (3161088, 964725132, 341009816, 349145230140) := groupStats_530_166_83
private theorem hySt_90 : statsWU 515 166 81 = (3053516, 908852945, 329028075, 320011041965) := groupStats_515_166_81
private theorem hySt_91 : statsWU 520 166 79 = (3083520, 925532960, 332064400, 328910410400) := groupStats_520_166_79

def yStLit (idx : Nat) : Nat × Nat × Nat × Nat :=
  match idx with
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | 1 => (328301, 49983300, 15593243, 9139861878)
  | 2 => (291375, 42692265, 13265280, 7515886035)
  | 3 => (132587, 14430221, 4712500, 1878510751)
  | 4 => (321789, 47451131, 15469885, 8369284079)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | 6 => (361140, 55322540, 18072860, 10134431840)
  | 7 => (223744, 27954928, 9821536, 4146890448)
  | 8 => (792456, 161713600, 51026680, 39576442808)
  | 9 => (485645, 82625660, 26800265, 16817603450)
  | 10 => (561000, 96646550, 33436150, 19793054050)
  | 11 => (881020, 158384921, 66965147, 33143633477)
  | 12 => (780332, 129235745, 59065199, 24698377133)
  | 13 => (296370, 37848225, 15217212, 5657636145)
  | 14 => (383394, 59872956, 19610370, 11174625374)
  | 15 => (212565, 27050330, 8920065, 4111949120)
  | 16 => (154224, 16964878, 5963048, 2215853066)
  | 17 => (256464, 34939216, 11437520, 5689552544)
  | 18 => (182373, 20314517, 7742746, 2664654197)
  | 19 => (414258, 63718135, 22467406, 11627995379)
  | 20 => (327405, 43027595, 17461470, 6612745295)
  | 21 => (1129590, 248065125, 84959490, 64808790585)
  | 22 => (1044890, 225339290, 76041240, 57906843280)
  | 23 => (655080, 115898704, 41993128, 24263804072)
  | 24 => (686637, 122837022, 44896299, 25979821560)
  | 25 => (393764, 55376076, 22267756, 9114865144)
  | 26 => (508800, 77620600, 31512912, 13848437000)
  | 27 => (1099996, 236039648, 82867152, 60121339604)
  | 28 => (1200420, 264739540, 93332636, 69259214960)
  | 29 => (623280, 105082411, 40291622, 20842890929)
  | 30 => (1116117, 242304017, 84062308, 62509977713)
  | 31 => (1204308, 265600713, 93789114, 69483978627)
  | 32 => (1200355, 259246000, 94859020, 66174259580)
  | 33 => (1085992, 226435625, 83047184, 55791946293)
  | 34 => (554337, 85197672, 36019949, 15243875010)
  | 35 => (1233537, 272614223, 97356323, 71369058275)
  | 36 => (663552, 117216936, 42927440, 24474067704)
  | 37 => (956536, 182096945, 72890108, 40591977933)
  | 38 => (872905, 164972555, 63235645, 36677874805)
  | 39 => (194706, 24099348, 7916188, 3564468474)
  | 40 => (314265, 45709055, 15059380, 7942209835)
  | 41 => (701055, 134277750, 44044800, 30725503200)
  | 42 => (833112, 168697200, 55607664, 40788904968)
  | 43 => (827475, 164010220, 55881465, 38701983760)
  | 44 => (967200, 197880254, 70040308, 48001409794)
  | 45 => (1094940, 234950100, 82291440, 59844467760)
  | 46 => (1147124, 248993333, 87843581, 64117207713)
  | 47 => (944295, 188923900, 68551175, 44716424500)
  | 48 => (1123360, 232427944, 88323788, 56598710504)
  | 49 => (936650, 176415525, 71129960, 38866888775)
  | 50 => (1238705, 273761475, 97968320, 71668683255)
  | 51 => (571098, 98518706, 34375264, 20185283404)
  | 52 => (1134806, 249215233, 85553422, 65108585709)
  | 53 => (992496, 193945765, 75711518, 44496460793)
  | 54 => (494802, 78655192, 29116274, 14764067010)
  | 55 => (230256, 28116160, 10490000, 4050029200)
  | 56 => (134368, 13974051, 4996862, 1722182059)
  | 57 => (454725, 68745255, 26456985, 12224374995)
  | 58 => (493425, 78435225, 28994427, 14722882875)
  | 59 => (905355, 175664830, 65651795, 40201247130)
  | 60 => (494802, 78655192, 29116274, 14764067010)
  | 61 => (1051008, 207394152, 82476576, 47934847912)
  | 62 => (663705, 129679725, 39749850, 30470876625)
  | 63 => (1396269, 300807003, 121385523, 75788729961)
  | 64 => (1442528, 353230016, 115474342, 103375864544)
  | 65 => (914430, 195487930, 61891900, 50103871180)
  | 66 => (2051280, 548529625, 189298550, 174371639925)
  | 67 => (2204337, 592534760, 211561753, 188679928238)
  | 68 => (1941353, 494199121, 180113297, 148740889739)
  | 69 => (1253637, 264283845, 103746909, 65369654763)
  | 70 => (1378659, 331025828, 109099653, 94897180208)
  | 71 => (2052864, 548954928, 189522288, 174506533488)
  | 72 => (445302, 75342982, 23437544, 15310500920)
  | 73 => (2103375, 563441800, 196771175, 179212051400)
  | 74 => (585620, 93845276, 38022812, 17584378840)
  | 75 => (1248813, 278503121, 98592463, 73639247549)
  | 76 => (1152000, 241264960, 90996920, 59536356160)
  | 77 => (538125, 93949450, 30981650, 19585755350)
  | 78 => (347852, 48440139, 18360251, 7944820379)
  | 79 => (450891, 67356975, 26382230, 11808733545)
  | 80 => (395199, 60910010, 20780809, 11178859510)
  | 81 => (448470, 69746820, 25283280, 12838141470)
  | 82 => (393822, 60696922, 20670884, 11139840140)
  | 83 => (402864, 60346286, 21919170, 10696778554)
  | 84 => (359640, 52811580, 18566304, 9204077820)
  | 85 => (297675, 40970615, 14411530, 6693128785)
  | 86 => (265335, 33580925, 12806080, 5003282935)
  | 87 => (2343957, 658359625, 225531164, 219978807433)
  | 88 => (3159296, 964175885, 340713690, 348946914145)
  | 89 => (3161088, 964725132, 341009816, 349145230140)
  | 90 => (3053516, 908852945, 329028075, 320011041965)
  | _ => (3083520, 925532960, 332064400, 328910410400)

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
  | 78 => exact hySt_78.symm
  | 79 => exact hySt_79.symm
  | 80 => exact hySt_80.symm
  | 81 => exact hySt_81.symm
  | 82 => exact hySt_82.symm
  | 83 => exact hySt_83.symm
  | 84 => exact hySt_84.symm
  | 85 => exact hySt_85.symm
  | 86 => exact hySt_86.symm
  | 87 => exact hySt_87.symm
  | 88 => exact hySt_88.symm
  | 89 => exact hySt_89.symm
  | 90 => exact hySt_90.symm
  | 91 => exact hySt_91.symm
  | _ + 92 => unfold NUM_BANKS at hi; omega

end Koala7000.Anchor25QCert
