import ProximityPrize.SubmissionLower.Anchor25QCertBanks0
import ProximityPrize.SubmissionLower.Anchor25QCertBanks1
import ProximityPrize.SubmissionLower.Anchor25QCertBanks2
import ProximityPrize.SubmissionLower.Anchor25QCertBanks3
import ProximityPrize.SubmissionLower.Anchor25QCertBanks4
import ProximityPrize.SubmissionLower.Anchor25QCertBanks5
import ProximityPrize.SubmissionLower.Anchor25QCertBanks6
import ProximityPrize.SubmissionLower.Anchor25QCertBanks7
import ProximityPrize.SubmissionLower.Anchor25QCertBanks8
import ProximityPrize.SubmissionLower.Anchor25QCertBanks9
import ProximityPrize.SubmissionLower.Anchor25QCertBanks10
import ProximityPrize.SubmissionLower.Anchor25QCertBanks11
import ProximityPrize.SubmissionLower.Anchor25QCertBanks12
import ProximityPrize.SubmissionLower.Anchor25QCertBanks13
import ProximityPrize.SubmissionLower.Anchor25QCertBanks14
import ProximityPrize.SubmissionLower.Anchor25QCertBanks15
import ProximityPrize.SubmissionLower.Anchor25QCertBanks16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

namespace Koala7000.Anchor25QCert

def yTblLit (idx : Nat) : BTree Nat × BTree Nat :=
  match idx with
  | 0 => (yB133, yT133)
  | 1 => (yB142, yT142)
  | 2 => (yB132, yT132)
  | 3 => (yB164, yT164)
  | 4 => (yB199, yT199)
  | 5 => (yB199, yT199)
  | 6 => (yB111, yT111)
  | 7 => (yB158, yT158)
  | 8 => (yB235, yT235)
  | 9 => (yB235, yT235)
  | 10 => (yB147, yT147)
  | 11 => (yB235, yT235)
  | 12 => (yB158, yT158)
  | 13 => (yB116, yT116)
  | 14 => (yB235, yT235)
  | 15 => (yB132, yT132)
  | 16 => (yB141, yT141)
  | 17 => (yB127, yT127)
  | 18 => (yB78, yT78)
  | 19 => (yB90, yT90)
  | 20 => (yB129, yT129)
  | 21 => (yB97, yT97)
  | 22 => (yB116, yT116)
  | 23 => (yB97, yT97)
  | 24 => (yB228, yT228)
  | 25 => (yB163, yT163)
  | 26 => (yB98, yT98)
  | 27 => (yB30, yT30)
  | 28 => (yB120, yT120)
  | 29 => (yB83, yT83)
  | 30 => (yB164, yT164)
  | 31 => (yB73, yT73)
  | 32 => (yB32, yT32)
  | 33 => (yB93, yT93)
  | 34 => (yB115, yT115)
  | 35 => (yB0, yT0)
  | 36 => (yB66, yT66)
  | 37 => (yB33, yT33)
  | 38 => (yB79, yT79)
  | 39 => (yB103, yT103)
  | 40 => (yB170, yT170)
  | 41 => (yB67, yT67)
  | 42 => (yB15, yT15)
  | 43 => (yB193, yT193)
  | 44 => (yB95, yT95)
  | 45 => (yB66, yT66)
  | 46 => (yB23, yT23)
  | 47 => (yB21, yT21)
  | 48 => (yB2, yT2)
  | 49 => (yB51, yT51)
  | 50 => (yB7, yT7)
  | 51 => (yB193, yT193)
  | 52 => (yB166, yT166)
  | 53 => (yB227, yT227)
  | 54 => (yB199, yT199)
  | 55 => (yB56, yT56)
  | 56 => (yB200, yT200)
  | 57 => (yB57, yT57)
  | 58 => (yB142, yT142)
  | 59 => (yB55, yT55)
  | 60 => (yB90, yT90)
  | 61 => (yB50, yT50)
  | 62 => (yB58, yT58)
  | 63 => (yB159, yT159)
  | 64 => (yB176, yT176)
  | 65 => (yB158, yT158)
  | 66 => (yB66, yT66)
  | 67 => (yB110, yT110)
  | 68 => (yB111, yT111)
  | 69 => (yB36, yT36)
  | 70 => (yB67, yT67)
  | 71 => (yB111, yT111)
  | 72 => (yB40, yT40)
  | 73 => (yB48, yT48)
  | 74 => (yB67, yT67)
  | 75 => (yB132, yT132)
  | 76 => (yB84, yT84)
  | 77 => (yB49, yT49)
  | 78 => (yB106, yT106)
  | 79 => (yB175, yT175)
  | 80 => (yB199, yT199)
  | 81 => (yB65, yT65)
  | 82 => (yB71, yT71)
  | 83 => (yB39, yT39)
  | 84 => (yB67, yT67)
  | 85 => (yB5, yT5)
  | 86 => (yB158, yT158)
  | 87 => (yB220, yT220)
  | 88 => (yB63, yT63)
  | 89 => (yB137, yT137)
  | 90 => (yB99, yT99)
  | 91 => (yB89, yT89)
  | 92 => (yB117, yT117)
  | 93 => (yB67, yT67)
  | 94 => (yB93, yT93)
  | 95 => (yB115, yT115)
  | 96 => (yB159, yT159)
  | 97 => (yB109, yT109)
  | 98 => (yB149, yT149)
  | 99 => (yB18, yT18)
  | 100 => (yB11, yT11)
  | 101 => (yB8, yT8)
  | 102 => (yB158, yT158)
  | 103 => (yB116, yT116)
  | 104 => (yB246, yT246)
  | 105 => (yB86, yT86)
  | 106 => (yB27, yT27)
  | 107 => (yB25, yT25)
  | 108 => (yB37, yT37)
  | 109 => (yB72, yT72)
  | 110 => (yB17, yT17)
  | 111 => (yB155, yT155)
  | 112 => (yB133, yT133)
  | 113 => (yB179, yT179)
  | 114 => (yB75, yT75)
  | 115 => (yB162, yT162)
  | 116 => (yB11, yT11)
  | 117 => (yB41, yT41)
  | 118 => (yB82, yT82)
  | 119 => (yB38, yT38)
  | 120 => (yB94, yT94)
  | 121 => (yB46, yT46)
  | 122 => (yB90, yT90)
  | 123 => (yB99, yT99)
  | 124 => (yB19, yT19)
  | 125 => (yB12, yT12)
  | _ => (yB4, yT4)

theorem hyTblLit_eq : ∀ i < NUM_BANKS, yTblLit i = let bk := getBank i; buildWUTables bk.w bk.u := by
  intro i hi
  match i with
  | 0 => exact hyWU_133.symm
  | 1 => exact hyWU_142.symm
  | 2 => exact hyWU_132.symm
  | 3 => exact hyWU_164.symm
  | 4 => exact hyWU_199.symm
  | 5 => exact hyWU_199.symm
  | 6 => exact hyWU_111.symm
  | 7 => exact hyWU_158.symm
  | 8 => exact hyWU_235.symm
  | 9 => exact hyWU_235.symm
  | 10 => exact hyWU_147.symm
  | 11 => exact hyWU_235.symm
  | 12 => exact hyWU_158.symm
  | 13 => exact hyWU_116.symm
  | 14 => exact hyWU_235.symm
  | 15 => exact hyWU_132.symm
  | 16 => exact hyWU_141.symm
  | 17 => exact hyWU_127.symm
  | 18 => exact hyWU_78.symm
  | 19 => exact hyWU_90.symm
  | 20 => exact hyWU_129.symm
  | 21 => exact hyWU_97.symm
  | 22 => exact hyWU_116.symm
  | 23 => exact hyWU_97.symm
  | 24 => exact hyWU_228.symm
  | 25 => exact hyWU_163.symm
  | 26 => exact hyWU_98.symm
  | 27 => exact hyWU_30.symm
  | 28 => exact hyWU_120.symm
  | 29 => exact hyWU_83.symm
  | 30 => exact hyWU_164.symm
  | 31 => exact hyWU_73.symm
  | 32 => exact hyWU_32.symm
  | 33 => exact hyWU_93.symm
  | 34 => exact hyWU_115.symm
  | 35 => exact hyWU_0.symm
  | 36 => exact hyWU_66.symm
  | 37 => exact hyWU_33.symm
  | 38 => exact hyWU_79.symm
  | 39 => exact hyWU_103.symm
  | 40 => exact hyWU_170.symm
  | 41 => exact hyWU_67.symm
  | 42 => exact hyWU_15.symm
  | 43 => exact hyWU_193.symm
  | 44 => exact hyWU_95.symm
  | 45 => exact hyWU_66.symm
  | 46 => exact hyWU_23.symm
  | 47 => exact hyWU_21.symm
  | 48 => exact hyWU_2.symm
  | 49 => exact hyWU_51.symm
  | 50 => exact hyWU_7.symm
  | 51 => exact hyWU_193.symm
  | 52 => exact hyWU_166.symm
  | 53 => exact hyWU_227.symm
  | 54 => exact hyWU_199.symm
  | 55 => exact hyWU_56.symm
  | 56 => exact hyWU_200.symm
  | 57 => exact hyWU_57.symm
  | 58 => exact hyWU_142.symm
  | 59 => exact hyWU_55.symm
  | 60 => exact hyWU_90.symm
  | 61 => exact hyWU_50.symm
  | 62 => exact hyWU_58.symm
  | 63 => exact hyWU_159.symm
  | 64 => exact hyWU_176.symm
  | 65 => exact hyWU_158.symm
  | 66 => exact hyWU_66.symm
  | 67 => exact hyWU_110.symm
  | 68 => exact hyWU_111.symm
  | 69 => exact hyWU_36.symm
  | 70 => exact hyWU_67.symm
  | 71 => exact hyWU_111.symm
  | 72 => exact hyWU_40.symm
  | 73 => exact hyWU_48.symm
  | 74 => exact hyWU_67.symm
  | 75 => exact hyWU_132.symm
  | 76 => exact hyWU_84.symm
  | 77 => exact hyWU_49.symm
  | 78 => exact hyWU_106.symm
  | 79 => exact hyWU_175.symm
  | 80 => exact hyWU_199.symm
  | 81 => exact hyWU_65.symm
  | 82 => exact hyWU_71.symm
  | 83 => exact hyWU_39.symm
  | 84 => exact hyWU_67.symm
  | 85 => exact hyWU_5.symm
  | 86 => exact hyWU_158.symm
  | 87 => exact hyWU_220.symm
  | 88 => exact hyWU_63.symm
  | 89 => exact hyWU_137.symm
  | 90 => exact hyWU_99.symm
  | 91 => exact hyWU_89.symm
  | 92 => exact hyWU_117.symm
  | 93 => exact hyWU_67.symm
  | 94 => exact hyWU_93.symm
  | 95 => exact hyWU_115.symm
  | 96 => exact hyWU_159.symm
  | 97 => exact hyWU_109.symm
  | 98 => exact hyWU_149.symm
  | 99 => exact hyWU_18.symm
  | 100 => exact hyWU_11.symm
  | 101 => exact hyWU_8.symm
  | 102 => exact hyWU_158.symm
  | 103 => exact hyWU_116.symm
  | 104 => exact hyWU_246.symm
  | 105 => exact hyWU_86.symm
  | 106 => exact hyWU_27.symm
  | 107 => exact hyWU_25.symm
  | 108 => exact hyWU_37.symm
  | 109 => exact hyWU_72.symm
  | 110 => exact hyWU_17.symm
  | 111 => exact hyWU_155.symm
  | 112 => exact hyWU_133.symm
  | 113 => exact hyWU_179.symm
  | 114 => exact hyWU_75.symm
  | 115 => exact hyWU_162.symm
  | 116 => exact hyWU_11.symm
  | 117 => exact hyWU_41.symm
  | 118 => exact hyWU_82.symm
  | 119 => exact hyWU_38.symm
  | 120 => exact hyWU_94.symm
  | 121 => exact hyWU_46.symm
  | 122 => exact hyWU_90.symm
  | 123 => exact hyWU_99.symm
  | 124 => exact hyWU_19.symm
  | 125 => exact hyWU_12.symm
  | 126 => exact hyWU_4.symm
  | _ + 127 => unfold NUM_BANKS at hi; omega

private theorem hySt_0 : statsWU 230 75 33 = (282897, 37654541, 13644115, 5929893199) := by decide +kernel
private theorem hySt_1 : statsWU 200 73 33 = (229313, 26951596, 10747604, 3711728524) := by decide +kernel
private theorem hySt_2 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) := by decide +kernel
private theorem hySt_3 : statsWU 216 69 33 = (229585, 28623274, 10249878, 4229835042) := by decide +kernel
private theorem hySt_4 : statsWU 210 63 29 = (188475, 22665475, 7677235, 3248356475) := by decide +kernel
private theorem hySt_5 : statsWU 210 63 29 = (188475, 22665475, 7677235, 3248356475) := by decide +kernel
private theorem hySt_6 : statsWU 255 82 38 = (377325, 55584945, 19996990, 9697391145) := by decide +kernel
private theorem hySt_7 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hySt_8 : statsWU 195 58 25 = (147628, 16466931, 5503277, 2191091019) := by decide +kernel
private theorem hySt_9 : statsWU 195 58 25 = (147628, 16466931, 5503277, 2191091019) := by decide +kernel
private theorem hySt_10 : statsWU 246 72 34 = (288015, 40454050, 13446125, 6783481250) := by decide +kernel
private theorem hySt_11 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := by decide +kernel
private theorem hySt_12 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hySt_13 : statsWU 230 80 34 = (314195, 42181090, 16074905, 6662773110) := by decide +kernel
private theorem hySt_14 : statsWU 180 58 25 = (134368, 13974051, 4996862, 1722182059) := by decide +kernel
private theorem hySt_15 : statsWU 246 75 34 = (307965, 43471085, 14922355, 7300784155) := by decide +kernel
private theorem hySt_16 : statsWU 246 73 34 = (294700, 41461700, 13934130, 6956030200) := by decide +kernel
private theorem hySt_17 : statsWU 246 76 34 = (314545, 44472750, 15422435, 7472981180) := by decide +kernel
private theorem hySt_18 : statsWU 330 105 48 = (791497, 150691366, 53726050, 33995057614) := by decide +kernel
private theorem hySt_19 : statsWU 255 96 44 = (496080, 74675940, 30607800, 13129027500) := by decide +kernel
private theorem hySt_20 : statsWU 265 76 32 = (338580, 51102315, 16533858, 9223431525) := by decide +kernel
private theorem hySt_21 : statsWU 265 92 39 = (475200, 73487340, 27967880, 13370085540) := by decide +kernel
private theorem hySt_22 : statsWU 230 80 34 = (314195, 42181090, 16074905, 6662773110) := by decide +kernel
private theorem hySt_23 : statsWU 265 92 39 = (475200, 73487340, 27967880, 13370085540) := by decide +kernel
private theorem hySt_24 : statsWU 230 59 26 = (184977, 23928741, 7057359, 3735780039) := by decide +kernel
private theorem hySt_25 : statsWU 216 69 34 = (229950, 28668990, 10274880, 4236574020) := by decide +kernel
private theorem hySt_26 : statsWU 360 91 50 = (682111, 137908575, 40488855, 33662939955) := by decide +kernel
private theorem hySt_27 : statsWU 524 151 67 = (2598110, 775930320, 253936582, 276757887750) := by decide +kernel
private theorem hySt_28 : statsWU 280 78 35 = (383328, 60927636, 19351332, 11606281764) := by decide +kernel
private theorem hySt_29 : statsWU 303 102 46 = (677787, 119359273, 44562298, 24788193155) := by decide +kernel
private theorem hySt_30 : statsWU 216 69 33 = (229585, 28623274, 10249878, 4229835042) := by decide +kernel
private theorem hySt_31 : statsWU 360 108 48 = (917623, 189185766, 64033004, 46444684104) := by decide +kernel
private theorem hySt_32 : statsWU 466 149 64 = (2194075, 590242510, 210295670, 188011276180) := by decide +kernel
private theorem hySt_33 : statsWU 280 94 42 = (533286, 86750135, 32280100, 16648156533) := by decide +kernel
private theorem hySt_34 : statsWU 240 80 36 = (334665, 46617780, 17244294, 7667549220) := by decide +kernel
private theorem hySt_35 : statsWU 557 192 80 = (4228686, 1373294763, 519444144, 524594825379) := by decide +kernel
private theorem hySt_36 : statsWU 390 113 53 = (1101843, 245075796, 80856054, 65088180594) := by decide +kernel
private theorem hySt_37 : statsWU 433 149 61 = (1983721, 500664694, 188605581, 148694219196) := by decide +kernel
private theorem hySt_38 : statsWU 390 104 47 = (943776, 207917240, 63694840, 55065494408) := by decide +kernel
private theorem hySt_39 : statsWU 280 89 39 = (482460, 77922220, 27642520, 14918097040) := by decide +kernel
private theorem hySt_40 : statsWU 240 68 31 = (251712, 34359600, 11080464, 5614790928) := by decide +kernel
private theorem hySt_41 : statsWU 310 112 50 = (819315, 149055354, 58970433, 31780033614) := by decide +kernel
private theorem hySt_42 : statsWU 489 169 73 = (2910679, 830185946, 315908257, 278467803894) := by decide +kernel
private theorem hySt_43 : statsWU 192 64 29 = (173880, 19375830, 7164265, 2550511530) := by decide +kernel
private theorem hySt_44 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) := by decide +kernel
private theorem hySt_45 : statsWU 390 113 53 = (1101843, 245075796, 80856054, 65088180594) := by decide +kernel
private theorem hySt_46 : statsWU 473 162 70 = (2594979, 715043272, 270047222, 231902941736) := by decide +kernel
private theorem hySt_47 : statsWU 467 164 70 = (2603570, 710727395, 273691510, 227861957495) := by decide +kernel
private theorem hySt_48 : statsWU 532 183 77 = (3684759, 1142627213, 431912481, 416858194753) := by decide +kernel
private theorem hySt_49 : statsWU 370 130 55 = (1302336, 281678040, 108352440, 71566826520) := by decide +kernel
private theorem hySt_50 : statsWU 510 177 74 = (3295500, 980835700, 373198150, 343195572200) := by decide +kernel
private theorem hySt_51 : statsWU 240 64 29 = (225720, 30599190, 9359065, 4990317930) := by decide +kernel
private theorem hySt_52 : statsWU 216 69 31 = (227760, 28394704, 10127808, 4196140832) := by decide +kernel
private theorem hySt_53 : statsWU 217 59 27 = (174174, 21394912, 6656636, 3157341418) := by decide +kernel
private theorem hySt_54 : statsWU 224 63 29 = (203175, 25862725, 8290505, 3943997225) := by decide +kernel
private theorem hySt_55 : statsWU 396 126 55 = (1346688, 307667472, 109307576, 83274863952) := by decide +kernel
private theorem hySt_56 : statsWU 230 63 28 = (208278, 27139476, 8480934, 4245647154) := by decide +kernel
private theorem hySt_57 : statsWU 383 125 56 = (1282785, 284385920, 103462961, 74529902930) := by decide +kernel
private theorem hySt_58 : statsWU 200 73 33 = (229313, 26951596, 10747604, 3711728524) := by decide +kernel
private theorem hySt_59 : statsWU 385 126 56 = (1307181, 291410980, 106191855, 76779049970) := by decide +kernel
private theorem hySt_60 : statsWU 296 96 44 = (593865, 101664600, 36830370, 20591587560) := by decide +kernel
private theorem hySt_61 : statsWU 390 130 57 = (1399192, 316735651, 117065460, 84604636859) := by decide +kernel
private theorem hySt_62 : statsWU 366 125 55 = (1210692, 258036436, 97343960, 64761072096) := by decide +kernel
private theorem hySt_63 : statsWU 255 70 33 = (285532, 41262281, 12978735, 7155775269) := by decide +kernel
private theorem hySt_64 : statsWU 230 67 29 = (231075, 30326205, 9967985, 4754326005) := by decide +kernel
private theorem hySt_65 : statsWU 208 71 31 = (227632, 27566432, 10367088, 3934860528) := by decide +kernel
private theorem hySt_66 : statsWU 390 113 53 = (1101843, 245075796, 80856054, 65088180594) := by decide +kernel
private theorem hySt_67 : statsWU 265 84 35 = (403200, 61606650, 21680820, 11162561550) := by decide +kernel
private theorem hySt_68 : statsWU 303 82 38 = (461565, 79130025, 24577150, 16294408065) := by decide +kernel
private theorem hySt_69 : statsWU 442 144 63 = (1947008, 498015520, 180578976, 150591841504) := by decide +kernel
private theorem hySt_70 : statsWU 303 112 50 = (796824, 142150617, 57303362, 29660189391) := by decide +kernel
private theorem hySt_71 : statsWU 237 82 38 = (345735, 47798010, 18279430, 7777061370) := by decide +kernel
private theorem hySt_72 : statsWU 452 142 61 = (1942088, 505617781, 177475868, 156105032169) := by decide +kernel
private theorem hySt_73 : statsWU 416 132 58 = (1553175, 372636625, 132183305, 105935997125) := by decide +kernel
private theorem hySt_74 : statsWU 353 112 50 = (957474, 194924142, 69211012, 47029747716) := by decide +kernel
private theorem hySt_75 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) := by decide +kernel
private theorem hySt_76 : statsWU 358 101 45 = (808887, 164629262, 52874608, 40101839888) := by decide +kernel
private theorem hySt_77 : statsWU 414 131 58 = (1525917, 364209537, 128981139, 103030494335) := by decide +kernel
private theorem hySt_78 : statsWU 311 87 39 = (526260, 92953000, 29639000, 19667281900) := by decide +kernel
private theorem hySt_79 : statsWU 217 67 30 = (217341, 27104013, 9390024, 4018276389) := by decide +kernel
private theorem hySt_80 : statsWU 217 63 29 = (195825, 24238375, 7983870, 3584986475) := by decide +kernel
private theorem hySt_81 : statsWU 380 114 50 = (1074060, 233739545, 79027390, 60567318565) := by decide +kernel
private theorem hySt_82 : statsWU 320 110 44 = (801990, 149555055, 56079210, 32834524845) := by decide +kernel
private theorem hySt_83 : statsWU 435 142 62 = (1862595, 468998019, 170300298, 139585742289) := by decide +kernel
private theorem hySt_84 : statsWU 416 112 50 = (1159893, 272855457, 84214651, 77100237207) := by decide +kernel
private theorem hySt_85 : statsWU 521 179 75 = (3451350, 1047938920, 395512740, 374393559610) := by decide +kernel
private theorem hySt_86 : statsWU 209 71 31 = (228944, 27840640, 10428544, 3992170000) := by decide +kernel
private theorem hySt_87 : statsWU 240 60 28 = (201927, 27183266, 7874370, 4424732884) := by decide +kernel
private theorem hySt_88 : statsWU 398 116 53 = (1178496, 267687648, 88617897, 72566476704) := by decide +kernel
private theorem hySt_89 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) := by decide +kernel
private theorem hySt_90 : statsWU 274 90 42 = (484610, 76922356, 28192262, 14431690014) := by decide +kernel
private theorem hySt_91 : statsWU 303 97 43 = (618310, 108167950, 38656090, 22413962560) := by decide +kernel
private theorem hySt_92 : statsWU 255 79 37 = (353761, 51867245, 18091420, 9034736493) := by decide +kernel
private theorem hySt_93 : statsWU 340 112 50 = (915705, 180430299, 66115023, 41999799429) := by decide +kernel
private theorem hySt_94 : statsWU 303 94 42 = (585703, 102055899, 35539844, 21119745969) := by decide +kernel
private theorem hySt_95 : statsWU 240 80 36 = (334665, 46617780, 17244294, 7667549220) := by decide +kernel
private theorem hySt_96 : statsWU 220 70 33 = (240312, 30499921, 10878980, 4589721149) := by decide +kernel
private theorem hySt_97 : statsWU 296 84 39 = (469200, 79010060, 25568020, 15919626180) := by decide +kernel
private theorem hySt_98 : statsWU 230 72 32 = (263835, 34934009, 12240448, 5491903219) := by decide +kernel
private theorem hySt_99 : statsWU 480 166 71 = (2750976, 770253120, 292943400, 253622905920) := by decide +kernel
private theorem hySt_100 : statsWU 502 173 73 = (3112921, 911095548, 345002208, 313686814444) := by decide +kernel
private theorem hySt_101 : statsWU 511 176 74 = (3275400, 975757625, 369168450, 341959466975) := by decide +kernel
private theorem hySt_102 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) := by decide +kernel
private theorem hySt_103 : statsWU 265 80 34 = (371770, 56459690, 19106780, 10209738560) := by decide +kernel
private theorem hySt_104 : statsWU 224 55 26 = (159975, 20061945, 5722155, 3046718205) := by decide +kernel
private theorem hySt_105 : statsWU 330 100 45 = (723856, 136969140, 46796145, 30838387580) := by decide +kernel
private theorem hySt_106 : statsWU 459 160 68 = (2438460, 653580006, 250013312, 205878548934) := by decide +kernel
private theorem hySt_107 : statsWU 460 161 68 = (2467923, 663282142, 254400516, 209432399500) := by decide +kernel
private theorem hySt_108 : statsWU 443 143 63 = (1931040, 494458560, 178023360, 149793204960) := by decide +kernel
private theorem hySt_109 : statsWU 353 109 49 = (913475, 185330200, 64346775, 44664871000) := by decide +kernel
private theorem hySt_110 : statsWU 481 167 71 = (2783124, 781290768, 297914688, 257843212068) := by decide +kernel
private theorem hySt_111 : statsWU 224 71 34 = (252035, 32553745, 11583215, 4986878225) := by decide +kernel
private theorem hySt_112 : statsWU 220 75 33 = (268277, 34357731, 12920085, 5186341929) := by decide +kernel
private theorem hySt_113 : statsWU 255 66 31 = (256896, 36881760, 11020240, 6384340320) := by decide +kernel
private theorem hySt_114 : statsWU 353 107 47 = (879864, 178097552, 60743504, 42890708936) := by decide +kernel
private theorem hySt_115 : statsWU 230 70 30 = (249116, 32868060, 11204020, 5161378480) := by decide +kernel
private theorem hySt_116 : statsWU 503 173 73 = (3120395, 914854970, 345853985, 315577803710) := by decide +kernel
private theorem hySt_117 : statsWU 453 141 62 = (1932840, 503743800, 175850976, 155808764160) := by decide +kernel
private theorem hySt_118 : statsWU 330 102 47 = (752640, 142768864, 49694848, 32169164384) := by decide +kernel
private theorem hySt_119 : statsWU 417 143 59 = (1767150, 429326500, 161411840, 122778680950) := by decide +kernel
private theorem hySt_120 : statsWU 296 93 43 = (562122, 95839370, 33821656, 19385490388) := by decide +kernel
private theorem hySt_121 : statsWU 469 135 60 = (1865990, 498717700, 163043240, 159218934670) := by decide +kernel
private theorem hySt_122 : statsWU 320 96 44 = (651105, 119323140, 40472850, 26041989900) := by decide +kernel
private theorem hySt_123 : statsWU 254 90 42 = (442470, 65776326, 25675902, 11482163924) := by decide +kernel
private theorem hySt_124 : statsWU 477 166 70 = (2720365, 757556226, 289153322, 247962716020) := by decide +kernel
private theorem hySt_125 : statsWU 498 172 72 = (3045049, 884383977, 335183004, 302099657821) := by decide +kernel
private theorem hySt_126 : statsWU 521 180 75 = (3480192, 1057488966, 400704300, 377908810866) := by decide +kernel

def yStLit (idx : Nat) : Nat × Nat × Nat × Nat :=
  match idx with
  | 0 => (282897, 37654541, 13644115, 5929893199)
  | 1 => (229313, 26951596, 10747604, 3711728524)
  | 2 => (265335, 33580925, 12806080, 5003282935)
  | 3 => (229585, 28623274, 10249878, 4229835042)
  | 4 => (188475, 22665475, 7677235, 3248356475)
  | 5 => (188475, 22665475, 7677235, 3248356475)
  | 6 => (377325, 55584945, 19996990, 9697391145)
  | 7 => (230256, 28116160, 10490000, 4050029200)
  | 8 => (147628, 16466931, 5503277, 2191091019)
  | 9 => (147628, 16466931, 5503277, 2191091019)
  | 10 => (288015, 40454050, 13446125, 6783481250)
  | 11 => (134368, 13974051, 4996862, 1722182059)
  | 12 => (230256, 28116160, 10490000, 4050029200)
  | 13 => (314195, 42181090, 16074905, 6662773110)
  | 14 => (134368, 13974051, 4996862, 1722182059)
  | 15 => (307965, 43471085, 14922355, 7300784155)
  | 16 => (294700, 41461700, 13934130, 6956030200)
  | 17 => (314545, 44472750, 15422435, 7472981180)
  | 18 => (791497, 150691366, 53726050, 33995057614)
  | 19 => (496080, 74675940, 30607800, 13129027500)
  | 20 => (338580, 51102315, 16533858, 9223431525)
  | 21 => (475200, 73487340, 27967880, 13370085540)
  | 22 => (314195, 42181090, 16074905, 6662773110)
  | 23 => (475200, 73487340, 27967880, 13370085540)
  | 24 => (184977, 23928741, 7057359, 3735780039)
  | 25 => (229950, 28668990, 10274880, 4236574020)
  | 26 => (682111, 137908575, 40488855, 33662939955)
  | 27 => (2598110, 775930320, 253936582, 276757887750)
  | 28 => (383328, 60927636, 19351332, 11606281764)
  | 29 => (677787, 119359273, 44562298, 24788193155)
  | 30 => (229585, 28623274, 10249878, 4229835042)
  | 31 => (917623, 189185766, 64033004, 46444684104)
  | 32 => (2194075, 590242510, 210295670, 188011276180)
  | 33 => (533286, 86750135, 32280100, 16648156533)
  | 34 => (334665, 46617780, 17244294, 7667549220)
  | 35 => (4228686, 1373294763, 519444144, 524594825379)
  | 36 => (1101843, 245075796, 80856054, 65088180594)
  | 37 => (1983721, 500664694, 188605581, 148694219196)
  | 38 => (943776, 207917240, 63694840, 55065494408)
  | 39 => (482460, 77922220, 27642520, 14918097040)
  | 40 => (251712, 34359600, 11080464, 5614790928)
  | 41 => (819315, 149055354, 58970433, 31780033614)
  | 42 => (2910679, 830185946, 315908257, 278467803894)
  | 43 => (173880, 19375830, 7164265, 2550511530)
  | 44 => (553455, 94234350, 33011850, 19052229000)
  | 45 => (1101843, 245075796, 80856054, 65088180594)
  | 46 => (2594979, 715043272, 270047222, 231902941736)
  | 47 => (2603570, 710727395, 273691510, 227861957495)
  | 48 => (3684759, 1142627213, 431912481, 416858194753)
  | 49 => (1302336, 281678040, 108352440, 71566826520)
  | 50 => (3295500, 980835700, 373198150, 343195572200)
  | 51 => (225720, 30599190, 9359065, 4990317930)
  | 52 => (227760, 28394704, 10127808, 4196140832)
  | 53 => (174174, 21394912, 6656636, 3157341418)
  | 54 => (203175, 25862725, 8290505, 3943997225)
  | 55 => (1346688, 307667472, 109307576, 83274863952)
  | 56 => (208278, 27139476, 8480934, 4245647154)
  | 57 => (1282785, 284385920, 103462961, 74529902930)
  | 58 => (229313, 26951596, 10747604, 3711728524)
  | 59 => (1307181, 291410980, 106191855, 76779049970)
  | 60 => (593865, 101664600, 36830370, 20591587560)
  | 61 => (1399192, 316735651, 117065460, 84604636859)
  | 62 => (1210692, 258036436, 97343960, 64761072096)
  | 63 => (285532, 41262281, 12978735, 7155775269)
  | 64 => (231075, 30326205, 9967985, 4754326005)
  | 65 => (227632, 27566432, 10367088, 3934860528)
  | 66 => (1101843, 245075796, 80856054, 65088180594)
  | 67 => (403200, 61606650, 21680820, 11162561550)
  | 68 => (461565, 79130025, 24577150, 16294408065)
  | 69 => (1947008, 498015520, 180578976, 150591841504)
  | 70 => (796824, 142150617, 57303362, 29660189391)
  | 71 => (345735, 47798010, 18279430, 7777061370)
  | 72 => (1942088, 505617781, 177475868, 156105032169)
  | 73 => (1553175, 372636625, 132183305, 105935997125)
  | 74 => (957474, 194924142, 69211012, 47029747716)
  | 75 => (265335, 33580925, 12806080, 5003282935)
  | 76 => (808887, 164629262, 52874608, 40101839888)
  | 77 => (1525917, 364209537, 128981139, 103030494335)
  | 78 => (526260, 92953000, 29639000, 19667281900)
  | 79 => (217341, 27104013, 9390024, 4018276389)
  | 80 => (195825, 24238375, 7983870, 3584986475)
  | 81 => (1074060, 233739545, 79027390, 60567318565)
  | 82 => (801990, 149555055, 56079210, 32834524845)
  | 83 => (1862595, 468998019, 170300298, 139585742289)
  | 84 => (1159893, 272855457, 84214651, 77100237207)
  | 85 => (3451350, 1047938920, 395512740, 374393559610)
  | 86 => (228944, 27840640, 10428544, 3992170000)
  | 87 => (201927, 27183266, 7874370, 4424732884)
  | 88 => (1178496, 267687648, 88617897, 72566476704)
  | 89 => (314265, 45709055, 15059380, 7942209835)
  | 90 => (484610, 76922356, 28192262, 14431690014)
  | 91 => (618310, 108167950, 38656090, 22413962560)
  | 92 => (353761, 51867245, 18091420, 9034736493)
  | 93 => (915705, 180430299, 66115023, 41999799429)
  | 94 => (585703, 102055899, 35539844, 21119745969)
  | 95 => (334665, 46617780, 17244294, 7667549220)
  | 96 => (240312, 30499921, 10878980, 4589721149)
  | 97 => (469200, 79010060, 25568020, 15919626180)
  | 98 => (263835, 34934009, 12240448, 5491903219)
  | 99 => (2750976, 770253120, 292943400, 253622905920)
  | 100 => (3112921, 911095548, 345002208, 313686814444)
  | 101 => (3275400, 975757625, 369168450, 341959466975)
  | 102 => (230256, 28116160, 10490000, 4050029200)
  | 103 => (371770, 56459690, 19106780, 10209738560)
  | 104 => (159975, 20061945, 5722155, 3046718205)
  | 105 => (723856, 136969140, 46796145, 30838387580)
  | 106 => (2438460, 653580006, 250013312, 205878548934)
  | 107 => (2467923, 663282142, 254400516, 209432399500)
  | 108 => (1931040, 494458560, 178023360, 149793204960)
  | 109 => (913475, 185330200, 64346775, 44664871000)
  | 110 => (2783124, 781290768, 297914688, 257843212068)
  | 111 => (252035, 32553745, 11583215, 4986878225)
  | 112 => (268277, 34357731, 12920085, 5186341929)
  | 113 => (256896, 36881760, 11020240, 6384340320)
  | 114 => (879864, 178097552, 60743504, 42890708936)
  | 115 => (249116, 32868060, 11204020, 5161378480)
  | 116 => (3120395, 914854970, 345853985, 315577803710)
  | 117 => (1932840, 503743800, 175850976, 155808764160)
  | 118 => (752640, 142768864, 49694848, 32169164384)
  | 119 => (1767150, 429326500, 161411840, 122778680950)
  | 120 => (562122, 95839370, 33821656, 19385490388)
  | 121 => (1865990, 498717700, 163043240, 159218934670)
  | 122 => (651105, 119323140, 40472850, 26041989900)
  | 123 => (442470, 65776326, 25675902, 11482163924)
  | 124 => (2720365, 757556226, 289153322, 247962716020)
  | 125 => (3045049, 884383977, 335183004, 302099657821)
  | _ => (3480192, 1057488966, 400704300, 377908810866)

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
  | 92 => exact hySt_92.symm
  | 93 => exact hySt_93.symm
  | 94 => exact hySt_94.symm
  | 95 => exact hySt_95.symm
  | 96 => exact hySt_96.symm
  | 97 => exact hySt_97.symm
  | 98 => exact hySt_98.symm
  | 99 => exact hySt_99.symm
  | 100 => exact hySt_100.symm
  | 101 => exact hySt_101.symm
  | 102 => exact hySt_102.symm
  | 103 => exact hySt_103.symm
  | 104 => exact hySt_104.symm
  | 105 => exact hySt_105.symm
  | 106 => exact hySt_106.symm
  | 107 => exact hySt_107.symm
  | 108 => exact hySt_108.symm
  | 109 => exact hySt_109.symm
  | 110 => exact hySt_110.symm
  | 111 => exact hySt_111.symm
  | 112 => exact hySt_112.symm
  | 113 => exact hySt_113.symm
  | 114 => exact hySt_114.symm
  | 115 => exact hySt_115.symm
  | 116 => exact hySt_116.symm
  | 117 => exact hySt_117.symm
  | 118 => exact hySt_118.symm
  | 119 => exact hySt_119.symm
  | 120 => exact hySt_120.symm
  | 121 => exact hySt_121.symm
  | 122 => exact hySt_122.symm
  | 123 => exact hySt_123.symm
  | 124 => exact hySt_124.symm
  | 125 => exact hySt_125.symm
  | 126 => exact hySt_126.symm
  | _ + 127 => unfold NUM_BANKS at hi; omega


end Koala7000.Anchor25QCert
