import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_64_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData367
def tailRank_64_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData80
theorem rank_eq_64_31 : buildWUTables 64 31 = (baseRank_64_31, tailRank_64_31) := by decide +kernel
private theorem baseStats_64_31 : tailBase 64 31 = (34816, 1555024, 1281696, 75301296) := by decide +kernel
private theorem plateStats_64_31 : tailPlate 64 31 = (1088, 46224) := by decide +kernel
theorem groupStats_141_64_31 : statsWU 141 64 31 = (119680, 10253584, 4887168, 1009922672) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_142_64_31 : statsWU 142 64 31 = (120768, 10408080, 4933392, 1031861104) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_143_64_31 : statsWU 143 64 31 = (121856, 10563664, 4979616, 1054109616) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_144_64_31 : statsWU 144 64 31 = (122944, 10720336, 5025840, 1076670384) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_145_64_31 : statsWU 145 64 31 = (124032, 10878096, 5072064, 1099545584) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_146_64_31 : statsWU 146 64 31 = (125120, 11036944, 5118288, 1122737392) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_147_64_31 : statsWU 147 64 31 = (126208, 11196880, 5164512, 1146247984) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_157_64_31 : statsWU 157 64 31 = (137088, 12856080, 5626752, 1399365744) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_158_64_31 : statsWU 158 64 31 = (138176, 13027984, 5672976, 1426526576) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_159_64_31 : statsWU 159 64 31 = (139264, 13200976, 5719200, 1454032304) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_160_64_31 : statsWU 160 64 31 = (140352, 13375056, 5765424, 1481885104) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_161_64_31 : statsWU 161 64 31 = (141440, 13550224, 5811648, 1510087152) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_162_64_31 : statsWU 162 64 31 = (142528, 13726480, 5857872, 1538640624) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_171_64_31 : statsWU 171 64 31 = (152320, 15361744, 6273888, 1811794992) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_228_64_31 : statsWU 228 64 31 = (214336, 27764944, 8908656, 4309220656) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_263_64_31 : statsWU 263 64 31 = (252416, 37132624, 10526496, 6617554096) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)
theorem groupStats_264_64_31 : statsWU 264 64 31 = (253504, 37419856, 10572720, 6693383344) :=
  statsWU_of_cached (by decide) baseStats_64_31 plateStats_64_31 (by decide +kernel)

def baseRank_64_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData368
def tailRank_64_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData88
theorem rank_eq_64_32 : buildWUTables 64 32 = (baseRank_64_32, tailRank_64_32) := by decide +kernel
private theorem baseStats_64_32 : tailBase 64 32 = (34848, 1556544, 1283744, 75376224) := by decide +kernel
private theorem plateStats_64_32 : tailPlate 64 32 = (1089, 46288) := by decide +kernel
theorem groupStats_228_64_32 : statsWU 228 64 32 = (214533, 27790554, 8921264, 4313187054) :=
  statsWU_of_cached (by decide) baseStats_64_32 plateStats_64_32 (by decide +kernel)
theorem groupStats_246_64_32 : statsWU 246 64 32 = (234135, 32446029, 9754448, 5419389987) :=
  statsWU_of_cached (by decide) baseStats_64_32 plateStats_64_32 (by decide +kernel)
theorem groupStats_248_64_32 : statsWU 248 64 32 = (236313, 32985084, 9847024, 5552806644) :=
  statsWU_of_cached (by decide) baseStats_64_32 plateStats_64_32 (by decide +kernel)
theorem groupStats_263_64_32 : statsWU 263 64 32 = (252648, 37166844, 10541344, 6623642124) :=
  statsWU_of_cached (by decide) baseStats_64_32 plateStats_64_32 (by decide +kernel)
theorem groupStats_264_64_32 : statsWU 264 64 32 = (253737, 37454340, 10587632, 6699541068) :=
  statsWU_of_cached (by decide) baseStats_64_32 plateStats_64_32 (by decide +kernel)

def baseRank_64_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData368
def tailRank_64_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData88
theorem rank_eq_64_33 : buildWUTables 64 33 = (baseRank_64_33, tailRank_64_33) := by decide +kernel
private theorem baseStats_64_33 : tailBase 64 33 = (34848, 1556544, 1283744, 75376224) := by decide +kernel
private theorem plateStats_64_33 : tailPlate 64 33 = (1089, 46288) := by decide +kernel
theorem groupStats_228_64_33 : statsWU 228 64 33 = (214533, 27790554, 8921264, 4313187054) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)
theorem groupStats_251_64_33 : statsWU 251 64 33 = (239580, 33801834, 9985888, 5756996322) :=
  statsWU_of_cached (by decide) baseStats_64_33 plateStats_64_33 (by decide +kernel)

def baseRank_65_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData369
def tailRank_65_28 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData60
theorem rank_eq_65_28 : buildWUTables 65 28 = (baseRank_65_28, tailRank_65_28) := by decide +kernel
private theorem baseStats_65_28 : tailBase 65 28 = (35815, 1623246, 1323792, 79820064) := by decide +kernel
private theorem plateStats_65_28 : tailPlate 65 28 = (1102, 47183) := by decide +kernel
theorem groupStats_173_65_28 : statsWU 173 65 28 = (155933, 15917288, 6466739, 1899727882) :=
  statsWU_of_cached (by decide) baseStats_65_28 plateStats_65_28 (by decide +kernel)
theorem groupStats_174_65_28 : statsWU 174 65 28 = (157035, 16109036, 6513922, 1933092034) :=
  statsWU_of_cached (by decide) baseStats_65_28 plateStats_65_28 (by decide +kernel)

def baseRank_65_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData370
def tailRank_65_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData68
theorem rank_eq_65_29 : buildWUTables 65 29 = (baseRank_65_29, tailRank_65_29) := by decide +kernel
private theorem baseStats_65_29 : tailBase 65 29 = (36075, 1635770, 1339740, 80446880) := by decide +kernel
private theorem plateStats_65_29 : tailPlate 65 29 = (1110, 47675) := by decide +kernel
theorem groupStats_141_65_29 : statsWU 141 65 29 = (121545, 10439180, 5010715, 1029420290) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_142_65_29 : statsWU 142 65 29 = (122655, 10596800, 5058390, 1051802330) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_143_65_29 : statsWU 143 65 29 = (123765, 10755530, 5106065, 1074500720) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_144_65_29 : statsWU 144 65 29 = (124875, 10915370, 5153740, 1097517680) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_145_65_29 : statsWU 145 65 29 = (125985, 11076320, 5201415, 1120855430) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_146_65_29 : statsWU 146 65 29 = (127095, 11238380, 5249090, 1144516190) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_147_65_29 : statsWU 147 65 29 = (128205, 11401550, 5296765, 1168502180) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_148_65_29 : statsWU 148 65 29 = (129315, 11565830, 5344440, 1192815620) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_149_65_29 : statsWU 149 65 29 = (130425, 11731220, 5392115, 1217458730) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_154_65_29 : statsWU 154 65 29 = (135975, 12574820, 5630490, 1345697030) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_155_65_29 : statsWU 155 65 29 = (137085, 12746870, 5678165, 1372364780) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_156_65_29 : statsWU 156 65 29 = (138195, 12920030, 5725840, 1399377740) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_157_65_29 : statsWU 157 65 29 = (139305, 13094300, 5773515, 1426738130) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_158_65_29 : statsWU 158 65 29 = (140415, 13269680, 5821190, 1454448170) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_159_65_29 : statsWU 159 65 29 = (141525, 13446170, 5868865, 1482510080) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_160_65_29 : statsWU 160 65 29 = (142635, 13623770, 5916540, 1510926080) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_161_65_29 : statsWU 161 65 29 = (143745, 13802480, 5964215, 1539698390) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_162_65_29 : statsWU 162 65 29 = (144855, 13982300, 6011890, 1568829230) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_163_65_29 : statsWU 163 65 29 = (145965, 14163230, 6059565, 1598320820) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_168_65_29 : statsWU 168 65 29 = (151515, 15084530, 6297940, 1751267720) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_169_65_29 : statsWU 169 65 29 = (152625, 15272120, 6345615, 1782970430) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_170_65_29 : statsWU 170 65 29 = (153735, 15460820, 6393290, 1815049430) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_172_65_29 : statsWU 172 65 29 = (155955, 15841550, 6488640, 1880345180) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_173_65_29 : statsWU 173 65 29 = (157065, 16033580, 6536315, 1913566370) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_174_65_29 : statsWU 174 65 29 = (158175, 16226720, 6583990, 1947172730) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_175_65_29 : statsWU 175 65 29 = (159285, 16420970, 6631665, 1981166480) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_223_65_29 : statsWU 223 65 29 = (212565, 27050330, 8920065, 4111949120) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_260_65_29 : statsWU 260 65 29 = (253635, 36989270, 10684040, 6521854580) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_261_65_29 : statsWU 261 65 29 = (254745, 37278980, 10731715, 6597468890) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_262_65_29 : statsWU 262 65 29 = (255855, 37569800, 10779390, 6673663730) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_263_65_29 : statsWU 263 65 29 = (256965, 37861730, 10827065, 6750441320) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_264_65_29 : statsWU 264 65 29 = (258075, 38154770, 10874740, 6827803880) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_265_65_29 : statsWU 265 65 29 = (259185, 38448920, 10922415, 6905753630) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_266_65_29 : statsWU 266 65 29 = (260295, 38744180, 10970090, 6984292790) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)
theorem groupStats_267_65_29 : statsWU 267 65 29 = (261405, 39040550, 11017765, 7063423580) :=
  statsWU_of_cached (by decide) baseStats_65_29 plateStats_65_29 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_65_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData371
def tailRank_65_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData75
theorem rank_eq_65_30 : buildWUTables 65 30 = (baseRank_65_30, tailRank_65_30) := by decide +kernel
private theorem baseStats_65_30 : tailBase 65 30 = (36270, 1645170, 1351910, 80917440) := by decide +kernel
private theorem plateStats_65_30 : tailPlate 65 30 = (1116, 48050) := by decide +kernel
theorem groupStats_141_65_30 : statsWU 141 65 30 = (122202, 10496166, 5051760, 1035020436) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_142_65_30 : statsWU 142 65 30 = (123318, 10654638, 5099810, 1057523460) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_143_65_30 : statsWU 143 65 30 = (124434, 10814226, 5147860, 1080344544) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_144_65_30 : statsWU 144 65 30 = (125550, 10974930, 5195910, 1103485920) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_145_65_30 : statsWU 145 65 30 = (126666, 11136750, 5243960, 1126949820) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_146_65_30 : statsWU 146 65 30 = (127782, 11299686, 5292010, 1150738476) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_147_65_30 : statsWU 147 65 30 = (128898, 11463738, 5340060, 1174854120) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_148_65_30 : statsWU 148 65 30 = (130014, 11628906, 5388110, 1199298984) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_153_65_30 : statsWU 153 65 30 = (135594, 12471486, 5628360, 1326539724) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_154_65_30 : statsWU 154 65 30 = (136710, 12643350, 5676410, 1353006780) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_155_65_30 : statsWU 155 65 30 = (137826, 12816330, 5724460, 1379818680) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_156_65_30 : statsWU 156 65 30 = (138942, 12990426, 5772510, 1406977656) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_157_65_30 : statsWU 157 65 30 = (140058, 13165638, 5820560, 1434485940) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_158_65_30 : statsWU 158 65 30 = (141174, 13341966, 5868610, 1462345764) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_159_65_30 : statsWU 159 65 30 = (142290, 13519410, 5916660, 1490559360) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_160_65_30 : statsWU 160 65 30 = (143406, 13697970, 5964710, 1519128960) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_161_65_30 : statsWU 161 65 30 = (144522, 13877646, 6012760, 1548056796) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_162_65_30 : statsWU 162 65 30 = (145638, 14058438, 6060810, 1577345100) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_167_65_30 : statsWU 167 65 30 = (151218, 14979138, 6301060, 1729271760) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_171_65_30 : statsWU 171 65 30 = (155682, 15735786, 6493260, 1857529176) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_172_65_30 : statsWU 172 65 30 = (156798, 15927738, 6541310, 1890544920) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_174_65_30 : statsWU 174 65 30 = (159030, 16314990, 6637410, 1957733700) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_175_65_30 : statsWU 175 65 30 = (160146, 16510290, 6685460, 1991911200) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_176_65_30 : statsWU 176 65 30 = (161262, 16706706, 6733510, 2026480416) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_212_65_30 : statsWU 212 65 30 = (201438, 24520938, 8463310, 3550684200) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_259_65_30 : statsWU 259 65 30 = (253890, 36899610, 10721660, 6481701960) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_260_65_30 : statsWU 260 65 30 = (255006, 37189770, 10769710, 6557143560) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_261_65_30 : statsWU 261 65 30 = (256122, 37481046, 10817760, 6633166596) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_262_65_30 : statsWU 262 65 30 = (257238, 37773438, 10865810, 6709773300) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_263_65_30 : statsWU 263 65 30 = (258354, 38066946, 10913860, 6786965904) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_264_65_30 : statsWU 264 65 30 = (259470, 38361570, 10961910, 6864746640) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_265_65_30 : statsWU 265 65 30 = (260586, 38657310, 11009960, 6943117740) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)
theorem groupStats_266_65_30 : statsWU 266 65 30 = (261702, 38954166, 11058010, 7022081436) :=
  statsWU_of_cached (by decide) baseStats_65_30 plateStats_65_30 (by decide +kernel)

def baseRank_65_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData372
def tailRank_65_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData81
theorem rank_eq_65_31 : buildWUTables 65 31 = (baseRank_65_31, tailRank_65_31) := by decide +kernel
private theorem baseStats_65_31 : tailBase 65 31 = (36400, 1651440, 1360160, 81231360) := by decide +kernel
private theorem plateStats_65_31 : tailPlate 65 31 = (1120, 48304) := by decide +kernel
theorem groupStats_141_65_31 : statsWU 141 65 31 = (122640, 10534160, 5079568, 1038754080) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_142_65_31 : statsWU 142 65 31 = (123760, 10693200, 5127872, 1061337760) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_143_65_31 : statsWU 143 65 31 = (124880, 10853360, 5176176, 1084240640) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_144_65_31 : statsWU 144 65 31 = (126000, 11014640, 5224480, 1107464960) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_145_65_31 : statsWU 145 65 31 = (127120, 11177040, 5272784, 1131012960) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_146_65_31 : statsWU 146 65 31 = (128240, 11340560, 5321088, 1154886880) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_147_65_31 : statsWU 147 65 31 = (129360, 11505200, 5369392, 1179088960) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_148_65_31 : statsWU 148 65 31 = (130480, 11670960, 5417696, 1203621440) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_152_65_31 : statsWU 152 65 31 = (134960, 12345200, 5610912, 1305100160) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_153_65_31 : statsWU 153 65 31 = (136080, 12516560, 5659216, 1331318240) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_154_65_31 : statsWU 154 65 31 = (137200, 12689040, 5707520, 1357880160) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_155_65_31 : statsWU 155 65 31 = (138320, 12862640, 5755824, 1384788160) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_156_65_31 : statsWU 156 65 31 = (139440, 13037360, 5804128, 1412044480) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_157_65_31 : statsWU 157 65 31 = (140560, 13213200, 5852432, 1439651360) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_158_65_31 : statsWU 158 65 31 = (141680, 13390160, 5900736, 1467611040) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_159_65_31 : statsWU 159 65 31 = (142800, 13568240, 5949040, 1495925760) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_160_65_31 : statsWU 160 65 31 = (143920, 13747440, 5997344, 1524597760) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_161_65_31 : statsWU 161 65 31 = (145040, 13927760, 6045648, 1553629280) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_162_65_31 : statsWU 162 65 31 = (146160, 14109200, 6093952, 1583022560) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_174_65_31 : statsWU 174 65 31 = (159600, 16373840, 6673600, 1964774560) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_175_65_31 : statsWU 175 65 31 = (160720, 16569840, 6721904, 1999074560) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_176_65_31 : statsWU 176 65 31 = (161840, 16766960, 6770208, 2033767680) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_179_65_31 : statsWU 179 65 31 = (165200, 17365040, 6915120, 2140228160) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_258_65_31 : statsWU 258 65 31 = (253680, 36742160, 10731136, 6429827040) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_259_65_31 : statsWU 259 65 31 = (254800, 37032240, 10779440, 6504957760) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_260_65_31 : statsWU 260 65 31 = (255920, 37323440, 10827744, 6580669760) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_261_65_31 : statsWU 261 65 31 = (257040, 37615760, 10876048, 6656965280) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_262_65_31 : statsWU 262 65 31 = (258160, 37909200, 10924352, 6733846560) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_263_65_31 : statsWU 263 65 31 = (259280, 38203760, 10972656, 6811315840) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_264_65_31 : statsWU 264 65 31 = (260400, 38499440, 11020960, 6889375360) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)
theorem groupStats_265_65_31 : statsWU 265 65 31 = (261520, 38796240, 11069264, 6968027360) :=
  statsWU_of_cached (by decide) baseStats_65_31 plateStats_65_31 (by decide +kernel)

def baseRank_65_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_32 : buildWUTables 65 32 = (baseRank_65_32, tailRank_65_32) := by decide +kernel
private theorem baseStats_65_32 : tailBase 65 32 = (36465, 1654576, 1364352, 81388384) := by decide +kernel
private theorem plateStats_65_32 : tailPlate 65 32 = (1122, 48433) := by decide +kernel
theorem groupStats_258_65_32 : statsWU 258 65 32 = (254133, 36807958, 10760354, 6441320842) :=
  statsWU_of_cached (by decide) baseStats_65_32 plateStats_65_32 (by decide +kernel)
theorem groupStats_259_65_32 : statsWU 259 65 32 = (255255, 37098556, 10808787, 6516585724) :=
  statsWU_of_cached (by decide) baseStats_65_32 plateStats_65_32 (by decide +kernel)
theorem groupStats_260_65_32 : statsWU 260 65 32 = (256377, 37390276, 10857220, 6592432924) :=
  statsWU_of_cached (by decide) baseStats_65_32 plateStats_65_32 (by decide +kernel)
theorem groupStats_261_65_32 : statsWU 261 65 32 = (257499, 37683118, 10905653, 6668864686) :=
  statsWU_of_cached (by decide) baseStats_65_32 plateStats_65_32 (by decide +kernel)
theorem groupStats_262_65_32 : statsWU 262 65 32 = (258621, 37977082, 10954086, 6745883254) :=
  statsWU_of_cached (by decide) baseStats_65_32 plateStats_65_32 (by decide +kernel)
theorem groupStats_263_65_32 : statsWU 263 65 32 = (259743, 38272168, 11002519, 6823490872) :=
  statsWU_of_cached (by decide) baseStats_65_32 plateStats_65_32 (by decide +kernel)
theorem groupStats_264_65_32 : statsWU 264 65 32 = (260865, 38568376, 11050952, 6901689784) :=
  statsWU_of_cached (by decide) baseStats_65_32 plateStats_65_32 (by decide +kernel)

def baseRank_65_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_33 : buildWUTables 65 33 = (baseRank_65_33, tailRank_65_33) := by decide +kernel
private theorem baseStats_65_33 : tailBase 65 33 = (36465, 1654576, 1364352, 81388384) := by decide +kernel
private theorem plateStats_65_33 : tailPlate 65 33 = (1122, 48433) := by decide +kernel
theorem groupStats_240_65_33 : statsWU 240 65 33 = (233937, 31769056, 9888560, 5183571184) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_253_65_33 : statsWU 253 65 33 = (248523, 35371798, 10518189, 6073652662) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_258_65_33 : statsWU 258 65 33 = (254133, 36807958, 10760354, 6441320842) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_259_65_33 : statsWU 259 65 33 = (255255, 37098556, 10808787, 6516585724) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_260_65_33 : statsWU 260 65 33 = (256377, 37390276, 10857220, 6592432924) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_261_65_33 : statsWU 261 65 33 = (257499, 37683118, 10905653, 6668864686) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_262_65_33 : statsWU 262 65 33 = (258621, 37977082, 10954086, 6745883254) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)
theorem groupStats_263_65_33 : statsWU 263 65 33 = (259743, 38272168, 11002519, 6823490872) :=
  statsWU_of_cached (by decide) baseStats_65_33 plateStats_65_33 (by decide +kernel)

def baseRank_65_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_34 : buildWUTables 65 34 = (baseRank_65_34, tailRank_65_34) := by decide +kernel
private theorem baseStats_65_34 : tailBase 65 34 = (36465, 1654576, 1364352, 81388384) := by decide +kernel
private theorem plateStats_65_34 : tailPlate 65 34 = (1122, 48433) := by decide +kernel
theorem groupStats_240_65_34 : statsWU 240 65 34 = (233937, 31769056, 9888560, 5183571184) :=
  statsWU_of_cached (by decide) baseStats_65_34 plateStats_65_34 (by decide +kernel)
theorem groupStats_252_65_34 : statsWU 252 65 34 = (247401, 35087932, 10469756, 6001834564) :=
  statsWU_of_cached (by decide) baseStats_65_34 plateStats_65_34 (by decide +kernel)
theorem groupStats_258_65_34 : statsWU 258 65 34 = (254133, 36807958, 10760354, 6441320842) :=
  statsWU_of_cached (by decide) baseStats_65_34 plateStats_65_34 (by decide +kernel)
theorem groupStats_259_65_34 : statsWU 259 65 34 = (255255, 37098556, 10808787, 6516585724) :=
  statsWU_of_cached (by decide) baseStats_65_34 plateStats_65_34 (by decide +kernel)
theorem groupStats_260_65_34 : statsWU 260 65 34 = (256377, 37390276, 10857220, 6592432924) :=
  statsWU_of_cached (by decide) baseStats_65_34 plateStats_65_34 (by decide +kernel)
theorem groupStats_261_65_34 : statsWU 261 65 34 = (257499, 37683118, 10905653, 6668864686) :=
  statsWU_of_cached (by decide) baseStats_65_34 plateStats_65_34 (by decide +kernel)
theorem groupStats_262_65_34 : statsWU 262 65 34 = (258621, 37977082, 10954086, 6745883254) :=
  statsWU_of_cached (by decide) baseStats_65_34 plateStats_65_34 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_65_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_35 : buildWUTables 65 35 = (baseRank_65_35, tailRank_65_35) := by decide +kernel
private theorem baseStats_65_35 : tailBase 65 35 = (36465, 1654576, 1364352, 81388384) := by decide +kernel
private theorem plateStats_65_35 : tailPlate 65 35 = (1122, 48433) := by decide +kernel
theorem groupStats_240_65_35 : statsWU 240 65 35 = (233937, 31769056, 9888560, 5183571184) :=
  statsWU_of_cached (by decide) baseStats_65_35 plateStats_65_35 (by decide +kernel)
theorem groupStats_258_65_35 : statsWU 258 65 35 = (254133, 36807958, 10760354, 6441320842) :=
  statsWU_of_cached (by decide) baseStats_65_35 plateStats_65_35 (by decide +kernel)
theorem groupStats_259_65_35 : statsWU 259 65 35 = (255255, 37098556, 10808787, 6516585724) :=
  statsWU_of_cached (by decide) baseStats_65_35 plateStats_65_35 (by decide +kernel)
theorem groupStats_260_65_35 : statsWU 260 65 35 = (256377, 37390276, 10857220, 6592432924) :=
  statsWU_of_cached (by decide) baseStats_65_35 plateStats_65_35 (by decide +kernel)
theorem groupStats_261_65_35 : statsWU 261 65 35 = (257499, 37683118, 10905653, 6668864686) :=
  statsWU_of_cached (by decide) baseStats_65_35 plateStats_65_35 (by decide +kernel)

def baseRank_66_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData374
def tailRank_66_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData69
theorem rank_eq_66_29 : buildWUTables 66 29 = (baseRank_66_29, tailRank_66_29) := by decide +kernel
private theorem baseStats_66_29 : tailBase 66 29 = (37620, 1732135, 1416125, 86505575) := by decide +kernel
private theorem plateStats_66_29 : tailPlate 66 29 = (1140, 49655) := by decide +kernel
theorem groupStats_167_66_29 : statsWU 167 66 29 = (153900, 15278755, 6480935, 1765491875) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_169_66_29 : statsWU 169 66 29 = (156180, 15662935, 6580245, 1830226775) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_170_66_29 : statsWU 170 66 29 = (157320, 15856735, 6629900, 1863172775) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_184_66_29 : statsWU 184 66 29 = (173280, 18689635, 7325070, 2366271875) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_185_66_29 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)

def baseRank_66_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData375
def tailRank_66_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData76
theorem rank_eq_66_30 : buildWUTables 66 30 = (baseRank_66_30, tailRank_66_30) := by decide +kernel
private theorem baseStats_66_30 : tailBase 66 30 = (37851, 1743440, 1430650, 87080240) := by decide +kernel
private theorem plateStats_66_30 : tailPlate 66 30 = (1147, 50096) := by decide +kernel
theorem groupStats_141_66_30 : statsWU 141 66 30 = (125023, 10765742, 5237946, 1062840022) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_142_66_30 : statsWU 142 66 30 = (126170, 10928616, 5288042, 1085968130) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_143_66_30 : statsWU 143 66 30 = (127317, 11092637, 5338138, 1109423133) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_144_66_30 : statsWU 144 66 30 = (128464, 11257805, 5388234, 1133207325) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_145_66_30 : statsWU 145 66 30 = (129611, 11424120, 5438330, 1157323000) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_146_66_30 : statsWU 146 66 30 = (130758, 11591582, 5488426, 1181772452) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_147_66_30 : statsWU 147 66 30 = (131905, 11760191, 5538522, 1206557975) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_148_66_30 : statsWU 148 66 30 = (133052, 11929947, 5588618, 1231681863) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_149_66_30 : statsWU 149 66 30 = (134199, 12100850, 5638714, 1257146410) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_151_66_30 : statsWU 151 66 30 = (136493, 12446097, 5738906, 1309106657) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_152_66_30 : statsWU 152 66 30 = (137640, 12620441, 5789002, 1335606945) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_153_66_30 : statsWU 153 66 30 = (138787, 12795932, 5839098, 1362457068) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_154_66_30 : statsWU 154 66 30 = (139934, 12972570, 5889194, 1389659320) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_155_66_30 : statsWU 155 66 30 = (141081, 13150355, 5939290, 1417215995) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_156_66_30 : statsWU 156 66 30 = (142228, 13329287, 5989386, 1445129387) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_157_66_30 : statsWU 157 66 30 = (143375, 13509366, 6039482, 1473401790) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_158_66_30 : statsWU 158 66 30 = (144522, 13690592, 6089578, 1502035498) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_159_66_30 : statsWU 159 66 30 = (145669, 13872965, 6139674, 1531032805) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_160_66_30 : statsWU 160 66 30 = (146816, 14056485, 6189770, 1560396005) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_161_66_30 : statsWU 161 66 30 = (147963, 14241152, 6239866, 1590127392) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_162_66_30 : statsWU 162 66 30 = (149110, 14426966, 6289962, 1620229260) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_163_66_30 : statsWU 163 66 30 = (150257, 14613927, 6340058, 1650703903) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_167_66_30 : statsWU 167 66 30 = (154845, 15373241, 6540442, 1776376105) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_168_66_30 : statsWU 168 66 30 = (155992, 15565937, 6590538, 1808749033) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_169_66_30 : statsWU 169 66 30 = (157139, 15759780, 6640634, 1841508500) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_174_66_30 : statsWU 174 66 30 = (162874, 16746200, 6891114, 2011184210) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_175_66_30 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_176_66_30 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_177_66_30 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_178_66_30 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_180_66_30 : statsWU 180 66 30 = (169756, 17967755, 7191690, 2228030295) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_181_66_30 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_183_66_30 : statsWU 183 66 30 = (173197, 18594017, 7341978, 2342012273) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_184_66_30 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_185_66_30 : statsWU 185 66 30 = (175491, 19017260, 7442170, 2420101180) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_191_66_30 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_254_66_30 : statsWU 254 66 30 = (254634, 36428720, 10898794, 6282015770) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_255_66_30 : statsWU 255 66 30 = (255781, 36721205, 10948890, 6356599445) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_256_66_30 : statsWU 256 66 30 = (256928, 37014837, 10998986, 6431769237) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_257_66_30 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_258_66_30 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_259_66_30 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_260_66_30 : statsWU 260 66 30 = (261516, 38200835, 11199370, 6738355455) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_261_66_30 : statsWU 261 66 30 = (262663, 38500202, 11249466, 6816490242) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_262_66_30 : statsWU 262 66 30 = (263810, 38800716, 11299562, 6895224910) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_263_66_30 : statsWU 263 66 30 = (264957, 39102377, 11349658, 6974561753) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_264_66_30 : statsWU 264 66 30 = (266104, 39405185, 11399754, 7054503065) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_265_66_30 : statsWU 265 66 30 = (267251, 39709140, 11449850, 7135051140) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_266_66_30 : statsWU 266 66 30 = (268398, 40014242, 11499946, 7216208272) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_267_66_30 : statsWU 267 66 30 = (269545, 40320491, 11550042, 7297976755) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)

def baseRank_66_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData376
def tailRank_66_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData82
theorem rank_eq_66_31 : buildWUTables 66 31 = (baseRank_66_31, tailRank_66_31) := by decide +kernel
private theorem baseStats_66_31 : tailBase 66 31 = (38016, 1751520, 1441200, 87491040) := by decide +kernel
private theorem plateStats_66_31 : tailPlate 66 31 = (1152, 50416) := by decide +kernel
theorem groupStats_141_66_31 : statsWU 141 66 31 = (125568, 10813152, 5272816, 1067504352) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_142_66_31 : statsWU 142 66 31 = (126720, 10976736, 5323232, 1090733280) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_143_66_31 : statsWU 143 66 31 = (127872, 11141472, 5373648, 1114290528) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_144_66_31 : statsWU 144 66 31 = (129024, 11307360, 5424064, 1138178400) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_145_66_31 : statsWU 145 66 31 = (130176, 11474400, 5474480, 1162399200) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_146_66_31 : statsWU 146 66 31 = (131328, 11642592, 5524896, 1186955232) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_147_66_31 : statsWU 147 66 31 = (132480, 11811936, 5575312, 1211848800) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_148_66_31 : statsWU 148 66 31 = (133632, 11982432, 5625728, 1237082208) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_149_66_31 : statsWU 149 66 31 = (134784, 12154080, 5676144, 1262657760) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_151_66_31 : statsWU 151 66 31 = (137088, 12500832, 5776976, 1314844512) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_152_66_31 : statsWU 152 66 31 = (138240, 12675936, 5827392, 1341460320) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_153_66_31 : statsWU 153 66 31 = (139392, 12852192, 5877808, 1368427488) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_154_66_31 : statsWU 154 66 31 = (140544, 13029600, 5928224, 1395748320) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_155_66_31 : statsWU 155 66 31 = (141696, 13208160, 5978640, 1423425120) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_156_66_31 : statsWU 156 66 31 = (142848, 13387872, 6029056, 1451460192) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_157_66_31 : statsWU 157 66 31 = (144000, 13568736, 6079472, 1479855840) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_158_66_31 : statsWU 158 66 31 = (145152, 13750752, 6129888, 1508614368) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_159_66_31 : statsWU 159 66 31 = (146304, 13933920, 6180304, 1537738080) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_160_66_31 : statsWU 160 66 31 = (147456, 14118240, 6230720, 1567229280) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_161_66_31 : statsWU 161 66 31 = (148608, 14303712, 6281136, 1597090272) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_162_66_31 : statsWU 162 66 31 = (149760, 14490336, 6331552, 1627323360) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_163_66_31 : statsWU 163 66 31 = (150912, 14678112, 6381968, 1657930848) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_166_66_31 : statsWU 166 66 31 = (154368, 15248352, 6533216, 1752022752) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_167_66_31 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_168_66_31 : statsWU 168 66 31 = (156672, 15634272, 6634048, 1816664928) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_169_66_31 : statsWU 169 66 31 = (157824, 15828960, 6684464, 1849567200) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_174_66_31 : statsWU 174 66 31 = (163584, 16819680, 6936544, 2019982560) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_175_66_31 : statsWU 175 66 31 = (164736, 17021280, 6986960, 2055262560) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_176_66_31 : statsWU 176 66 31 = (165888, 17224032, 7037376, 2090946912) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_177_66_31 : statsWU 177 66 31 = (167040, 17427936, 7087792, 2127037920) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_178_66_31 : statsWU 178 66 31 = (168192, 17632992, 7138208, 2163537888) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_180_66_31 : statsWU 180 66 31 = (170496, 18046560, 7239040, 2237773920) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_181_66_31 : statsWU 181 66 31 = (171648, 18255072, 7289456, 2275514592) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_253_66_31 : statsWU 253 66 31 = (254592, 36295392, 10919408, 6235109088) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_254_66_31 : statsWU 254 66 31 = (255744, 36588000, 10969824, 6309431520) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_255_66_31 : statsWU 255 66 31 = (256896, 36881760, 11020240, 6384340320) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_256_66_31 : statsWU 256 66 31 = (258048, 37176672, 11070656, 6459837792) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_257_66_31 : statsWU 257 66 31 = (259200, 37472736, 11121072, 6535926240) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_258_66_31 : statsWU 258 66 31 = (260352, 37769952, 11171488, 6612607968) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_259_66_31 : statsWU 259 66 31 = (261504, 38068320, 11221904, 6689885280) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_260_66_31 : statsWU 260 66 31 = (262656, 38367840, 11272320, 6767760480) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_261_66_31 : statsWU 261 66 31 = (263808, 38668512, 11322736, 6846235872) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_262_66_31 : statsWU 262 66 31 = (264960, 38970336, 11373152, 6925313760) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_263_66_31 : statsWU 263 66 31 = (266112, 39273312, 11423568, 7004996448) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_264_66_31 : statsWU 264 66 31 = (267264, 39577440, 11473984, 7085286240) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_265_66_31 : statsWU 265 66 31 = (268416, 39882720, 11524400, 7166185440) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_266_66_31 : statsWU 266 66 31 = (269568, 40189152, 11574816, 7247696352) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)

def baseRank_66_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData377
def tailRank_66_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_66_32 : buildWUTables 66 32 = (baseRank_66_32, tailRank_66_32) := by decide +kernel
private theorem baseStats_66_32 : tailBase 66 32 = (38115, 1756370, 1447633, 87737650) := by decide +kernel
private theorem plateStats_66_32 : tailPlate 66 32 = (1155, 50611) := by decide +kernel
theorem groupStats_253_66_32 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_254_66_32 : statsWU 254 66 32 = (256410, 36683570, 11013112, 6325881100) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_255_66_32 : statsWU 255 66 32 = (257565, 36978095, 11063723, 6400984975) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_256_66_32 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_257_66_32 : statsWU 257 66 32 = (259875, 37570610, 11164945, 6552965650) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_258_66_32 : statsWU 258 66 32 = (261030, 37868600, 11215556, 6629847070) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_259_66_32 : statsWU 259 66 32 = (262185, 38167745, 11266167, 6707325625) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_260_66_32 : statsWU 260 66 32 = (263340, 38468045, 11316778, 6785403625) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_261_66_32 : statsWU 261 66 32 = (264495, 38769500, 11367389, 6864083380) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_262_66_32 : statsWU 262 66 32 = (265650, 39072110, 11418000, 6943367200) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_263_66_32 : statsWU 263 66 32 = (266805, 39375875, 11468611, 7023257395) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_264_66_32 : statsWU 264 66 32 = (267960, 39680795, 11519222, 7103756275) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_265_66_32 : statsWU 265 66 32 = (269115, 39986870, 11569833, 7184866150) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_66_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_33 : buildWUTables 66 33 = (baseRank_66_33, tailRank_66_33) := by decide +kernel
private theorem baseStats_66_33 : tailBase 66 33 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_33 : tailPlate 66 33 = (1156, 50677) := by decide +kernel
theorem groupStats_243_66_33 : statsWU 243 66 33 = (243916, 33549143, 10470317, 5542832439) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_252_66_33 : statsWU 252 66 33 = (254320, 36129335, 10926410, 6182789415) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_253_66_33 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_254_66_33 : statsWU 254 66 33 = (256632, 36715427, 11027764, 6331364315) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_255_66_33 : statsWU 255 66 33 = (257788, 37010207, 11078441, 6406533215) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_256_66_33 : statsWU 256 66 33 = (258944, 37306143, 11129118, 6482292831) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_257_66_33 : statsWU 257 66 33 = (260100, 37603235, 11179795, 6558645475) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_258_66_33 : statsWU 258 66 33 = (261256, 37901483, 11230472, 6635593459) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_259_66_33 : statsWU 259 66 33 = (262412, 38200887, 11281149, 6713139095) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_260_66_33 : statsWU 260 66 33 = (263568, 38501447, 11331826, 6791284695) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_261_66_33 : statsWU 261 66 33 = (264724, 38803163, 11382503, 6870032571) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_262_66_33 : statsWU 262 66 33 = (265880, 39106035, 11433180, 6949385035) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_263_66_33 : statsWU 263 66 33 = (267036, 39410063, 11483857, 7029344399) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_264_66_33 : statsWU 264 66 33 = (268192, 39715247, 11534534, 7109912975) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)

def baseRank_66_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_34 : buildWUTables 66 34 = (baseRank_66_34, tailRank_66_34) := by decide +kernel
private theorem baseStats_66_34 : tailBase 66 34 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_34 : tailPlate 66 34 = (1156, 50677) := by decide +kernel
theorem groupStats_241_66_34 : statsWU 241 66 34 = (241604, 32988483, 10368963, 5406871811) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_242_66_34 : statsWU 242 66 34 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_243_66_34 : statsWU 243 66 34 = (243916, 33549143, 10470317, 5542832439) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_252_66_34 : statsWU 252 66 34 = (254320, 36129335, 10926410, 6182789415) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_253_66_34 : statsWU 253 66 34 = (255476, 36421803, 10977087, 6256783819) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_254_66_34 : statsWU 254 66 34 = (256632, 36715427, 11027764, 6331364315) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_255_66_34 : statsWU 255 66 34 = (257788, 37010207, 11078441, 6406533215) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_256_66_34 : statsWU 256 66 34 = (258944, 37306143, 11129118, 6482292831) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_257_66_34 : statsWU 257 66 34 = (260100, 37603235, 11179795, 6558645475) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_258_66_34 : statsWU 258 66 34 = (261256, 37901483, 11230472, 6635593459) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_259_66_34 : statsWU 259 66 34 = (262412, 38200887, 11281149, 6713139095) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_260_66_34 : statsWU 260 66 34 = (263568, 38501447, 11331826, 6791284695) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_261_66_34 : statsWU 261 66 34 = (264724, 38803163, 11382503, 6870032571) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_262_66_34 : statsWU 262 66 34 = (265880, 39106035, 11433180, 6949385035) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)
theorem groupStats_263_66_34 : statsWU 263 66 34 = (267036, 39410063, 11483857, 7029344399) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)

def baseRank_66_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_35 : buildWUTables 66 35 = (baseRank_66_35, tailRank_66_35) := by decide +kernel
private theorem baseStats_66_35 : tailBase 66 35 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_35 : tailPlate 66 35 = (1156, 50677) := by decide +kernel
theorem groupStats_241_66_35 : statsWU 241 66 35 = (241604, 32988483, 10368963, 5406871811) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_242_66_35 : statsWU 242 66 35 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_252_66_35 : statsWU 252 66 35 = (254320, 36129335, 10926410, 6182789415) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_253_66_35 : statsWU 253 66 35 = (255476, 36421803, 10977087, 6256783819) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_254_66_35 : statsWU 254 66 35 = (256632, 36715427, 11027764, 6331364315) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_255_66_35 : statsWU 255 66 35 = (257788, 37010207, 11078441, 6406533215) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_256_66_35 : statsWU 256 66 35 = (258944, 37306143, 11129118, 6482292831) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_257_66_35 : statsWU 257 66 35 = (260100, 37603235, 11179795, 6558645475) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_258_66_35 : statsWU 258 66 35 = (261256, 37901483, 11230472, 6635593459) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_259_66_35 : statsWU 259 66 35 = (262412, 38200887, 11281149, 6713139095) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_260_66_35 : statsWU 260 66 35 = (263568, 38501447, 11331826, 6791284695) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_261_66_35 : statsWU 261 66 35 = (264724, 38803163, 11382503, 6870032571) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)
theorem groupStats_262_66_35 : statsWU 262 66 35 = (265880, 39106035, 11433180, 6949385035) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)

def baseRank_66_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_36 : buildWUTables 66 36 = (baseRank_66_36, tailRank_66_36) := by decide +kernel
private theorem baseStats_66_36 : tailBase 66 36 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_36 : tailPlate 66 36 = (1156, 50677) := by decide +kernel
theorem groupStats_241_66_36 : statsWU 241 66 36 = (241604, 32988483, 10368963, 5406871811) :=
  statsWU_of_cached (by decide) baseStats_66_36 plateStats_66_36 (by decide +kernel)
theorem groupStats_242_66_36 : statsWU 242 66 36 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_36 plateStats_66_36 (by decide +kernel)

def baseRank_66_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_37 : buildWUTables 66 37 = (baseRank_66_37, tailRank_66_37) := by decide +kernel
private theorem baseStats_66_37 : tailBase 66 37 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_37 : tailPlate 66 37 = (1156, 50677) := by decide +kernel
theorem groupStats_241_66_37 : statsWU 241 66 37 = (241604, 32988483, 10368963, 5406871811) :=
  statsWU_of_cached (by decide) baseStats_66_37 plateStats_66_37 (by decide +kernel)
theorem groupStats_242_66_37 : statsWU 242 66 37 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_37 plateStats_66_37 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_67_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData379
def tailRank_67_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData77
theorem rank_eq_67_30 : buildWUTables 67 30 = (baseRank_67_30, tailRank_67_30) := by decide +kernel
private theorem baseStats_67_30 : tailBase 67 30 = (39463, 1845337, 1511901, 93576197) := by decide +kernel
private theorem plateStats_67_30 : tailPlate 67 30 = (1178, 52173) := by decide +kernel
theorem groupStats_143_67_30 : statsWU 143 67 30 = (130169, 11369467, 5529222, 1138418611) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_144_67_30 : statsWU 144 67 30 = (131347, 11539099, 5581395, 1162845619) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_145_67_30 : statsWU 145 67 30 = (132525, 11709909, 5633568, 1187613069) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_146_67_30 : statsWU 146 67 30 = (133703, 11881897, 5685741, 1212723317) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_147_67_30 : statsWU 147 67 30 = (134881, 12055063, 5737914, 1238178719) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_148_67_30 : statsWU 148 67 30 = (136059, 12229407, 5790087, 1263981631) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_149_67_30 : statsWU 149 67 30 = (137237, 12404929, 5842260, 1290134409) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_150_67_30 : statsWU 150 67 30 = (138415, 12581629, 5894433, 1316639409) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_151_67_30 : statsWU 151 67 30 = (139593, 12759507, 5946606, 1343498987) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_152_67_30 : statsWU 152 67 30 = (140771, 12938563, 5998779, 1370715499) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_153_67_30 : statsWU 153 67 30 = (141949, 13118797, 6050952, 1398291301) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_154_67_30 : statsWU 154 67 30 = (143127, 13300209, 6103125, 1426228749) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_155_67_30 : statsWU 155 67 30 = (144305, 13482799, 6155298, 1454530199) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_156_67_30 : statsWU 156 67 30 = (145483, 13666567, 6207471, 1483198007) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_157_67_30 : statsWU 157 67 30 = (146661, 13851513, 6259644, 1512234529) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_158_67_30 : statsWU 158 67 30 = (147839, 14037637, 6311817, 1541642121) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_159_67_30 : statsWU 159 67 30 = (149017, 14224939, 6363990, 1571423139) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_160_67_30 : statsWU 160 67 30 = (150195, 14413419, 6416163, 1601579939) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_161_67_30 : statsWU 161 67 30 = (151373, 14603077, 6468336, 1632114877) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_162_67_30 : statsWU 162 67 30 = (152551, 14793913, 6520509, 1663030309) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_163_67_30 : statsWU 163 67 30 = (153729, 14985927, 6572682, 1694328591) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_164_67_30 : statsWU 164 67 30 = (154907, 15179119, 6624855, 1726012079) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_165_67_30 : statsWU 165 67 30 = (156085, 15373489, 6677028, 1758083129) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_166_67_30 : statsWU 166 67 30 = (157263, 15569037, 6729201, 1790544097) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_167_67_30 : statsWU 167 67 30 = (158441, 15765763, 6781374, 1823397339) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_168_67_30 : statsWU 168 67 30 = (159619, 15963667, 6833547, 1856645211) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_169_67_30 : statsWU 169 67 30 = (160797, 16162749, 6885720, 1890290069) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_170_67_30 : statsWU 170 67 30 = (161975, 16363009, 6937893, 1924334269) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_173_67_30 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_176_67_30 : statsWU 176 67 30 = (169043, 17589307, 7250931, 2137117587) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_177_67_30 : statsWU 177 67 30 = (170221, 17797813, 7303104, 2174023149) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_178_67_30 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_182_67_30 : statsWU 182 67 30 = (176111, 18858013, 7563969, 2364870929) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_184_67_30 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_185_67_30 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_190_67_30 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_249_67_30 : statsWU 249 67 30 = (255037, 35906029, 11059560, 6076760709) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_250_67_30 : statsWU 250 67 30 = (256215, 36200529, 11111733, 6150385709) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_251_67_30 : statsWU 251 67 30 = (257393, 36496207, 11163906, 6224600887) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_252_67_30 : statsWU 252 67 30 = (258571, 36793063, 11216079, 6299408599) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_253_67_30 : statsWU 253 67 30 = (259749, 37091097, 11268252, 6374811201) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_254_67_30 : statsWU 254 67 30 = (260927, 37390309, 11320425, 6450811049) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_255_67_30 : statsWU 255 67 30 = (262105, 37690699, 11372598, 6527410499) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_256_67_30 : statsWU 256 67 30 = (263283, 37992267, 11424771, 6604611907) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_257_67_30 : statsWU 257 67 30 = (264461, 38295013, 11476944, 6682417629) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_258_67_30 : statsWU 258 67 30 = (265639, 38598937, 11529117, 6760830021) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_259_67_30 : statsWU 259 67 30 = (266817, 38904039, 11581290, 6839851439) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)

def baseRank_67_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData380
def tailRank_67_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_67_31 : buildWUTables 67 31 = (baseRank_67_31, tailRank_67_31) := by decide +kernel
private theorem baseStats_67_31 : tailBase 67 31 = (39664, 1855328, 1524848, 94091888) := by decide +kernel
private theorem plateStats_67_31 : tailPlate 67 31 = (1184, 52560) := by decide +kernel
theorem groupStats_143_67_31 : statsWU 143 67 31 = (130832, 11427968, 5571968, 1144256080) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_144_67_31 : statsWU 144 67 31 = (132016, 11598464, 5624528, 1168807504) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_145_67_31 : statsWU 145 67 31 = (133200, 11770144, 5677088, 1193701104) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_146_67_31 : statsWU 146 67 31 = (134384, 11943008, 5729648, 1218939248) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_147_67_31 : statsWU 147 67 31 = (135568, 12117056, 5782208, 1244524304) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_148_67_31 : statsWU 148 67 31 = (136752, 12292288, 5834768, 1270458640) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_149_67_31 : statsWU 149 67 31 = (137936, 12468704, 5887328, 1296744624) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_150_67_31 : statsWU 150 67 31 = (139120, 12646304, 5939888, 1323384624) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_151_67_31 : statsWU 151 67 31 = (140304, 12825088, 5992448, 1350381008) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_152_67_31 : statsWU 152 67 31 = (141488, 13005056, 6045008, 1377736144) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_153_67_31 : statsWU 153 67 31 = (142672, 13186208, 6097568, 1405452400) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_154_67_31 : statsWU 154 67 31 = (143856, 13368544, 6150128, 1433532144) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_155_67_31 : statsWU 155 67 31 = (145040, 13552064, 6202688, 1461977744) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_156_67_31 : statsWU 156 67 31 = (146224, 13736768, 6255248, 1490791568) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_157_67_31 : statsWU 157 67 31 = (147408, 13922656, 6307808, 1519975984) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_158_67_31 : statsWU 158 67 31 = (148592, 14109728, 6360368, 1549533360) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_159_67_31 : statsWU 159 67 31 = (149776, 14297984, 6412928, 1579466064) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_160_67_31 : statsWU 160 67 31 = (150960, 14487424, 6465488, 1609776464) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_161_67_31 : statsWU 161 67 31 = (152144, 14678048, 6518048, 1640466928) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_162_67_31 : statsWU 162 67 31 = (153328, 14869856, 6570608, 1671539824) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_163_67_31 : statsWU 163 67 31 = (154512, 15062848, 6623168, 1702997520) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_164_67_31 : statsWU 164 67 31 = (155696, 15257024, 6675728, 1734842384) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_165_67_31 : statsWU 165 67 31 = (156880, 15452384, 6728288, 1767076784) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_166_67_31 : statsWU 166 67 31 = (158064, 15648928, 6780848, 1799703088) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_167_67_31 : statsWU 167 67 31 = (159248, 15846656, 6833408, 1832723664) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_168_67_31 : statsWU 168 67 31 = (160432, 16045568, 6885968, 1866140880) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_169_67_31 : statsWU 169 67 31 = (161616, 16245664, 6938528, 1899957104) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_170_67_31 : statsWU 170 67 31 = (162800, 16446944, 6991088, 1934174704) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_172_67_31 : statsWU 172 67 31 = (165168, 16853056, 7096208, 2003823504) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_173_67_31 : statsWU 173 67 31 = (166352, 17057888, 7148768, 2039259440) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_176_67_31 : statsWU 176 67 31 = (169904, 17679488, 7306448, 2148041808) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_177_67_31 : statsWU 177 67 31 = (171088, 17889056, 7359008, 2185135344) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_178_67_31 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_248_67_31 : statsWU 248 67 31 = (255152, 35794688, 11090768, 6034341840) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_249_67_31 : statsWU 249 67 31 = (256336, 36089504, 11143328, 6107751024) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_250_67_31 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_251_67_31 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_252_67_31 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_253_67_31 : statsWU 253 67 31 = (261072, 37280608, 11353568, 6407319600) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_254_67_31 : statsWU 254 67 31 = (262256, 37581344, 11406128, 6483706544) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_255_67_31 : statsWU 255 67 31 = (263440, 37883264, 11458688, 6560696144) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_256_67_31 : statsWU 256 67 31 = (264624, 38186368, 11511248, 6638290768) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_257_67_31 : statsWU 257 67 31 = (265808, 38490656, 11563808, 6716492784) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_258_67_31 : statsWU 258 67 31 = (266992, 38796128, 11616368, 6795304560) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)

def baseRank_67_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData381
def tailRank_67_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData91
theorem rank_eq_67_32 : buildWUTables 67 32 = (baseRank_67_32, tailRank_67_32) := by decide +kernel
private theorem baseStats_67_32 : tailBase 67 32 = (39798, 1861992, 1533620, 94435902) := by decide +kernel
private theorem plateStats_67_32 : tailPlate 67 32 = (1188, 52822) := by decide +kernel
theorem groupStats_248_67_32 : statsWU 248 67 32 = (256014, 35916012, 11147224, 6054754266) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_249_67_32 : statsWU 249 67 32 = (257202, 36211824, 11200046, 6128411454) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_250_67_32 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_251_67_32 : statsWU 251 67 32 = (259578, 36807012, 11305690, 6277506642) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_252_67_32 : statsWU 252 67 32 = (260766, 37106388, 11358512, 6352949394) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_253_67_32 : statsWU 253 67 32 = (261954, 37406952, 11411334, 6428992086) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_254_67_32 : statsWU 254 67 32 = (263142, 37708704, 11464156, 6505637094) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_255_67_32 : statsWU 255 67 32 = (264330, 38011644, 11516978, 6582886794) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_256_67_32 : statsWU 256 67 32 = (265518, 38315772, 11569800, 6660743562) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_257_67_32 : statsWU 257 67 32 = (266706, 38621088, 11622622, 6739209774) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)

def baseRank_67_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_33 : buildWUTables 67 33 = (baseRank_67_33, tailRank_67_33) := by decide +kernel
private theorem baseStats_67_33 : tailBase 67 33 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_33 : tailPlate 67 33 = (1190, 52955) := by decide +kernel
theorem groupStats_247_67_33 : statsWU 247 67 33 = (255255, 35681555, 11122930, 5991770785) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_248_67_33 : statsWU 248 67 33 = (256445, 35976675, 11175885, 6064960545) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_249_67_33 : statsWU 249 67 33 = (257635, 36272985, 11228840, 6138741735) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_250_67_33 : statsWU 250 67 33 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_251_67_33 : statsWU 251 67 33 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_252_67_33 : statsWU 252 67 33 = (261205, 37169055, 11387705, 6363657685) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_253_67_33 : statsWU 253 67 33 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_254_67_33 : statsWU 254 67 33 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_255_67_33 : statsWU 255 67 33 = (264775, 38075835, 11546570, 6593982185) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_256_67_33 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)

def baseRank_67_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_34 : buildWUTables 67 34 = (baseRank_67_34, tailRank_67_34) := by decide +kernel
private theorem baseStats_67_34 : tailBase 67 34 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_34 : tailPlate 67 34 = (1190, 52955) := by decide +kernel
theorem groupStats_247_67_34 : statsWU 247 67 34 = (255255, 35681555, 11122930, 5991770785) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_248_67_34 : statsWU 248 67 34 = (256445, 35976675, 11175885, 6064960545) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_249_67_34 : statsWU 249 67 34 = (257635, 36272985, 11228840, 6138741735) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_250_67_34 : statsWU 250 67 34 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_251_67_34 : statsWU 251 67 34 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_252_67_34 : statsWU 252 67 34 = (261205, 37169055, 11387705, 6363657685) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_253_67_34 : statsWU 253 67 34 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_254_67_34 : statsWU 254 67 34 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_255_67_34 : statsWU 255 67 34 = (264775, 38075835, 11546570, 6593982185) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_256_67_34 : statsWU 256 67 34 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_67_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_35 : buildWUTables 67 35 = (baseRank_67_35, tailRank_67_35) := by decide +kernel
private theorem baseStats_67_35 : tailBase 67 35 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_35 : tailPlate 67 35 = (1190, 52955) := by decide +kernel
theorem groupStats_247_67_35 : statsWU 247 67 35 = (255255, 35681555, 11122930, 5991770785) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_248_67_35 : statsWU 248 67 35 = (256445, 35976675, 11175885, 6064960545) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_249_67_35 : statsWU 249 67 35 = (257635, 36272985, 11228840, 6138741735) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_250_67_35 : statsWU 250 67 35 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_251_67_35 : statsWU 251 67 35 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_252_67_35 : statsWU 252 67 35 = (261205, 37169055, 11387705, 6363657685) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_253_67_35 : statsWU 253 67 35 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_254_67_35 : statsWU 254 67 35 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_255_67_35 : statsWU 255 67 35 = (264775, 38075835, 11546570, 6593982185) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_256_67_35 : statsWU 256 67 35 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)

def baseRank_67_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_36 : buildWUTables 67 36 = (baseRank_67_36, tailRank_67_36) := by decide +kernel
private theorem baseStats_67_36 : tailBase 67 36 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_36 : tailPlate 67 36 = (1190, 52955) := by decide +kernel
theorem groupStats_253_67_36 : statsWU 253 67 36 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_36 plateStats_67_36 (by decide +kernel)

def baseRank_67_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_37 : buildWUTables 67 37 = (baseRank_67_37, tailRank_67_37) := by decide +kernel
private theorem baseStats_67_37 : tailBase 67 37 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_37 : tailPlate 67 37 = (1190, 52955) := by decide +kernel
theorem groupStats_253_67_37 : statsWU 253 67 37 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_37 plateStats_67_37 (by decide +kernel)

def baseRank_68_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData383
def tailRank_68_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_68_31 : buildWUTables 68 31 = (baseRank_68_31, tailRank_68_31) := by decide +kernel
private theorem baseStats_68_31 : tailBase 68 31 = (41344, 1962928, 1611136, 101045648) := by decide +kernel
private theorem plateStats_68_31 : tailPlate 68 31 = (1216, 54736) := by decide +kernel
theorem groupStats_145_68_31 : statsWU 145 68 31 = (136192, 12064240, 5880544, 1224915408) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_146_68_31 : statsWU 146 68 31 = (137408, 12241776, 5935280, 1250835664) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_147_68_31 : statsWU 147 68 31 = (138624, 12420528, 5990016, 1277112208) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_148_68_31 : statsWU 148 68 31 = (139840, 12600496, 6044752, 1303747472) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_153_68_31 : statsWU 153 68 31 = (145920, 13518576, 6318432, 1442389712) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_154_68_31 : statsWU 154 68 31 = (147136, 13705840, 6373168, 1471228368) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_155_68_31 : statsWU 155 68 31 = (148352, 13894320, 6427904, 1500442768) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_156_68_31 : statsWU 156 68 31 = (149568, 14084016, 6482640, 1530035344) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_157_68_31 : statsWU 157 68 31 = (150784, 14274928, 6537376, 1560008528) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_158_68_31 : statsWU 158 68 31 = (152000, 14467056, 6592112, 1590364752) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_159_68_31 : statsWU 159 68 31 = (153216, 14660400, 6646848, 1621106448) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_160_68_31 : statsWU 160 68 31 = (154432, 14854960, 6701584, 1652236048) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_161_68_31 : statsWU 161 68 31 = (155648, 15050736, 6756320, 1683755984) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_162_68_31 : statsWU 162 68 31 = (156864, 15247728, 6811056, 1715668688) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_163_68_31 : statsWU 163 68 31 = (158080, 15445936, 6865792, 1747976592) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_164_68_31 : statsWU 164 68 31 = (159296, 15645360, 6920528, 1780682128) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_165_68_31 : statsWU 165 68 31 = (160512, 15846000, 6975264, 1813787728) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_166_68_31 : statsWU 166 68 31 = (161728, 16047856, 7030000, 1847295824) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_167_68_31 : statsWU 167 68 31 = (162944, 16250928, 7084736, 1881208848) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_168_68_31 : statsWU 168 68 31 = (164160, 16455216, 7139472, 1915529232) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_169_68_31 : statsWU 169 68 31 = (165376, 16660720, 7194208, 1950259408) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_170_68_31 : statsWU 170 68 31 = (166592, 16867440, 7248944, 1985401808) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_171_68_31 : statsWU 171 68 31 = (167808, 17075376, 7303680, 2020958864) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_172_68_31 : statsWU 172 68 31 = (169024, 17284528, 7358416, 2056933008) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_173_68_31 : statsWU 173 68 31 = (170240, 17494896, 7413152, 2093326672) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_174_68_31 : statsWU 174 68 31 = (171456, 17706480, 7467888, 2130142288) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_175_68_31 : statsWU 175 68 31 = (172672, 17919280, 7522624, 2167382288) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_176_68_31 : statsWU 176 68 31 = (173888, 18133296, 7577360, 2205049104) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_179_68_31 : statsWU 179 68 31 = (177536, 18782640, 7741568, 2320634768) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_188_68_31 : statsWU 188 68 31 = (188480, 20796336, 8234192, 2691227792) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_217_68_31 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_244_68_31 : statsWU 244 68 31 = (256576, 35539120, 11299408, 5900830608) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_245_68_31 : statsWU 245 68 31 = (257792, 35837040, 11354144, 5973821008) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_246_68_31 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_247_68_31 : statsWU 247 68 31 = (260224, 36436528, 11463616, 6121595408) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_248_68_31 : statsWU 248 68 31 = (261440, 36738096, 11518352, 6196384272) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_267_68_31 : statsWU 267 68 31 = (284544, 42698928, 12558336, 7734972048) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_268_68_31 : statsWU 268 68 31 = (285760, 43024816, 12613072, 7822310032) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)

def baseRank_68_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData384
def tailRank_68_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData92
theorem rank_eq_68_32 : buildWUTables 68 32 = (baseRank_68_32, tailRank_68_32) := by decide +kernel
private theorem baseStats_68_32 : tailBase 68 32 = (41514, 1971508, 1622346, 101495218) := by decide +kernel
private theorem plateStats_68_32 : tailPlate 68 32 = (1221, 55066) := by decide +kernel
theorem groupStats_243_68_32 : statsWU 243 68 32 = (256410, 35387836, 11313962, 5852434522) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_244_68_32 : statsWU 244 68 32 = (257631, 35685760, 11369028, 5925127978) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_245_68_32 : statsWU 245 68 32 = (258852, 35984905, 11424094, 5998418503) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_246_68_32 : statsWU 246 68 32 = (260073, 36285271, 11479160, 6072308539) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_266_68_32 : statsWU 266 68 32 = (284493, 42549001, 12580480, 7679767249) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_267_68_32 : statsWU 267 68 32 = (285714, 42875008, 12635546, 7766811118) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_68_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData385
def tailRank_68_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData99
theorem rank_eq_68_33 : buildWUTables 68 33 = (baseRank_68_33, tailRank_68_33) := by decide +kernel
private theorem baseStats_68_33 : tailBase 68 33 = (41616, 1976658, 1629178, 101765094) := by decide +kernel
private theorem plateStats_68_33 : tailPlate 68 33 = (1224, 55267) := by decide +kernel
theorem groupStats_242_68_33 : statsWU 242 68 33 = (255816, 35177658, 11300903, 5794558494) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_243_68_33 : statsWU 243 68 33 = (257040, 35475090, 11356170, 5866834470) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_244_68_33 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_245_68_33 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_266_68_33 : statsWU 266 68 33 = (285192, 42653850, 12627311, 7698656958) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)

def baseRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_34 : buildWUTables 68 34 = (baseRank_68_34, tailRank_68_34) := by decide +kernel
private theorem baseStats_68_34 : tailBase 68 34 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_34 : tailPlate 68 34 = (1225, 55335) := by decide +kernel
theorem groupStats_242_68_34 : statsWU 242 68 34 = (256025, 35206500, 11315115, 5799299450) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_243_68_34 : statsWU 243 68 34 = (257250, 35504175, 11370450, 5871634475) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_244_68_34 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_245_68_34 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_252_68_34 : statsWU 252 68 34 = (268275, 38238375, 11868465, 6549789575) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_263_68_34 : statsWU 263 68 34 = (281750, 41714925, 12477150, 7446874225) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)

def baseRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_35 : buildWUTables 68 35 = (baseRank_68_35, tailRank_68_35) := by decide +kernel
private theorem baseStats_68_35 : tailBase 68 35 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_35 : tailPlate 68 35 = (1225, 55335) := by decide +kernel
theorem groupStats_242_68_35 : statsWU 242 68 35 = (256025, 35206500, 11315115, 5799299450) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_243_68_35 : statsWU 243 68 35 = (257250, 35504175, 11370450, 5871634475) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_244_68_35 : statsWU 244 68 35 = (258475, 35803075, 11425785, 5944566075) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_245_68_35 : statsWU 245 68 35 = (259700, 36103200, 11481120, 6018096700) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_247_68_35 : statsWU 247 68 35 = (262150, 36707125, 11591790, 6166964825) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)

def baseRank_68_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_36 : buildWUTables 68 36 = (baseRank_68_36, tailRank_68_36) := by decide +kernel
private theorem baseStats_68_36 : tailBase 68 36 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_36 : tailPlate 68 36 = (1225, 55335) := by decide +kernel
theorem groupStats_247_68_36 : statsWU 247 68 36 = (262150, 36707125, 11591790, 6166964825) :=
  statsWU_of_cached (by decide) baseStats_68_36 plateStats_68_36 (by decide +kernel)

def baseRank_68_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_37 : buildWUTables 68 37 = (baseRank_68_37, tailRank_68_37) := by decide +kernel
private theorem baseStats_68_37 : tailBase 68 37 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_37 : tailPlate 68 37 = (1225, 55335) := by decide +kernel
theorem groupStats_247_68_37 : statsWU 247 68 37 = (262150, 36707125, 11591790, 6166964825) :=
  statsWU_of_cached (by decide) baseStats_68_37 plateStats_68_37 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_69_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData387
def tailRank_69_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData85
theorem rank_eq_69_31 : buildWUTables 69 31 = (baseRank_69_31, tailRank_69_31) := by decide +kernel
private theorem baseStats_69_31 : tailBase 69 31 = (43056, 2074384, 1700096, 108364256) := by decide +kernel
private theorem plateStats_69_31 : tailPlate 69 31 = (1248, 56944) := by decide +kernel
theorem groupStats_155_69_31 : statsWU 155 69 31 = (151632, 14234896, 6654224, 1538816864) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_156_69_31 : statsWU 156 69 31 = (152880, 14429584, 6711168, 1569188192) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_157_69_31 : statsWU 157 69 31 = (154128, 14625520, 6768112, 1599950144) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_160_69_31 : statsWU 160 69 31 = (157872, 15220816, 6938944, 1694604704) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_161_69_31 : statsWU 161 69 31 = (159120, 15421744, 6995888, 1726954112) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_162_69_31 : statsWU 162 69 31 = (160368, 15623920, 7052832, 1759706624) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_163_69_31 : statsWU 163 69 31 = (161616, 15827344, 7109776, 1792864736) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_164_69_31 : statsWU 164 69 31 = (162864, 16032016, 7166720, 1826430944) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_165_69_31 : statsWU 165 69 31 = (164112, 16237936, 7223664, 1860407744) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_166_69_31 : statsWU 166 69 31 = (165360, 16445104, 7280608, 1894797632) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_167_69_31 : statsWU 167 69 31 = (166608, 16653520, 7337552, 1929603104) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_168_69_31 : statsWU 168 69 31 = (167856, 16863184, 7394496, 1964826656) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_169_69_31 : statsWU 169 69 31 = (169104, 17074096, 7451440, 2000470784) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_170_69_31 : statsWU 170 69 31 = (170352, 17286256, 7508384, 2036537984) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_171_69_31 : statsWU 171 69 31 = (171600, 17499664, 7565328, 2073030752) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_172_69_31 : statsWU 172 69 31 = (172848, 17714320, 7622272, 2109951584) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_173_69_31 : statsWU 173 69 31 = (174096, 17930224, 7679216, 2147302976) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_174_69_31 : statsWU 174 69 31 = (175344, 18147376, 7736160, 2185087424) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_175_69_31 : statsWU 175 69 31 = (176592, 18365776, 7793104, 2223307424) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_176_69_31 : statsWU 176 69 31 = (177840, 18585424, 7850048, 2261965472) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_177_69_31 : statsWU 177 69 31 = (179088, 18806320, 7906992, 2301064064) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_178_69_31 : statsWU 178 69 31 = (180336, 19028464, 7963936, 2340605696) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_179_69_31 : statsWU 179 69 31 = (181584, 19251856, 8020880, 2380592864) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_239_69_31 : statsWU 239 69 31 = (256464, 34939216, 11437520, 5689552544) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_263_69_31 : statsWU 263 69 31 = (286416, 42472144, 12804176, 7585519136) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_264_69_31 : statsWU 264 69 31 = (287664, 42801616, 12861120, 7672499744) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_265_69_31 : statsWU 265 69 31 = (288912, 43132336, 12918064, 7760140544) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_266_69_31 : statsWU 266 69 31 = (290160, 43464304, 12975008, 7848444032) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_267_69_31 : statsWU 267 69 31 = (291408, 43797520, 13031952, 7937412704) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_268_69_31 : statsWU 268 69 31 = (292656, 44131984, 13088896, 8027049056) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem groupStats_269_69_31 : statsWU 269 69 31 = (293904, 44467696, 13145840, 8117355584) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)

def baseRank_69_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData388
def tailRank_69_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData93
theorem rank_eq_69_32 : buildWUTables 69 32 = (baseRank_69_32, tailRank_69_32) := by decide +kernel
private theorem baseStats_69_32 : tailBase 69 32 = (43263, 2084984, 1713844, 108927874) := by decide +kernel
private theorem plateStats_69_32 : tailPlate 69 32 = (1254, 57343) := by decide +kernel
theorem groupStats_175_69_32 : statsWU 175 69 32 = (177441, 18454700, 7849545, 2234039038) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_244_69_32 : statsWU 244 69 32 = (263967, 36625160, 11806212, 6084157618) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_262_69_32 : statsWU 262 69 32 = (286539, 42347162, 12838386, 7535292688) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_263_69_32 : statsWU 263 69 32 = (287793, 42676964, 12895729, 7622030614) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_264_69_32 : statsWU 264 69 32 = (289047, 43008020, 12953072, 7709429398) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_265_69_32 : statsWU 265 69 32 = (290301, 43340330, 13010415, 7797491548) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_266_69_32 : statsWU 266 69 32 = (291555, 43673894, 13067758, 7886219572) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_267_69_32 : statsWU 267 69 32 = (292809, 44008712, 13125101, 7975615978) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)
theorem groupStats_268_69_32 : statsWU 268 69 32 = (294063, 44344784, 13182444, 8065683274) :=
  statsWU_of_cached (by decide) baseStats_69_32 plateStats_69_32 (by decide +kernel)

def baseRank_69_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData389
def tailRank_69_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData100
theorem rank_eq_69_33 : buildWUTables 69 33 = (baseRank_69_33, tailRank_69_33) := by decide +kernel
private theorem baseStats_69_33 : tailBase 69 33 = (43401, 2092054, 1723154, 109303846) := by decide +kernel
private theorem plateStats_69_33 : tailPlate 69 33 = (1258, 57613) := by decide +kernel
theorem groupStats_175_69_33 : statsWU 175 69 33 = (178007, 18513986, 7887745, 2241193674) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)
theorem groupStats_261_69_33 : statsWU 261 69 33 = (286195, 42153064, 12842463, 7473003072) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)
theorem groupStats_262_69_33 : statsWU 262 69 33 = (287453, 42482660, 12900076, 7559357224) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)
theorem groupStats_263_69_33 : statsWU 263 69 33 = (288711, 42813514, 12957689, 7646371826) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)
theorem groupStats_264_69_33 : statsWU 264 69 33 = (289969, 43145626, 13015302, 7734049394) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)
theorem groupStats_265_69_33 : statsWU 265 69 33 = (291227, 43478996, 13072915, 7822392444) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)
theorem groupStats_266_69_33 : statsWU 266 69 33 = (292485, 43813624, 13130528, 7911403492) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)
theorem groupStats_267_69_33 : statsWU 267 69 33 = (293743, 44149510, 13188141, 8001085054) :=
  statsWU_of_cached (by decide) baseStats_69_33 plateStats_69_33 (by decide +kernel)

def baseRank_69_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_34 : buildWUTables 69 34 = (baseRank_69_34, tailRank_69_34) := by decide +kernel
private theorem baseStats_69_34 : tailBase 69 34 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_34 : tailPlate 69 34 = (1260, 57750) := by decide +kernel
theorem groupStats_261_69_34 : statsWU 261 69 34 = (286650, 42220290, 12873630, 7484898120) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_262_69_34 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_263_69_34 : statsWU 263 69 34 = (289170, 42881790, 12989130, 7658542500) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_264_69_34 : statsWU 264 69 34 = (290430, 43214430, 13046880, 7746359460) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_265_69_34 : statsWU 265 69 34 = (291690, 43548330, 13104630, 7834842960) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)
theorem groupStats_266_69_34 : statsWU 266 69 34 = (292950, 43883490, 13162380, 7923995520) :=
  statsWU_of_cached (by decide) baseStats_69_34 plateStats_69_34 (by decide +kernel)

def baseRank_69_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_35 : buildWUTables 69 35 = (baseRank_69_35, tailRank_69_35) := by decide +kernel
private theorem baseStats_69_35 : tailBase 69 35 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_35 : tailPlate 69 35 = (1260, 57750) := by decide +kernel
theorem groupStats_261_69_35 : statsWU 261 69 35 = (286650, 42220290, 12873630, 7484898120) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_262_69_35 : statsWU 262 69 35 = (287910, 42550410, 12931380, 7571389560) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_263_69_35 : statsWU 263 69 35 = (289170, 42881790, 12989130, 7658542500) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_264_69_35 : statsWU 264 69 35 = (290430, 43214430, 13046880, 7746359460) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_265_69_35 : statsWU 265 69 35 = (291690, 43548330, 13104630, 7834842960) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q8 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_70_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData391
def tailRank_70_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData86
theorem rank_eq_70_31 : buildWUTables 70 31 = (baseRank_70_31, tailRank_70_31) := by decide +kernel
private theorem baseStats_70_31 : tailBase 70 31 = (44800, 2189760, 1791760, 116059840) := by decide +kernel
private theorem plateStats_70_31 : tailPlate 70 31 = (1280, 59184) := by decide +kernel
theorem groupStats_222_70_31 : statsWU 222 70 31 = (240640, 30782400, 10846912, 4672603840) :=
  statsWU_of_cached (by decide) baseStats_70_31 plateStats_70_31 (by decide +kernel)
theorem groupStats_223_70_31 : statsWU 223 70 31 = (241920, 31067840, 10906096, 4736256960) :=
  statsWU_of_cached (by decide) baseStats_70_31 plateStats_70_31 (by decide +kernel)

def baseRank_70_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData392
def tailRank_70_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData94
theorem rank_eq_70_32 : buildWUTables 70 32 = (baseRank_70_32, tailRank_70_32) := by decide +kernel
private theorem baseStats_70_32 : tailBase 70 32 = (45045, 2202486, 1808147, 116746344) := by decide +kernel
private theorem plateStats_70_32 : tailPlate 70 32 = (1287, 59653) := by decide +kernel
theorem groupStats_257_70_32 : statsWU 257 70 32 = (287001, 41762292, 13022911, 7297395534) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_258_70_32 : statsWU 258 70 32 = (288288, 42094338, 13082564, 7383063402) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_259_70_32 : statsWU 259 70 32 = (289575, 42427671, 13142217, 7469396649) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_260_70_32 : statsWU 260 70 32 = (290862, 42762291, 13201870, 7556397849) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_261_70_32 : statsWU 261 70 32 = (292149, 43098198, 13261523, 7644069576) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_262_70_32 : statsWU 262 70 32 = (293436, 43435392, 13321176, 7732414404) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_263_70_32 : statsWU 263 70 32 = (294723, 43773873, 13380829, 7821434907) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_264_70_32 : statsWU 264 70 32 = (296010, 44113641, 13440482, 7911133659) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_269_70_32 : statsWU 269 70 32 = (302445, 45831786, 13738747, 8369891244) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)

def baseRank_70_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData393
def tailRank_70_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData101
theorem rank_eq_70_33 : buildWUTables 70 33 = (baseRank_70_33, tailRank_70_33) := by decide +kernel
private theorem baseStats_70_33 : tailBase 70 33 = (45220, 2211581, 1820037, 117237049) := by decide +kernel
private theorem plateStats_70_33 : tailPlate 70 33 = (1292, 59993) := by decide +kernel
theorem groupStats_256_70_33 : statsWU 256 70 33 = (286824, 41593033, 13038728, 7240447781) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_257_70_33 : statsWU 257 70 33 = (288116, 41925077, 13098721, 7325783089) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_258_70_33 : statsWU 258 70 33 = (289408, 42258413, 13158714, 7411783777) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_259_70_33 : statsWU 259 70 33 = (290700, 42593041, 13218707, 7498452429) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_260_70_33 : statsWU 260 70 33 = (291992, 42928961, 13278700, 7585791629) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_261_70_33 : statsWU 261 70 33 = (293284, 43266173, 13338693, 7673803961) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_262_70_33 : statsWU 262 70 33 = (294576, 43604677, 13398686, 7762492009) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_263_70_33 : statsWU 263 70 33 = (295868, 43944473, 13458679, 7851858357) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_285_70_33 : statsWU 285 70 33 = (324292, 51746861, 14778525, 9994757929) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_287_70_33 : statsWU 287 70 33 = (326876, 52487177, 14898511, 10206859109) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_288_70_33 : statsWU 288 70 33 = (328168, 52859273, 14958504, 10314022757) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_290_70_33 : statsWU 290 70 33 = (330752, 53607341, 15078490, 10530589089) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)

def baseRank_70_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData394
def tailRank_70_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData108
theorem rank_eq_70_34 : buildWUTables 70 34 = (baseRank_70_34, tailRank_70_34) := by decide +kernel
private theorem baseStats_70_34 : tailBase 70 34 = (45325, 2217040, 1827280, 117531610) := by decide +kernel
private theorem plateStats_70_34 : tailPlate 70 34 = (1295, 60200) := by decide +kernel
theorem groupStats_238_70_34 : statsWU 238 70 34 = (264180, 35920710, 12001080, 5828771690) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_256_70_34 : statsWU 256 70 34 = (287490, 41689935, 13084680, 7257282305) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_257_70_34 : statsWU 257 70 34 = (288785, 42022750, 13144880, 7342815760) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_258_70_34 : statsWU 258 70 34 = (290080, 42356860, 13205080, 7429016140) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_259_70_34 : statsWU 259 70 34 = (291375, 42692265, 13265280, 7515886035) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_260_70_34 : statsWU 260 70 34 = (292670, 43028965, 13325480, 7603428035) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_261_70_34 : statsWU 261 70 34 = (293965, 43366960, 13385680, 7691644730) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_262_70_34 : statsWU 262 70 34 = (295260, 43706250, 13445880, 7780538710) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_284_70_34 : statsWU 284 70 34 = (323750, 51498265, 14770280, 9912801535) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_285_70_34 : statsWU 285 70 34 = (325045, 51867340, 14830480, 10017987910) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_286_70_34 : statsWU 286 70 34 = (326340, 52237710, 14890680, 10123913730) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_287_70_34 : statsWU 287 70 34 = (327635, 52609375, 14950880, 10230581585) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_288_70_34 : statsWU 288 70 34 = (328930, 52982335, 15011080, 10337994065) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
theorem groupStats_289_70_34 : statsWU 289 70 34 = (330225, 53356590, 15071280, 10446153760) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)

def baseRank_70_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_35 : buildWUTables 70 35 = (baseRank_70_35, tailRank_70_35) := by decide +kernel
private theorem baseStats_70_35 : tailBase 70 35 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_35 : tailPlate 70 35 = (1296, 60270) := by decide +kernel
theorem groupStats_237_70_35 : statsWU 237 70 35 = (263088, 35640108, 11955090, 5759869500) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_238_70_35 : statsWU 238 70 35 = (264384, 35948556, 12015360, 5833280124) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_239_70_35 : statsWU 239 70 35 = (265680, 36258300, 12075630, 5907308940) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_240_70_35 : statsWU 240 70 35 = (266976, 36569340, 12135900, 5981958540) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_256_70_35 : statsWU 256 70 35 = (287712, 41722236, 13100220, 7262893836) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_257_70_35 : statsWU 257 70 35 = (289008, 42055308, 13160490, 7348493340) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_258_70_35 : statsWU 258 70 35 = (290304, 42389676, 13220760, 7434760284) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_259_70_35 : statsWU 259 70 35 = (291600, 42725340, 13281030, 7521697260) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_260_70_35 : statsWU 260 70 35 = (292896, 43062300, 13341300, 7609306860) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_261_70_35 : statsWU 261 70 35 = (294192, 43400556, 13401570, 7697591676) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_262_70_35 : statsWU 262 70 35 = (295488, 43740108, 13461840, 7786554300) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_267_70_35 : statsWU 267 70 35 = (301968, 45457308, 13763190, 8241625260) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_283_70_35 : statsWU 283 70 35 = (322704, 51170076, 14727510, 9815933484) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_284_70_35 : statsWU 284 70 35 = (324000, 51538140, 14787780, 9920463660) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_286_70_35 : statsWU 286 70 35 = (326592, 52278156, 14908320, 10131738876) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)
theorem groupStats_288_70_35 : statsWU 288 70 35 = (329184, 53023356, 15028860, 10345984524) :=
  statsWU_of_cached (by decide) baseStats_70_35 plateStats_70_35 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q9 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_70_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_36 : buildWUTables 70 36 = (baseRank_70_36, tailRank_70_36) := by decide +kernel
private theorem baseStats_70_36 : tailBase 70 36 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_36 : tailPlate 70 36 = (1296, 60270) := by decide +kernel
theorem groupStats_237_70_36 : statsWU 237 70 36 = (263088, 35640108, 11955090, 5759869500) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_238_70_36 : statsWU 238 70 36 = (264384, 35948556, 12015360, 5833280124) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_239_70_36 : statsWU 239 70 36 = (265680, 36258300, 12075630, 5907308940) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_240_70_36 : statsWU 240 70 36 = (266976, 36569340, 12135900, 5981958540) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_262_70_36 : statsWU 262 70 36 = (295488, 43740108, 13461840, 7786554300) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_283_70_36 : statsWU 283 70 36 = (322704, 51170076, 14727510, 9815933484) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_284_70_36 : statsWU 284 70 36 = (324000, 51538140, 14787780, 9920463660) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_286_70_36 : statsWU 286 70 36 = (326592, 52278156, 14908320, 10131738876) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)
theorem groupStats_289_70_36 : statsWU 289 70 36 = (330480, 53397900, 15089130, 10454227740) :=
  statsWU_of_cached (by decide) baseStats_70_36 plateStats_70_36 (by decide +kernel)

def baseRank_70_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_37 : buildWUTables 70 37 = (baseRank_70_37, tailRank_70_37) := by decide +kernel
private theorem baseStats_70_37 : tailBase 70 37 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_37 : tailPlate 70 37 = (1296, 60270) := by decide +kernel
theorem groupStats_237_70_37 : statsWU 237 70 37 = (263088, 35640108, 11955090, 5759869500) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_238_70_37 : statsWU 238 70 37 = (264384, 35948556, 12015360, 5833280124) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_239_70_37 : statsWU 239 70 37 = (265680, 36258300, 12075630, 5907308940) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_240_70_37 : statsWU 240 70 37 = (266976, 36569340, 12135900, 5981958540) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_247_70_37 : statsWU 247 70 37 = (276048, 38782908, 12557790, 6522105420) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_254_70_37 : statsWU 254 70 37 = (285120, 41059980, 12979680, 7093686780) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_258_70_37 : statsWU 258 70 37 = (290304, 42389676, 13220760, 7434760284) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_259_70_37 : statsWU 259 70 37 = (291600, 42725340, 13281030, 7521697260) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_283_70_37 : statsWU 283 70 37 = (322704, 51170076, 14727510, 9815933484) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_284_70_37 : statsWU 284 70 37 = (324000, 51538140, 14787780, 9920463660) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_286_70_37 : statsWU 286 70 37 = (326592, 52278156, 14908320, 10131738876) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)
theorem groupStats_289_70_37 : statsWU 289 70 37 = (330480, 53397900, 15089130, 10454227740) :=
  statsWU_of_cached (by decide) baseStats_70_37 plateStats_70_37 (by decide +kernel)

def baseRank_70_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_38 : buildWUTables 70 38 = (baseRank_70_38, tailRank_70_38) := by decide +kernel
private theorem baseStats_70_38 : tailBase 70 38 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_38 : tailPlate 70 38 = (1296, 60270) := by decide +kernel
theorem groupStats_247_70_38 : statsWU 247 70 38 = (276048, 38782908, 12557790, 6522105420) :=
  statsWU_of_cached (by decide) baseStats_70_38 plateStats_70_38 (by decide +kernel)
theorem groupStats_257_70_38 : statsWU 257 70 38 = (289008, 42055308, 13160490, 7348493340) :=
  statsWU_of_cached (by decide) baseStats_70_38 plateStats_70_38 (by decide +kernel)
theorem groupStats_258_70_38 : statsWU 258 70 38 = (290304, 42389676, 13220760, 7434760284) :=
  statsWU_of_cached (by decide) baseStats_70_38 plateStats_70_38 (by decide +kernel)

def baseRank_70_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_39 : buildWUTables 70 39 = (baseRank_70_39, tailRank_70_39) := by decide +kernel
private theorem baseStats_70_39 : tailBase 70 39 = (45360, 2218860, 1829730, 117629820) := by decide +kernel
private theorem plateStats_70_39 : tailPlate 70 39 = (1296, 60270) := by decide +kernel
theorem groupStats_247_70_39 : statsWU 247 70 39 = (276048, 38782908, 12557790, 6522105420) :=
  statsWU_of_cached (by decide) baseStats_70_39 plateStats_70_39 (by decide +kernel)
theorem groupStats_257_70_39 : statsWU 257 70 39 = (289008, 42055308, 13160490, 7348493340) :=
  statsWU_of_cached (by decide) baseStats_70_39 plateStats_70_39 (by decide +kernel)
theorem groupStats_258_70_39 : statsWU 258 70 39 = (290304, 42389676, 13220760, 7434760284) :=
  statsWU_of_cached (by decide) baseStats_70_39 plateStats_70_39 (by decide +kernel)

def baseRank_71_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData396
def tailRank_71_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData87
theorem rank_eq_71_31 : buildWUTables 71 31 = (baseRank_71_31, tailRank_71_31) := by decide +kernel
private theorem baseStats_71_31 : tailBase 71 31 = (46576, 2309120, 1886160, 124144720) := by decide +kernel
private theorem plateStats_71_31 : tailPlate 71 31 = (1312, 61456) := by decide +kernel
theorem groupStats_210_71_31 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) :=
  statsWU_of_cached (by decide) baseStats_71_31 plateStats_71_31 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q10 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_71_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData397
def tailRank_71_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData95
theorem rank_eq_71_32 : buildWUTables 71 32 = (baseRank_71_32, tailRank_71_32) := by decide +kernel
private theorem baseStats_71_32 : tailBase 71 32 = (46860, 2324080, 1905288, 124963300) := by decide +kernel
private theorem plateStats_71_32 : tailPlate 71 32 = (1320, 61996) := by decide +kernel
theorem groupStats_185_71_32 : statsWU 185 71 32 = (198660, 21754480, 9034828, 2779338100) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_186_71_32 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_191_71_32 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_233_71_32 : statsWU 233 71 32 = (262020, 35028400, 12010636, 5572384180) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_234_71_32 : statsWU 234 71 32 = (263340, 35337280, 12072632, 5644662100) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_235_71_32 : statsWU 235 71 32 = (264660, 35647480, 12134628, 5717559100) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_236_71_32 : statsWU 236 71 32 = (265980, 35959000, 12196624, 5791077820) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_253_71_32 : statsWU 253 71 32 = (288420, 41456800, 13250556, 7138577380) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_254_71_32 : statsWU 254 71 32 = (289740, 41792080, 13312552, 7223738500) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_266_71_32 : statsWU 266 71 32 = (305580, 45918400, 14056504, 8298833620) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_267_71_32 : statsWU 267 71 32 = (306900, 46270840, 14118500, 8392935100) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_268_71_32 : statsWU 268 71 32 = (308220, 46624600, 14180496, 8487742780) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_269_71_32 : statsWU 269 71 32 = (309540, 46979680, 14242492, 8583259300) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
theorem groupStats_270_71_32 : statsWU 270 71 32 = (310860, 47336080, 14304488, 8679487300) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)

def baseRank_71_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData398
def tailRank_71_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData102
theorem rank_eq_71_33 : buildWUTables 71 33 = (baseRank_71_33, tailRank_71_33) := by decide +kernel
private theorem baseStats_71_33 : tailBase 71 33 = (47073, 2335307, 1919861, 125577725) := by decide +kernel
private theorem plateStats_71_33 : tailPlate 71 33 = (1326, 62407) := by decide +kernel
theorem groupStats_184_71_33 : statsWU 184 71 33 = (198237, 21608717, 9034259, 2746635515) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_185_71_33 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_265_71_33 : statsWU 265 71 33 = (305643, 45775067, 14089226, 8242779545) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_266_71_33 : statsWU 266 71 33 = (306969, 46127783, 14151633, 8336602001) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_267_71_33 : statsWU 267 71 33 = (308295, 46481825, 14214040, 8431131215) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_268_71_33 : statsWU 268 71 33 = (309621, 46837193, 14276447, 8526369839) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_269_71_33 : statsWU 269 71 33 = (310947, 47193887, 14338854, 8622320525) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)

def baseRank_71_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData399
def tailRank_71_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData109
theorem rank_eq_71_34 : buildWUTables 71 34 = (baseRank_71_34, tailRank_71_34) := by decide +kernel
private theorem baseStats_71_34 : tailBase 71 34 = (47215, 2342795, 1929725, 125987575) := by decide +kernel
private theorem plateStats_71_34 : tailPlate 71 34 = (1330, 62685) := by decide +kernel
theorem groupStats_184_71_34 : statsWU 184 71 34 = (198835, 21674345, 9075815, 2754952025) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_185_71_34 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_264_71_34 : statsWU 264 71 34 = (305235, 45561145, 14090615, 8174276425) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_265_71_34 : statsWU 265 71 34 = (306565, 45913595, 14153300, 8267675675) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_266_71_34 : statsWU 266 71 34 = (307895, 46267375, 14215985, 8361781155) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_267_71_34 : statsWU 267 71 34 = (309225, 46622485, 14278670, 8456595525) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_268_71_34 : statsWU 268 71 34 = (310555, 46978925, 14341355, 8552121445) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)

def baseRank_71_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_35 : buildWUTables 71 35 = (baseRank_71_35, tailRank_71_35) := by decide +kernel
private theorem baseStats_71_35 : tailBase 71 35 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_35 : tailPlate 71 35 = (1332, 62826) := by decide +kernel
theorem groupStats_183_71_35 : statsWU 183 71 35 = (197802, 21462072, 9034068, 2714014158) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_184_71_35 : statsWU 184 71 35 = (199134, 21707160, 9096894, 2759110350) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_185_71_35 : statsWU 185 71 35 = (200466, 21953580, 9159720, 2804698050) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_253_71_35 : statsWU 253 71 35 = (291042, 41835012, 13431888, 7203566778) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_256_71_35 : statsWU 256 71 35 = (295038, 42853992, 13620366, 7463409342) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_264_71_35 : statsWU 264 71 35 = (305694, 45629880, 14122974, 8186584110) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_265_71_35 : statsWU 265 71 35 = (307026, 45982860, 14185800, 8280123810) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_266_71_35 : statsWU 266 71 35 = (308358, 46337172, 14248626, 8374370802) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem groupStats_267_71_35 : statsWU 267 71 35 = (309690, 46692816, 14311452, 8469327750) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)

def baseRank_71_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_36 : buildWUTables 71 36 = (baseRank_71_36, tailRank_71_36) := by decide +kernel
private theorem baseStats_71_36 : tailBase 71 36 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_36 : tailPlate 71 36 = (1332, 62826) := by decide +kernel
theorem groupStats_254_71_36 : statsWU 254 71 36 = (292374, 42173340, 13494714, 7289502090) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_262_71_36 : statsWU 262 71 36 = (303030, 44927916, 13997322, 8001615930) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_263_71_36 : statsWU 263 71 36 = (304362, 45278232, 14060148, 8093749038) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)
theorem groupStats_264_71_36 : statsWU 264 71 36 = (305694, 45629880, 14122974, 8186584110) :=
  statsWU_of_cached (by decide) baseStats_71_36 plateStats_71_36 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q11 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_71_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_37 : buildWUTables 71 37 = (baseRank_71_37, tailRank_71_37) := by decide +kernel
private theorem baseStats_71_37 : tailBase 71 37 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_37 : tailPlate 71 37 = (1332, 62826) := by decide +kernel
theorem groupStats_254_71_37 : statsWU 254 71 37 = (292374, 42173340, 13494714, 7289502090) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)
theorem groupStats_263_71_37 : statsWU 263 71 37 = (304362, 45278232, 14060148, 8093749038) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)
theorem groupStats_264_71_37 : statsWU 264 71 37 = (305694, 45629880, 14122974, 8186584110) :=
  statsWU_of_cached (by decide) baseStats_71_37 plateStats_71_37 (by decide +kernel)

def baseRank_71_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_38 : buildWUTables 71 38 = (baseRank_71_38, tailRank_71_38) := by decide +kernel
private theorem baseStats_71_38 : tailBase 71 38 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_38 : tailPlate 71 38 = (1332, 62826) := by decide +kernel
theorem groupStats_254_71_38 : statsWU 254 71 38 = (292374, 42173340, 13494714, 7289502090) :=
  statsWU_of_cached (by decide) baseStats_71_38 plateStats_71_38 (by decide +kernel)

def baseRank_71_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_39 : buildWUTables 71 39 = (baseRank_71_39, tailRank_71_39) := by decide +kernel
private theorem baseStats_71_39 : tailBase 71 39 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_39 : tailPlate 71 39 = (1332, 62826) := by decide +kernel
theorem groupStats_254_71_39 : statsWU 254 71 39 = (292374, 42173340, 13494714, 7289502090) :=
  statsWU_of_cached (by decide) baseStats_71_39 plateStats_71_39 (by decide +kernel)

def baseRank_72_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData401
def tailRank_72_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData96
theorem rank_eq_72_32 : buildWUTables 72 32 = (baseRank_72_32, tailRank_72_32) := by decide +kernel
private theorem baseStats_72_32 : tailBase 72 32 = (48708, 2449832, 2005300, 133591612) := by decide +kernel
private theorem plateStats_72_32 : tailPlate 72 32 = (1353, 64372) := by decide +kernel
theorem groupStats_181_72_32 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)
theorem groupStats_241_72_32 : statsWU 241 72 32 = (278718, 38446397, 12948540, 6320975617) :=
  statsWU_of_cached (by decide) baseStats_72_32 plateStats_72_32 (by decide +kernel)

def baseRank_72_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData402
def tailRank_72_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData103
theorem rank_eq_72_33 : buildWUTables 72 33 = (baseRank_72_33, tailRank_72_33) := by decide +kernel
private theorem baseStats_72_33 : tailBase 72 33 = (48960, 2463300, 2022660, 134339100) := by decide +kernel
private theorem plateStats_72_33 : tailPlate 72 33 = (1360, 64855) := by decide +kernel
theorem groupStats_180_72_33 : statsWU 180 72 33 = (197200, 21141540, 9091855, 2634554940) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_181_72_33 : statsWU 181 72 33 = (198560, 21387700, 9156710, 2679109900) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_206_72_33 : statsWU 206 72 33 = (232560, 27983700, 10778085, 3960501900) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_261_72_33 : statsWU 261 72 33 = (307360, 45486900, 14345110, 8075100300) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_262_72_33 : statsWU 262 72 33 = (308720, 45843220, 14409965, 8168456140) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_263_72_33 : statsWU 263 72 33 = (310080, 46200900, 14474820, 8262525980) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_264_72_33 : statsWU 264 72 33 = (311440, 46559940, 14539675, 8357312540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_265_72_33 : statsWU 265 72 33 = (312800, 46920340, 14604530, 8452818540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_268_72_33 : statsWU 268 72 33 = (316880, 48009700, 14799095, 8743680380) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_269_72_33 : statsWU 269 72 33 = (318240, 48375540, 14863950, 8842091340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_270_72_33 : statsWU 270 72 33 = (319600, 48742740, 14928805, 8941235340) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q12 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_72_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData403
def tailRank_72_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData110
theorem rank_eq_72_34 : buildWUTables 72 34 = (baseRank_72_34, tailRank_72_34) := by decide +kernel
private theorem baseStats_72_34 : tailBase 72 34 = (49140, 2472925, 2035250, 134873375) := by decide +kernel
private theorem plateStats_72_34 : tailPlate 72 34 = (1365, 65205) := by decide +kernel
theorem groupStats_180_72_34 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_181_72_34 : statsWU 181 72 34 = (199290, 21466900, 9207800, 2688999950) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_205_72_34 : statsWU 205 72 34 = (232050, 27805960, 10772720, 3917177810) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_206_72_34 : statsWU 206 72 34 = (233415, 28087150, 10837925, 3975102950) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_252_72_34 : statsWU 252 72 34 = (296205, 42497455, 13837355, 7293334685) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_260_72_34 : statsWU 260 72 34 = (307125, 45298435, 14358995, 8011843385) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_261_72_34 : statsWU 261 72 34 = (308490, 45654700, 14424200, 8104828550) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_262_72_34 : statsWU 262 72 34 = (309855, 46012330, 14489405, 8198527610) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_263_72_34 : statsWU 263 72 34 = (311220, 46371325, 14554610, 8292943295) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_264_72_34 : statsWU 264 72 34 = (312585, 46731685, 14619815, 8388078335) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_267_72_34 : statsWU 267 72 34 = (316680, 47820955, 14815430, 8677826885) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_268_72_34 : statsWU 268 72 34 = (318045, 48186775, 14880635, 8775866645) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_269_72_34 : statsWU 269 72 34 = (319410, 48553960, 14945840, 8874639410) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)

def baseRank_72_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData404
def tailRank_72_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData117
theorem rank_eq_72_35 : buildWUTables 72 35 = (baseRank_72_35, tailRank_72_35) := by decide +kernel
private theorem baseStats_72_35 : tailBase 72 35 = (49248, 2478702, 2042916, 135194082) := by decide +kernel
private theorem plateStats_72_35 : tailPlate 72 35 = (1368, 65418) := by decide +kernel
theorem groupStats_180_72_35 : statsWU 180 72 35 = (198360, 21266814, 9173478, 2650117074) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_251_72_35 : statsWU 251 72 35 = (295488, 42246462, 13818156, 7222514802) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_259_72_35 : statsWU 259 72 35 = (306432, 45042654, 14341500, 7936999314) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_260_72_35 : statsWU 260 72 35 = (307800, 45398334, 14406918, 8029476114) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_261_72_35 : statsWU 261 72 35 = (309168, 45755382, 14472336, 8122665642) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_262_72_35 : statsWU 262 72 35 = (310536, 46113798, 14537754, 8216570634) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_267_72_35 : statsWU 267 72 35 = (317376, 47926398, 14864844, 8696923314) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_268_72_35 : statsWU 268 72 35 = (318744, 48293022, 14930262, 8795178546) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_292_72_35 : statsWU 292 72 35 = (351576, 57502398, 16500294, 11379981714) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)

def baseRank_72_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_36 : buildWUTables 72 36 = (baseRank_72_36, tailRank_72_36) := by decide +kernel
private theorem baseStats_72_36 : tailBase 72 36 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_36 : tailPlate 72 36 = (1369, 65490) := by decide +kernel
theorem groupStats_249_72_36 : statsWU 249 72 36 = (292966, 41591589, 13702728, 7055991649) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_253_72_36 : statsWU 253 72 36 = (298442, 42968803, 13964688, 7402367815) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_258_72_36 : statsWU 258 72 36 = (305287, 44721123, 14292138, 7850975425) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_259_72_36 : statsWU 259 72 36 = (306656, 45075694, 14357628, 7942809314) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_260_72_36 : statsWU 260 72 36 = (308025, 45431634, 14423118, 8035353714) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_262_72_36 : statsWU 262 72 36 = (310763, 46147621, 14554098, 8222584999) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)

def baseRank_72_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_37 : buildWUTables 72 37 = (baseRank_72_37, tailRank_72_37) := by decide +kernel
private theorem baseStats_72_37 : tailBase 72 37 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_37 : tailPlate 72 37 = (1369, 65490) := by decide +kernel
theorem groupStats_248_72_37 : statsWU 248 72 37 = (291597, 41250708, 13637238, 6971112280) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_259_72_37 : statsWU 259 72 37 = (306656, 45075694, 14357628, 7942809314) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)
theorem groupStats_263_72_37 : statsWU 263 72 37 = (312132, 46507668, 14619588, 8317277360) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)

def baseRank_72_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_38 : buildWUTables 72 38 = (baseRank_72_38, tailRank_72_38) := by decide +kernel
private theorem baseStats_72_38 : tailBase 72 38 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_38 : tailPlate 72 38 = (1369, 65490) := by decide +kernel
theorem groupStats_257_72_38 : statsWU 257 72 38 = (303918, 44367921, 14226648, 7759849309) :=
  statsWU_of_cached (by decide) baseStats_72_38 plateStats_72_38 (by decide +kernel)
theorem groupStats_259_72_38 : statsWU 259 72 38 = (306656, 45075694, 14357628, 7942809314) :=
  statsWU_of_cached (by decide) baseStats_72_38 plateStats_72_38 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q13 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_72_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_39 : buildWUTables 72 39 = (baseRank_72_39, tailRank_72_39) := by decide +kernel
private theorem baseStats_72_39 : tailBase 72 39 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_39 : tailPlate 72 39 = (1369, 65490) := by decide +kernel
theorem groupStats_240_72_39 : statsWU 240 72 39 = (280645, 38572944, 13113318, 6316341484) :=
  statsWU_of_cached (by decide) baseStats_72_39 plateStats_72_39 (by decide +kernel)
theorem groupStats_259_72_39 : statsWU 259 72 39 = (306656, 45075694, 14357628, 7942809314) :=
  statsWU_of_cached (by decide) baseStats_72_39 plateStats_72_39 (by decide +kernel)
theorem groupStats_261_72_39 : statsWU 261 72 39 = (309394, 45788943, 14488608, 8128611363) :=
  statsWU_of_cached (by decide) baseStats_72_39 plateStats_72_39 (by decide +kernel)

def baseRank_72_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_40 : buildWUTables 72 40 = (baseRank_72_40, tailRank_72_40) := by decide +kernel
private theorem baseStats_72_40 : tailBase 72 40 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_40 : tailPlate 72 40 = (1369, 65490) := by decide +kernel
theorem groupStats_259_72_40 : statsWU 259 72 40 = (306656, 45075694, 14357628, 7942809314) :=
  statsWU_of_cached (by decide) baseStats_72_40 plateStats_72_40 (by decide +kernel)

def baseRank_72_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_41 : buildWUTables 72 41 = (baseRank_72_41, tailRank_72_41) := by decide +kernel
private theorem baseStats_72_41 : tailBase 72 41 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_41 : tailPlate 72 41 = (1369, 65490) := by decide +kernel
theorem groupStats_259_72_41 : statsWU 259 72 41 = (306656, 45075694, 14357628, 7942809314) :=
  statsWU_of_cached (by decide) baseStats_72_41 plateStats_72_41 (by decide +kernel)

def baseRank_72_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_42 : buildWUTables 72 42 = (baseRank_72_42, tailRank_72_42) := by decide +kernel
private theorem baseStats_72_42 : tailBase 72 42 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_42 : tailPlate 72 42 = (1369, 65490) := by decide +kernel
theorem groupStats_259_72_42 : statsWU 259 72 42 = (306656, 45075694, 14357628, 7942809314) :=
  statsWU_of_cached (by decide) baseStats_72_42 plateStats_72_42 (by decide +kernel)

def baseRank_73_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData406
def tailRank_73_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData104
theorem rank_eq_73_33 : buildWUTables 73 33 = (baseRank_73_33, tailRank_73_33) := by decide +kernel
private theorem baseStats_73_33 : tailBase 73 33 = (50881, 2595628, 2128468, 143534604) := by decide +kernel
private theorem plateStats_73_33 : tailPlate 73 33 = (1394, 67337) := by decide +kernel
theorem groupStats_202_73_33 : statsWU 202 73 33 = (232101, 27513378, 10882278, 3824928294) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_203_73_33 : statsWU 203 73 33 = (233495, 27796360, 10949615, 3882373640) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_234_73_33 : statsWU 234 73 33 = (276709, 37260226, 13037062, 5958417414) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_235_73_33 : statsWU 235 73 33 = (278103, 37587816, 13104399, 6035401064) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_236_73_33 : statsWU 236 73 33 = (279497, 37916800, 13171736, 6113041288) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_238_73_33 : statsWU 238 73 33 = (282285, 38578950, 13306410, 6270302610) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_265_73_33 : statsWU 265 73 33 = (319923, 48063726, 15124509, 8662749534) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_266_73_33 : statsWU 266 73 33 = (321317, 48434530, 15191846, 8761383398) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_267_73_33 : statsWU 267 73 33 = (322711, 48806728, 15259183, 8860760264) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_268_73_33 : statsWU 268 73 33 = (324105, 49180320, 15326520, 8960882920) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_269_73_33 : statsWU 269 73 33 = (325499, 49555306, 15393857, 9061754154) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_270_73_33 : statsWU 270 73 33 = (326893, 49931686, 15461194, 9163376754) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_271_73_33 : statsWU 271 73 33 = (328287, 50309460, 15528531, 9265753508) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q14 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_73_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData407
def tailRank_73_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData111
theorem rank_eq_73_34 : buildWUTables 73 34 = (baseRank_73_34, tailRank_73_34) := by decide +kernel
private theorem baseStats_73_34 : tailBase 73 34 = (51100, 2607500, 2143890, 144202800) := by decide +kernel
private theorem plateStats_73_34 : tailPlate 73 34 = (1400, 67760) := by decide +kernel
theorem groupStats_202_73_34 : statsWU 202 73 34 = (233100, 27632500, 10952690, 3841441800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_203_73_34 : statsWU 203 73 34 = (234500, 27916700, 11020450, 3899134400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_208_73_34 : statsWU 208 73 34 = (241500, 29358700, 11359250, 4196200400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_234_73_34 : statsWU 234 73 34 = (277900, 37421300, 13121010, 5984113800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_235_73_34 : statsWU 235 73 34 = (279300, 37750300, 13188770, 6061428800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_261_73_34 : statsWU 261 73 34 = (315700, 46795700, 14950530, 8311258200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_264_73_34 : statsWU 264 73 34 = (319900, 47900300, 15153810, 8601770800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_265_73_34 : statsWU 265 73 34 = (321300, 48271300, 15221570, 8700085800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_266_73_34 : statsWU 266 73 34 = (322700, 48643700, 15289330, 8799144200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_267_73_34 : statsWU 267 73 34 = (324100, 49017500, 15357090, 8898948800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_268_73_34 : statsWU 268 73 34 = (325500, 49392700, 15424850, 8999502400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_269_73_34 : statsWU 269 73 34 = (326900, 49769300, 15492610, 9100807800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_270_73_34 : statsWU 270 73 34 = (328300, 50147300, 15560370, 9202867800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_288_73_34 : statsWU 288 73 34 = (353500, 57190700, 16780050, 11172176400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_289_73_34 : statsWU 289 73 34 = (354900, 57595300, 16847810, 11289105800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)

def baseRank_73_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData408
def tailRank_73_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData118
theorem rank_eq_73_35 : buildWUTables 73 35 = (baseRank_73_35, tailRank_73_35) := by decide +kernel
private theorem baseStats_73_35 : tailBase 73 35 = (51246, 2615418, 2154324, 144648504) := by decide +kernel
private theorem plateStats_73_35 : tailPlate 73 35 = (1404, 68046) := by decide +kernel
theorem groupStats_201_73_35 : statsWU 201 73 35 = (232362, 27428310, 10932258, 3795162228) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_202_73_35 : statsWU 202 73 35 = (233766, 27711918, 11000304, 3852451044) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_203_73_35 : statsWU 203 73 35 = (235170, 27996930, 11068350, 3910308480) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_234_73_35 : statsWU 234 73 35 = (278694, 37528686, 13177776, 6001244964) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_260_73_35 : statsWU 260 73 35 = (315198, 46563426, 14946972, 8239396464) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_263_73_35 : statsWU 263 73 35 = (319410, 47666970, 15151110, 8528527800) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_264_73_35 : statsWU 264 73 35 = (320814, 48037626, 15219156, 8626380984) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_265_73_35 : statsWU 265 73 35 = (322218, 48409686, 15287202, 8724976884) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_266_73_35 : statsWU 266 73 35 = (323622, 48783150, 15355248, 8824318308) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_268_73_35 : statsWU 268 73 35 = (326430, 49534290, 15491340, 9025248960) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_269_73_35 : statsWU 269 73 35 = (327834, 49911966, 15559386, 9126843804) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_287_73_35 : statsWU 287 73 35 = (353106, 56950218, 16784214, 11087677224) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_288_73_35 : statsWU 288 73 35 = (354510, 57354570, 16852260, 11204130600) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)

def baseRank_73_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_36 : buildWUTables 73 36 = (baseRank_73_36, tailRank_73_36) := by decide +kernel
private theorem baseStats_73_36 : tailBase 73 36 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_36 : tailPlate 73 36 = (1406, 68191) := by decide +kernel
theorem groupStats_201_73_36 : statsWU 201 73 36 = (232693, 27467616, 10956255, 3800585314) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_202_73_36 : statsWU 202 73 36 = (234099, 27751628, 11024446, 3857955738) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_234_73_36 : statsWU 234 73 36 = (279091, 37582380, 13206558, 6009810618) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_247_73_36 : statsWU 247 73 36 = (297369, 41987378, 14093041, 7071671028) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_255_73_36 : statsWU 255 73 36 = (308617, 44816250, 14638569, 7783191388) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_259_73_36 : statsWU 259 73 36 = (314241, 46264430, 14911333, 8156104768) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_260_73_36 : statsWU 260 73 36 = (315647, 46629990, 14979524, 8251150368) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_265_73_36 : statsWU 265 73 36 = (322677, 48478880, 15320479, 8737422498) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_269_73_36 : statsWU 269 73 36 = (328301, 49983300, 15593243, 9139861878) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_274_73_36 : statsWU 274 73 36 = (335331, 51895460, 15934198, 9659983458) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_286_73_36 : statsWU 286 73 36 = (352203, 56628056, 16752490, 10987677694) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_287_73_36 : statsWU 287 73 36 = (353609, 57031578, 16820681, 11103488508) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
theorem groupStats_288_73_36 : statsWU 288 73 36 = (355015, 57436506, 16888872, 11220107772) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)

def baseRank_73_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_37 : buildWUTables 73 37 = (baseRank_73_37, tailRank_73_37) := by decide +kernel
private theorem baseStats_73_37 : tailBase 73 37 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_37 : tailPlate 73 37 = (1406, 68191) := by decide +kernel
theorem groupStats_234_73_37 : statsWU 234 73 37 = (279091, 37582380, 13206558, 6009810618) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_246_73_37 : statsWU 246 73 37 = (295963, 41640096, 14024850, 6985892374) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_253_73_37 : statsWU 253 73 37 = (305805, 44100596, 14502187, 7601056742) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_254_73_37 : statsWU 254 73 37 = (307211, 44457720, 14570378, 7691766238) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_264_73_37 : statsWU 264 73 37 = (321271, 48106290, 15252288, 8638686148) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_265_73_37 : statsWU 265 73 37 = (322677, 48478880, 15320479, 8737422498) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_273_73_37 : statsWU 273 73 37 = (333925, 51510216, 15866007, 9554426602) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_286_73_37 : statsWU 286 73 37 = (352203, 56628056, 16752490, 10987677694) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_287_73_37 : statsWU 287 73 37 = (353609, 57031578, 16820681, 11103488508) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)

def baseRank_73_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_38 : buildWUTables 73 38 = (baseRank_73_38, tailRank_73_38) := by decide +kernel
private theorem baseStats_73_38 : tailBase 73 38 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_38 : tailPlate 73 38 = (1406, 68191) := by decide +kernel
theorem groupStats_254_73_38 : statsWU 254 73 38 = (307211, 44457720, 14570378, 7691766238) :=
  statsWU_of_cached (by decide) baseStats_73_38 plateStats_73_38 (by decide +kernel)
theorem groupStats_286_73_38 : statsWU 286 73 38 = (352203, 56628056, 16752490, 10987677694) :=
  statsWU_of_cached (by decide) baseStats_73_38 plateStats_73_38 (by decide +kernel)
theorem groupStats_287_73_38 : statsWU 287 73 38 = (353609, 57031578, 16820681, 11103488508) :=
  statsWU_of_cached (by decide) baseStats_73_38 plateStats_73_38 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q15 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_73_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_39 : buildWUTables 73 39 = (baseRank_73_39, tailRank_73_39) := by decide +kernel
private theorem baseStats_73_39 : tailBase 73 39 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_39 : tailPlate 73 39 = (1406, 68191) := by decide +kernel
theorem groupStats_245_73_39 : statsWU 245 73 39 = (294557, 41294220, 13956659, 6900806878) :=
  statsWU_of_cached (by decide) baseStats_73_39 plateStats_73_39 (by decide +kernel)
theorem groupStats_254_73_39 : statsWU 254 73 39 = (307211, 44457720, 14570378, 7691766238) :=
  statsWU_of_cached (by decide) baseStats_73_39 plateStats_73_39 (by decide +kernel)
theorem groupStats_272_73_39 : statsWU 272 73 39 = (332519, 51126378, 15797816, 9449638828) :=
  statsWU_of_cached (by decide) baseStats_73_39 plateStats_73_39 (by decide +kernel)
theorem groupStats_286_73_39 : statsWU 286 73 39 = (352203, 56628056, 16752490, 10987677694) :=
  statsWU_of_cached (by decide) baseStats_73_39 plateStats_73_39 (by decide +kernel)
theorem groupStats_287_73_39 : statsWU 287 73 39 = (353609, 57031578, 16820681, 11103488508) :=
  statsWU_of_cached (by decide) baseStats_73_39 plateStats_73_39 (by decide +kernel)

def baseRank_73_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_40 : buildWUTables 73 40 = (baseRank_73_40, tailRank_73_40) := by decide +kernel
private theorem baseStats_73_40 : tailBase 73 40 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_40 : tailPlate 73 40 = (1406, 68191) := by decide +kernel
theorem groupStats_245_73_40 : statsWU 245 73 40 = (294557, 41294220, 13956659, 6900806878) :=
  statsWU_of_cached (by decide) baseStats_73_40 plateStats_73_40 (by decide +kernel)
theorem groupStats_254_73_40 : statsWU 254 73 40 = (307211, 44457720, 14570378, 7691766238) :=
  statsWU_of_cached (by decide) baseStats_73_40 plateStats_73_40 (by decide +kernel)
theorem groupStats_272_73_40 : statsWU 272 73 40 = (332519, 51126378, 15797816, 9449638828) :=
  statsWU_of_cached (by decide) baseStats_73_40 plateStats_73_40 (by decide +kernel)

def baseRank_73_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_41 : buildWUTables 73 41 = (baseRank_73_41, tailRank_73_41) := by decide +kernel
private theorem baseStats_73_41 : tailBase 73 41 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_41 : tailPlate 73 41 = (1406, 68191) := by decide +kernel
theorem groupStats_245_73_41 : statsWU 245 73 41 = (294557, 41294220, 13956659, 6900806878) :=
  statsWU_of_cached (by decide) baseStats_73_41 plateStats_73_41 (by decide +kernel)
theorem groupStats_254_73_41 : statsWU 254 73 41 = (307211, 44457720, 14570378, 7691766238) :=
  statsWU_of_cached (by decide) baseStats_73_41 plateStats_73_41 (by decide +kernel)

def baseRank_73_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_42 : buildWUTables 73 42 = (baseRank_73_42, tailRank_73_42) := by decide +kernel
private theorem baseStats_73_42 : tailBase 73 42 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_42 : tailPlate 73 42 = (1406, 68191) := by decide +kernel
theorem groupStats_245_73_42 : statsWU 245 73 42 = (294557, 41294220, 13956659, 6900806878) :=
  statsWU_of_cached (by decide) baseStats_73_42 plateStats_73_42 (by decide +kernel)
theorem groupStats_254_73_42 : statsWU 254 73 42 = (307211, 44457720, 14570378, 7691766238) :=
  statsWU_of_cached (by decide) baseStats_73_42 plateStats_73_42 (by decide +kernel)

def baseRank_74_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData410
def tailRank_74_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData105
theorem rank_eq_74_33 : buildWUTables 74 33 = (baseRank_74_33, tailRank_74_33) := by decide +kernel
private theorem baseStats_74_33 : tailBase 74 33 = (52836, 2732359, 2237319, 153177871) := by decide +kernel
private theorem plateStats_74_33 : tailPlate 74 33 = (1428, 69853) := by decide +kernel
theorem groupStats_194_74_33 : statsWU 194 74 33 = (225624, 25885951, 10689532, 3466560559) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)
theorem groupStats_232_74_33 : statsWU 232 74 33 = (279888, 37471315, 13343946, 5946561019) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q16 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_74_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData411
def tailRank_74_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData112
theorem rank_eq_74_34 : buildWUTables 74 34 = (baseRank_74_34, tailRank_74_34) := by decide +kernel
private theorem baseStats_74_34 : tailBase 74 34 = (53095, 2746590, 2255680, 153989850) := by decide +kernel
private theorem plateStats_74_34 : tailPlate 74 34 = (1435, 70350) := by decide +kernel
theorem groupStats_188_74_34 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_189_74_34 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_190_74_34 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_231_74_34 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_255_74_34 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_265_74_34 : statsWU 265 74 34 = (328615, 49447230, 15762880, 8916122810) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_269_74_34 : statsWU 269 74 34 = (334355, 50982680, 16044280, 9326862860) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_270_74_34 : statsWU 270 74 34 = (335790, 51370130, 16114630, 9431474360) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_271_74_34 : statsWU 271 74 34 = (337225, 51759015, 16184980, 9536862195) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)

def baseRank_74_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData412
def tailRank_74_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData119
theorem rank_eq_74_35 : buildWUTables 74 35 = (baseRank_74_35, tailRank_74_35) := by decide +kernel
private theorem baseStats_74_35 : tailBase 74 35 = (53280, 2756760, 2268990, 154570200) := by decide +kernel
private theorem plateStats_74_35 : tailPlate 74 35 = (1440, 70710) := by decide +kernel
theorem groupStats_188_74_35 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_189_74_35 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_193_74_35 : statsWU 193 74 35 = (226080, 25825560, 10754190, 3441600600) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_255_74_35 : statsWU 255 74 35 = (315360, 45868920, 15138210, 7969926840) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_263_74_35 : statsWU 263 74 35 = (326880, 48858360, 15703890, 8745747000) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_264_74_35 : statsWU 264 74 35 = (328320, 49238520, 15774600, 8846109240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_265_74_35 : statsWU 265 74 35 = (329760, 49620120, 15845310, 8947233240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_268_74_35 : statsWU 268 74 35 = (334080, 50773560, 16057440, 9255204600) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_269_74_35 : statsWU 269 74 35 = (335520, 51160920, 16128150, 9359404440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_270_74_35 : statsWU 270 74 35 = (336960, 51549720, 16198860, 9464380440) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_282_74_35 : statsWU 282 74 35 = (354240, 56327640, 17047380, 10785681240) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_283_74_35 : statsWU 283 74 35 = (355680, 56735160, 17118090, 10901009400) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_284_74_35 : statsWU 284 74 35 = (357120, 57144120, 17188800, 11017154040) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_286_74_35 : statsWU 286 74 35 = (360000, 57966360, 17330220, 11251904280) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)

def baseRank_74_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData413
def tailRank_74_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData126
theorem rank_eq_74_36 : buildWUTables 74 36 = (baseRank_74_36, tailRank_74_36) := by decide +kernel
private theorem baseStats_74_36 : tailBase 74 36 = (53391, 2762864, 2277091, 154918556) := by decide +kernel
private theorem plateStats_74_36 : tailPlate 74 36 = (1443, 70929) := by decide +kernel
theorem groupStats_188_74_36 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_189_74_36 : statsWU 189 74 36 = (220779, 24774386, 10504855, 3237117494) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_225_74_36 : statsWU 225 74 36 = (272727, 35553596, 13058299, 5479409624) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_250_74_36 : statsWU 250 74 36 = (308802, 44139446, 14831524, 7524717824) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_254_74_36 : statsWU 254 74 36 = (314574, 45596876, 15115240, 7892726114) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_259_74_36 : statsWU 259 74 36 = (321789, 47451131, 15469885, 8369284079) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_262_74_36 : statsWU 262 74 36 = (326118, 48581000, 15682672, 8664182774) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_263_74_36 : statsWU 263 74 36 = (327561, 48960509, 15753601, 8763993641) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_267_74_36 : statsWU 267 74 36 = (333333, 50492975, 16037317, 9170870579) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_268_74_36 : statsWU 268 74 36 = (334776, 50879699, 16108246, 9274512611) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_269_74_36 : statsWU 269 74 36 = (336219, 51267866, 16179175, 9378929534) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_278_74_36 : statsWU 278 74 36 = (349206, 54826304, 16817536, 10354028126) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_280_74_36 : statsWU 280 74 36 = (352092, 55632941, 16959394, 10579483889) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_281_74_36 : statsWU 281 74 36 = (353535, 56038424, 17030323, 10693424612) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_282_74_36 : statsWU 282 74 36 = (354978, 56445350, 17101252, 10808177744) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_283_74_36 : statsWU 283 74 36 = (356421, 56853719, 17172181, 10923746171) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)

def baseRank_74_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_37 : buildWUTables 74 37 = (baseRank_74_37, tailRank_74_37) := by decide +kernel
private theorem baseStats_74_37 : tailBase 74 37 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_37 : tailPlate 74 37 = (1444, 71003) := by decide +kernel
theorem groupStats_187_74_37 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_188_74_37 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_224_74_37 : statsWU 224 74 37 = (271472, 35253455, 13001282, 5410113143) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_225_74_37 : statsWU 225 74 37 = (272916, 35578355, 13072285, 5483215643) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_250_74_37 : statsWU 250 74 37 = (309016, 44170155, 14847360, 7529941243) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_253_74_37 : statsWU 253 74 37 = (313348, 45261819, 15060369, 7805043459) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_263_74_37 : statsWU 263 74 37 = (327788, 48994559, 15770399, 8770075879) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_266_74_37 : statsWU 266 74 37 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_267_74_37 : statsWU 267 74 37 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_268_74_37 : statsWU 268 74 37 = (335008, 50915079, 16125414, 9280948639) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_278_74_37 : statsWU 278 74 37 = (349448, 54864419, 16835444, 10361212259) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_281_74_37 : statsWU 281 74 37 = (353780, 56077379, 17048453, 10700843947) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_282_74_37 : statsWU 282 74 37 = (355224, 56484587, 17119456, 10815676603) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_284_74_37 : statsWU 284 74 37 = (358112, 57303335, 17261462, 11047792383) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_285_74_37 : statsWU 285 74 37 = (359556, 57714875, 17332465, 11165081283) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)

def baseRank_74_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_38 : buildWUTables 74 38 = (baseRank_74_38, tailRank_74_38) := by decide +kernel
private theorem baseStats_74_38 : tailBase 74 38 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_38 : tailPlate 74 38 = (1444, 71003) := by decide +kernel
theorem groupStats_249_74_38 : statsWU 249 74 38 = (307572, 43809155, 14776357, 7439691243) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_253_74_38 : statsWU 253 74 38 = (313348, 45261819, 15060369, 7805043459) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_265_74_38 : statsWU 265 74 38 = (330676, 49758435, 15912405, 8972121803) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_266_74_38 : statsWU 266 74 38 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_267_74_38 : statsWU 267 74 38 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_278_74_38 : statsWU 278 74 38 = (349448, 54864419, 16835444, 10361212259) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_281_74_38 : statsWU 281 74 38 = (353780, 56077379, 17048453, 10700843947) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_282_74_38 : statsWU 282 74 38 = (355224, 56484587, 17119456, 10815676603) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)
theorem groupStats_285_74_38 : statsWU 285 74 38 = (359556, 57714875, 17332465, 11165081283) :=
  statsWU_of_cached (by decide) baseStats_74_38 plateStats_74_38 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece16

section BundlePiece17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q17 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_74_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_39 : buildWUTables 74 39 = (baseRank_74_39, tailRank_74_39) := by decide +kernel
private theorem baseStats_74_39 : tailBase 74 39 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_39 : tailPlate 74 39 = (1444, 71003) := by decide +kernel
theorem groupStats_225_74_39 : statsWU 225 74 39 = (272916, 35578355, 13072285, 5483215643) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_249_74_39 : statsWU 249 74 39 = (307572, 43809155, 14776357, 7439691243) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_253_74_39 : statsWU 253 74 39 = (313348, 45261819, 15060369, 7805043459) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_265_74_39 : statsWU 265 74 39 = (330676, 49758435, 15912405, 8972121803) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_266_74_39 : statsWU 266 74 39 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_267_74_39 : statsWU 267 74 39 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_278_74_39 : statsWU 278 74 39 = (349448, 54864419, 16835444, 10361212259) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_281_74_39 : statsWU 281 74 39 = (353780, 56077379, 17048453, 10700843947) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_282_74_39 : statsWU 282 74 39 = (355224, 56484587, 17119456, 10815676603) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)
theorem groupStats_285_74_39 : statsWU 285 74 39 = (359556, 57714875, 17332465, 11165081283) :=
  statsWU_of_cached (by decide) baseStats_74_39 plateStats_74_39 (by decide +kernel)

def baseRank_74_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_40 : buildWUTables 74 40 = (baseRank_74_40, tailRank_74_40) := by decide +kernel
private theorem baseStats_74_40 : tailBase 74 40 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_40 : tailPlate 74 40 = (1444, 71003) := by decide +kernel
theorem groupStats_225_74_40 : statsWU 225 74 40 = (272916, 35578355, 13072285, 5483215643) :=
  statsWU_of_cached (by decide) baseStats_74_40 plateStats_74_40 (by decide +kernel)
theorem groupStats_249_74_40 : statsWU 249 74 40 = (307572, 43809155, 14776357, 7439691243) :=
  statsWU_of_cached (by decide) baseStats_74_40 plateStats_74_40 (by decide +kernel)
theorem groupStats_265_74_40 : statsWU 265 74 40 = (330676, 49758435, 15912405, 8972121803) :=
  statsWU_of_cached (by decide) baseStats_74_40 plateStats_74_40 (by decide +kernel)
theorem groupStats_266_74_40 : statsWU 266 74 40 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_40 plateStats_74_40 (by decide +kernel)
theorem groupStats_267_74_40 : statsWU 267 74 40 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_40 plateStats_74_40 (by decide +kernel)

def baseRank_74_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_41 : buildWUTables 74 41 = (baseRank_74_41, tailRank_74_41) := by decide +kernel
private theorem baseStats_74_41 : tailBase 74 41 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_41 : tailPlate 74 41 = (1444, 71003) := by decide +kernel
theorem groupStats_249_74_41 : statsWU 249 74 41 = (307572, 43809155, 14776357, 7439691243) :=
  statsWU_of_cached (by decide) baseStats_74_41 plateStats_74_41 (by decide +kernel)
theorem groupStats_265_74_41 : statsWU 265 74 41 = (330676, 49758435, 15912405, 8972121803) :=
  statsWU_of_cached (by decide) baseStats_74_41 plateStats_74_41 (by decide +kernel)
theorem groupStats_266_74_41 : statsWU 266 74 41 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_41 plateStats_74_41 (by decide +kernel)
theorem groupStats_267_74_41 : statsWU 267 74 41 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_41 plateStats_74_41 (by decide +kernel)

def baseRank_74_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_42 : buildWUTables 74 42 = (baseRank_74_42, tailRank_74_42) := by decide +kernel
private theorem baseStats_74_42 : tailBase 74 42 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_42 : tailPlate 74 42 = (1444, 71003) := by decide +kernel
theorem groupStats_249_74_42 : statsWU 249 74 42 = (307572, 43809155, 14776357, 7439691243) :=
  statsWU_of_cached (by decide) baseStats_74_42 plateStats_74_42 (by decide +kernel)
theorem groupStats_265_74_42 : statsWU 265 74 42 = (330676, 49758435, 15912405, 8972121803) :=
  statsWU_of_cached (by decide) baseStats_74_42 plateStats_74_42 (by decide +kernel)
theorem groupStats_266_74_42 : statsWU 266 74 42 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_42 plateStats_74_42 (by decide +kernel)
theorem groupStats_267_74_42 : statsWU 267 74 42 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_42 plateStats_74_42 (by decide +kernel)

def baseRank_75_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData415
def tailRank_75_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData113
theorem rank_eq_75_34 : buildWUTables 75 34 = (baseRank_75_34, tailRank_75_34) := by decide +kernel
private theorem baseStats_75_34 : tailBase 75 34 = (55125, 2890265, 2370655, 164248735) := by decide +kernel
private theorem plateStats_75_34 : tailPlate 75 34 = (1470, 72975) := by decide +kernel
theorem groupStats_185_75_34 : statsWU 185 75 34 = (218295, 24102365, 10470880, 3089342935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_186_75_34 : statsWU 186 75 34 = (219765, 24375785, 10543855, 3140199055) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_217_75_34 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_224_75_34 : statsWU 224 75 34 = (275625, 35855015, 13316905, 5505897985) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_239_75_34 : statsWU 239 75 34 = (297675, 40970615, 14411530, 6693128785) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_247_75_34 : statsWU 247 75 34 = (309435, 43834175, 14995330, 7390467385) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_249_75_34 : statsWU 249 75 34 = (312375, 44564765, 15141280, 7572019735) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_269_75_34 : statsWU 269 75 34 = (341775, 52194065, 16600780, 9552800635) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_270_75_34 : statsWU 270 75 34 = (343245, 52590965, 16673755, 9659963635) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_271_75_34 : statsWU 271 75 34 = (344715, 52989335, 16746730, 9767921905) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_272_75_34 : statsWU 272 75 34 = (346185, 53389175, 16819705, 9876678385) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece17

section BundlePiece18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q18 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_75_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData416
def tailRank_75_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData120
theorem rank_eq_75_35 : buildWUTables 75 35 = (baseRank_75_35, tailRank_75_35) := by decide +kernel
private theorem baseStats_75_35 : tailBase 75 35 = (55350, 2902800, 2386950, 164973750) := by decide +kernel
private theorem plateStats_75_35 : tailPlate 75 35 = (1476, 73410) := by decide +kernel
theorem groupStats_184_75_35 : statsWU 184 75 35 = (217710, 23928420, 10462050, 3051491010) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_185_75_35 : statsWU 185 75 35 = (219186, 24201480, 10535460, 3102007110) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_214_75_35 : statsWU 214 75 35 = (261990, 32762280, 12664350, 4817163390) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_259_75_35 : statsWU 259 75 35 = (328410, 48503820, 15967800, 8559111210) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_265_75_35 : statsWU 265 75 35 = (337266, 50828520, 16408260, 9169370790) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_270_75_35 : statsWU 270 75 35 = (344646, 52806360, 16775310, 9699446670) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_271_75_35 : statsWU 271 75 35 = (346122, 53206356, 16848720, 9807845586) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_275_75_35 : statsWU 275 75 35 = (352026, 54821100, 17142360, 10249485450) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)

def baseRank_75_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData417
def tailRank_75_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData127
theorem rank_eq_75_36 : buildWUTables 75 36 = (baseRank_75_36, tailRank_75_36) := by decide +kernel
private theorem baseStats_75_36 : tailBase 75 36 = (55500, 2911160, 2397970, 165457340) := by decide +kernel
private theorem plateStats_75_36 : tailPlate 75 36 = (1480, 73704) := by decide +kernel
theorem groupStats_184_75_36 : statsWU 184 75 36 = (218300, 23993760, 10505410, 3059797140) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_185_75_36 : statsWU 185 75 36 = (219780, 24267560, 10579114, 3110450140) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_228_75_36 : statsWU 228 75 36 = (283420, 37441040, 13748386, 5847161060) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_258_75_36 : statsWU 258 75 36 = (327820, 48252440, 15959506, 8483063260) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)
theorem groupStats_275_75_36 : statsWU 275 75 36 = (352980, 54970160, 17212474, 10277298340) :=
  statsWU_of_cached (by decide) baseStats_75_36 plateStats_75_36 (by decide +kernel)

def baseRank_75_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_37 : buildWUTables 75 37 = (baseRank_75_37, tailRank_75_37) := by decide +kernel
private theorem baseStats_75_37 : tailBase 75 37 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_37 : tailPlate 75 37 = (1482, 73853) := by decide +kernel
theorem groupStats_184_75_37 : statsWU 184 75 37 = (218595, 24026431, 10527387, 3063950279) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_185_75_37 : statsWU 185 75 37 = (220077, 24300601, 10601240, 3114671729) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_245_75_37 : statsWU 245 75 37 = (308997, 43462861, 15032420, 7270807349) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_258_75_37 : statsWU 258 75 37 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_259_75_37 : statsWU 259 75 37 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_260_75_37 : statsWU 260 75 37 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_261_75_37 : statsWU 261 75 37 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_262_75_37 : statsWU 262 75 37 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_263_75_37 : statsWU 263 75 37 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_287_75_37 : statsWU 287 75 37 = (371241, 60050887, 18134246, 11700660959) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)

def baseRank_75_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_38 : buildWUTables 75 38 = (baseRank_75_38, tailRank_75_38) := by decide +kernel
private theorem baseStats_75_38 : tailBase 75 38 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_38 : tailPlate 75 38 = (1482, 73853) := by decide +kernel
theorem groupStats_242_75_38 : statsWU 242 75 38 = (304551, 42378037, 14810861, 7006107329) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_245_75_38 : statsWU 245 75 38 = (308997, 43462861, 15032420, 7270807349) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_259_75_38 : statsWU 259 75 38 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_260_75_38 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_261_75_38 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)
theorem groupStats_262_75_38 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_38 plateStats_75_38 (by decide +kernel)

def baseRank_75_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_39 : buildWUTables 75 39 = (baseRank_75_39, tailRank_75_39) := by decide +kernel
private theorem baseStats_75_39 : tailBase 75 39 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_39 : tailPlate 75 39 = (1482, 73853) := by decide +kernel
theorem groupStats_242_75_39 : statsWU 242 75 39 = (304551, 42378037, 14810861, 7006107329) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_258_75_39 : statsWU 258 75 39 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_259_75_39 : statsWU 259 75 39 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_260_75_39 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_261_75_39 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)
theorem groupStats_262_75_39 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_39 plateStats_75_39 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece18

section BundlePiece19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q19 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_75_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_40 : buildWUTables 75 40 = (baseRank_75_40, tailRank_75_40) := by decide +kernel
private theorem baseStats_75_40 : tailBase 75 40 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_40 : tailPlate 75 40 = (1482, 73853) := by decide +kernel
theorem groupStats_258_75_40 : statsWU 258 75 40 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_259_75_40 : statsWU 259 75 40 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_260_75_40 : statsWU 260 75 40 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_261_75_40 : statsWU 261 75 40 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)

def baseRank_75_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_41 : buildWUTables 75 41 = (baseRank_75_41, tailRank_75_41) := by decide +kernel
private theorem baseStats_75_41 : tailBase 75 41 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_41 : tailPlate 75 41 = (1482, 73853) := by decide +kernel
theorem groupStats_258_75_41 : statsWU 258 75 41 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_259_75_41 : statsWU 259 75 41 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_260_75_41 : statsWU 260 75 41 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)
theorem groupStats_261_75_41 : statsWU 261 75 41 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_41 plateStats_75_41 (by decide +kernel)

def baseRank_75_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_42 : buildWUTables 75 42 = (baseRank_75_42, tailRank_75_42) := by decide +kernel
private theorem baseStats_75_42 : tailBase 75 42 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_42 : tailPlate 75 42 = (1482, 73853) := by decide +kernel
theorem groupStats_258_75_42 : statsWU 258 75 42 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_259_75_42 : statsWU 259 75 42 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_260_75_42 : statsWU 260 75 42 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)
theorem groupStats_261_75_42 : statsWU 261 75 42 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_42 plateStats_75_42 (by decide +kernel)

def baseRank_76_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData419
def tailRank_76_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData114
theorem rank_eq_76_34 : buildWUTables 76 34 = (baseRank_76_34, tailRank_76_34) := by decide +kernel
private theorem baseStats_76_34 : tailBase 76 34 = (57190, 3038595, 2488850, 174993875) := by decide +kernel
private theorem plateStats_76_34 : tailPlate 76 34 = (1505, 75635) := by decide +kernel
theorem groupStats_244_76_34 : statsWU 244 76 34 = (311535, 43733795, 15271165, 7291566975) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)

def baseRank_76_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData420
def tailRank_76_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData121
theorem rank_eq_76_35 : buildWUTables 76 35 = (baseRank_76_35, tailRank_76_35) := by decide +kernel
private theorem baseStats_76_35 : tailBase 76 35 = (57456, 3053610, 2508240, 175873950) := by decide +kernel
private theorem plateStats_76_35 : tailPlate 76 35 = (1512, 76146) := by decide +kernel
theorem groupStats_198_76_35 : statsWU 198 76 35 = (243432, 28532322, 11874198, 3900911238) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_224_76_35 : statsWU 224 76 35 = (282744, 36846810, 13853994, 5661636750) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_233_76_35 : statsWU 233 76 35 = (296352, 39963042, 14539308, 6375344598) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_234_76_35 : statsWU 234 76 35 = (297864, 40316850, 14615454, 6458135670) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_235_76_35 : statsWU 235 76 35 = (299376, 40672170, 14691600, 6541635870) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece19

section BundlePiece20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q20 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_76_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData421
def tailRank_76_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData128
theorem rank_eq_76_36 : buildWUTables 76 36 = (baseRank_76_36, tailRank_76_36) := by decide +kernel
private theorem baseStats_76_36 : tailBase 76 36 = (57646, 3064340, 2522290, 176502950) := by decide +kernel
private theorem plateStats_76_36 : tailPlate 76 36 = (1517, 76516) := by decide +kernel
theorem groupStats_264_76_36 : statsWU 264 76 36 = (344359, 51805550, 16983814, 9315957680) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)
theorem groupStats_290_76_36 : statsWU 290 76 36 = (383801, 62750705, 18973230, 12355456805) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)

def baseRank_76_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData422
def tailRank_76_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData135
theorem rank_eq_76_37 : buildWUTables 76 37 = (baseRank_76_37, tailRank_76_37) := by decide +kernel
private theorem baseStats_76_37 : tailBase 76 37 = (57760, 3070780, 2530838, 176880500) := by decide +kernel
private theorem plateStats_76_37 : tailPlate 76 37 = (1520, 76741) := by decide +kernel
theorem groupStats_180_76_37 : statsWU 180 76 37 = (217360, 23499580, 10588643, 2938386100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_253_76_37 : statsWU 253 76 37 = (328320, 47577900, 16190736, 8212647780) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_254_76_37 : statsWU 254 76 37 = (329840, 47963980, 16267477, 8310712100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_255_76_37 : statsWU 255 76 37 = (331360, 48351580, 16344218, 8409550100) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_256_76_37 : statsWU 256 76 37 = (332880, 48740700, 16420959, 8509164820) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_257_76_37 : statsWU 257 76 37 = (334400, 49131340, 16497700, 8609559300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_258_76_37 : statsWU 258 76 37 = (335920, 49523500, 16574441, 8710736580) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_293_76_37 : statsWU 293 76 37 = (389120, 64206700, 19260376, 12768726180) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)

def baseRank_76_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_38 : buildWUTables 76 38 = (baseRank_76_38, tailRank_76_38) := by decide +kernel
private theorem baseStats_76_38 : tailBase 76 38 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_38 : tailPlate 76 38 = (1521, 76817) := by decide +kernel
theorem groupStats_240_76_38 : statsWU 240 76 38 = (308763, 42725397, 15208531, 7011452565) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_248_76_38 : statsWU 248 76 38 = (320931, 45700473, 15823067, 7738922529) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_253_76_38 : statsWU 253 76 38 = (328536, 47609328, 16207152, 8218060344) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_254_76_38 : statsWU 254 76 38 = (330057, 47995662, 16283969, 8316189180) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_255_76_38 : statsWU 255 76 38 = (331578, 48383517, 16360786, 8415092205) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_256_76_38 : statsWU 256 76 38 = (333099, 48772893, 16437603, 8514772461) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_257_76_38 : statsWU 257 76 38 = (334620, 49163790, 16514420, 8615232990) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)
theorem groupStats_292_76_38 : statsWU 292 76 38 = (387855, 63803415, 19203015, 12646559835) :=
  statsWU_of_cached (by decide) baseStats_76_38 plateStats_76_38 (by decide +kernel)

def baseRank_76_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_39 : buildWUTables 76 39 = (baseRank_76_39, tailRank_76_39) := by decide +kernel
private theorem baseStats_76_39 : tailBase 76 39 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_39 : tailPlate 76 39 = (1521, 76817) := by decide +kernel
theorem groupStats_252_76_39 : statsWU 252 76 39 = (327015, 47224515, 16130335, 8120702655) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_253_76_39 : statsWU 253 76 39 = (328536, 47609328, 16207152, 8218060344) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_254_76_39 : statsWU 254 76 39 = (330057, 47995662, 16283969, 8316189180) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_255_76_39 : statsWU 255 76 39 = (331578, 48383517, 16360786, 8415092205) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_256_76_39 : statsWU 256 76 39 = (333099, 48772893, 16437603, 8514772461) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)
theorem groupStats_257_76_39 : statsWU 257 76 39 = (334620, 49163790, 16514420, 8615232990) :=
  statsWU_of_cached (by decide) baseStats_76_39 plateStats_76_39 (by decide +kernel)

def baseRank_76_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_40 : buildWUTables 76 40 = (baseRank_76_40, tailRank_76_40) := by decide +kernel
private theorem baseStats_76_40 : tailBase 76 40 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_40 : tailPlate 76 40 = (1521, 76817) := by decide +kernel
theorem groupStats_252_76_40 : statsWU 252 76 40 = (327015, 47224515, 16130335, 8120702655) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_253_76_40 : statsWU 253 76 40 = (328536, 47609328, 16207152, 8218060344) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_254_76_40 : statsWU 254 76 40 = (330057, 47995662, 16283969, 8316189180) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_255_76_40 : statsWU 255 76 40 = (331578, 48383517, 16360786, 8415092205) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_256_76_40 : statsWU 256 76 40 = (333099, 48772893, 16437603, 8514772461) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_257_76_40 : statsWU 257 76 40 = (334620, 49163790, 16514420, 8615232990) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_267_76_40 : statsWU 267 76 40 = (349830, 53156415, 17282590, 9663422535) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece20

section BundlePiece21

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q21 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_76_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_41 : buildWUTables 76 41 = (baseRank_76_41, tailRank_76_41) := by decide +kernel
private theorem baseStats_76_41 : tailBase 76 41 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_41 : tailPlate 76 41 = (1521, 76817) := by decide +kernel
theorem groupStats_252_76_41 : statsWU 252 76 41 = (327015, 47224515, 16130335, 8120702655) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_253_76_41 : statsWU 253 76 41 = (328536, 47609328, 16207152, 8218060344) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_254_76_41 : statsWU 254 76 41 = (330057, 47995662, 16283969, 8316189180) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_255_76_41 : statsWU 255 76 41 = (331578, 48383517, 16360786, 8415092205) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_256_76_41 : statsWU 256 76 41 = (333099, 48772893, 16437603, 8514772461) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)
theorem groupStats_267_76_41 : statsWU 267 76 41 = (349830, 53156415, 17282590, 9663422535) :=
  statsWU_of_cached (by decide) baseStats_76_41 plateStats_76_41 (by decide +kernel)

def baseRank_76_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_42 : buildWUTables 76 42 = (baseRank_76_42, tailRank_76_42) := by decide +kernel
private theorem baseStats_76_42 : tailBase 76 42 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_42 : tailPlate 76 42 = (1521, 76817) := by decide +kernel
theorem groupStats_252_76_42 : statsWU 252 76 42 = (327015, 47224515, 16130335, 8120702655) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_253_76_42 : statsWU 253 76 42 = (328536, 47609328, 16207152, 8218060344) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_254_76_42 : statsWU 254 76 42 = (330057, 47995662, 16283969, 8316189180) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_255_76_42 : statsWU 255 76 42 = (331578, 48383517, 16360786, 8415092205) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_256_76_42 : statsWU 256 76 42 = (333099, 48772893, 16437603, 8514772461) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)
theorem groupStats_267_76_42 : statsWU 267 76 42 = (349830, 53156415, 17282590, 9663422535) :=
  statsWU_of_cached (by decide) baseStats_76_42 plateStats_76_42 (by decide +kernel)

def baseRank_77_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData424
def tailRank_77_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData122
theorem rank_eq_77_35 : buildWUTables 77 35 = (baseRank_77_35, tailRank_77_35) := by decide +kernel
private theorem baseStats_77_35 : tailBase 77 35 = (59598, 3209262, 2632896, 187285812) := by decide +kernel
private theorem plateStats_77_35 : tailPlate 77 35 = (1548, 78918) := by decide +kernel
theorem groupStats_203_77_35 : statsWU 203 77 35 = (256194, 30732702, 12655482, 4304792436) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_228_77_35 : statsWU 228 77 35 = (294894, 39091902, 14628432, 6112392036) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_229_77_35 : statsWU 229 77 35 = (296442, 39446394, 14707350, 6193570704) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_230_77_35 : statsWU 230 77 35 = (297990, 39802434, 14786268, 6275459904) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_231_77_35 : statsWU 231 77 35 = (299538, 40160022, 14865186, 6358062732) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_232_77_35 : statsWU 232 77 35 = (301086, 40519158, 14944104, 6441382284) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_233_77_35 : statsWU 233 77 35 = (302634, 40879842, 15023022, 6525421656) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_235_77_35 : statsWU 235 77 35 = (305730, 41605854, 15180858, 6695672244) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_236_77_35 : statsWU 236 77 35 = (307278, 41971182, 15259776, 6781889652) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_237_77_35 : statsWU 237 77 35 = (308826, 42338058, 15338694, 6868839264) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_241_77_35 : statsWU 241 77 35 = (315018, 43821042, 15654366, 7224021672) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_242_77_35 : statsWU 242 77 35 = (316566, 44195658, 15733284, 7314678744) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)

def baseRank_77_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData425
def tailRank_77_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData129
theorem rank_eq_77_36 : buildWUTables 77 36 = (baseRank_77_36, tailRank_77_36) := by decide +kernel
private theorem baseStats_77_36 : tailBase 77 36 = (59829, 3222478, 2650088, 188070778) := by decide +kernel
private theorem plateStats_77_36 : tailPlate 77 36 = (1554, 79365) := by decide +kernel
theorem groupStats_220_77_36 : statsWU 220 77 36 = (283605, 36453214, 14078648, 5509501354) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_252_77_36 : statsWU 252 77 36 = (333333, 48213886, 16618328, 8295139594) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_266_77_36 : statsWU 266 77 36 = (355089, 53859568, 17729438, 9760547608) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_282_77_36 : statsWU 282 77 36 = (379953, 60684736, 18999278, 11634584584) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_283_77_36 : statsWU 283 77 36 = (381507, 61124518, 19078643, 11759042890) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_284_77_36 : statsWU 284 77 36 = (383061, 61565854, 19158008, 11884382314) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_285_77_36 : statsWU 285 77 36 = (384615, 62008744, 19237373, 12010605964) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_286_77_36 : statsWU 286 77 36 = (386169, 62453188, 19316738, 12137716948) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_287_77_36 : statsWU 287 77 36 = (387723, 62899186, 19396103, 12265718374) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)
theorem groupStats_291_77_36 : statsWU 291 77 36 = (393939, 64698718, 19713563, 12786690658) :=
  statsWU_of_cached (by decide) baseStats_77_36 plateStats_77_36 (by decide +kernel)

def baseRank_77_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData426
def tailRank_77_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData136
theorem rank_eq_77_37 : buildWUTables 77 37 = (baseRank_77_37, tailRank_77_37) := by decide +kernel
private theorem baseStats_77_37 : tailBase 77 37 = (59983, 3231292, 2661710, 188594342) := by decide +kernel
private theorem plateStats_77_37 : tailPlate 77 37 = (1558, 79667) := by decide +kernel
theorem groupStats_219_77_37 : statsWU 219 77 37 = (282777, 36204804, 14054091, 5448315094) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_220_77_37 : statsWU 220 77 37 = (284335, 36547564, 14133758, 5523722294) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_282_77_37 : statsWU 282 77 37 = (380931, 60841458, 19073112, 11664571504) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_283_77_37 : statsWU 283 77 37 = (382489, 61282372, 19152779, 11789350166) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_284_77_37 : statsWU 284 77 37 = (384047, 61724844, 19232446, 11915012214) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_285_77_37 : statsWU 285 77 37 = (385605, 62168874, 19312113, 12041560764) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_286_77_37 : statsWU 286 77 37 = (387163, 62614462, 19391780, 12168998932) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_289_77_37 : statsWU 289 77 37 = (391837, 63960574, 19630781, 12556682304) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_290_77_37 : statsWU 290 77 37 = (393395, 64412394, 19710448, 12687710104) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece21

section BundlePiece22

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q22 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_77_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_38 : buildWUTables 77 38 = (baseRank_77_38, tailRank_77_38) := by decide +kernel
private theorem baseStats_77_38 : tailBase 77 38 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_38 : tailPlate 77 38 = (1560, 79820) := by decide +kernel
theorem groupStats_247_77_38 : statsWU 247 77 38 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_248_77_38 : statsWU 248 77 38 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_249_77_38 : statsWU 249 77 38 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_250_77_38 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_251_77_38 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_252_77_38 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_253_77_38 : statsWU 253 77 38 = (336180, 48795500, 16795740, 8427080480) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_259_77_38 : statsWU 259 77 38 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_260_77_38 : statsWU 260 77 38 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_261_77_38 : statsWU 261 77 38 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_262_77_38 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_263_77_38 : statsWU 263 77 38 = (351780, 52828100, 17593940, 9469636280) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_269_77_38 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_276_77_38 : statsWU 276 77 38 = (372060, 58303700, 18631600, 10948332200) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_281_77_38 : statsWU 281 77 38 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_282_77_38 : statsWU 282 77 38 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_283_77_38 : statsWU 283 77 38 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_284_77_38 : statsWU 284 77 38 = (384540, 61804340, 19270160, 11930327240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_285_77_38 : statsWU 285 77 38 = (386100, 62248940, 19349980, 12057038240) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_286_77_38 : statsWU 286 77 38 = (387660, 62695100, 19429800, 12184640000) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_287_77_38 : statsWU 287 77 38 = (389220, 63142820, 19509620, 12313135640) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_288_77_38 : statsWU 288 77 38 = (390780, 63592100, 19589440, 12442528280) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
theorem groupStats_289_77_38 : statsWU 289 77 38 = (392340, 64042940, 19669260, 12572821040) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)

def baseRank_77_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_39 : buildWUTables 77 39 = (baseRank_77_39, tailRank_77_39) := by decide +kernel
private theorem baseStats_77_39 : tailBase 77 39 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_39 : tailPlate 77 39 = (1560, 79820) := by decide +kernel
theorem groupStats_243_77_39 : statsWU 243 77 39 = (320580, 44918900, 15997540, 7463616680) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_247_77_39 : statsWU 247 77 39 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_248_77_39 : statsWU 248 77 39 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_249_77_39 : statsWU 249 77 39 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_250_77_39 : statsWU 250 77 39 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_251_77_39 : statsWU 251 77 39 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_252_77_39 : statsWU 252 77 39 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_257_77_39 : statsWU 257 77 39 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_258_77_39 : statsWU 258 77 39 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_259_77_39 : statsWU 259 77 39 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_260_77_39 : statsWU 260 77 39 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_261_77_39 : statsWU 261 77 39 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_262_77_39 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_281_77_39 : statsWU 281 77 39 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_282_77_39 : statsWU 282 77 39 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_283_77_39 : statsWU 283 77 39 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_284_77_39 : statsWU 284 77 39 = (384540, 61804340, 19270160, 11930327240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_285_77_39 : statsWU 285 77 39 = (386100, 62248940, 19349980, 12057038240) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_287_77_39 : statsWU 287 77 39 = (389220, 63142820, 19509620, 12313135640) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)
theorem groupStats_288_77_39 : statsWU 288 77 39 = (390780, 63592100, 19589440, 12442528280) :=
  statsWU_of_cached (by decide) baseStats_77_39 plateStats_77_39 (by decide +kernel)

def baseRank_77_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_40 : buildWUTables 77 40 = (baseRank_77_40, tailRank_77_40) := by decide +kernel
private theorem baseStats_77_40 : tailBase 77 40 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_40 : tailPlate 77 40 = (1560, 79820) := by decide +kernel
theorem groupStats_233_77_40 : statsWU 233 77 40 = (304980, 41198300, 15199340, 6576124880) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_246_77_40 : statsWU 246 77 40 = (325260, 46065500, 16237000, 7744536800) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_247_77_40 : statsWU 247 77 40 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_248_77_40 : statsWU 248 77 40 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_249_77_40 : statsWU 249 77 40 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_250_77_40 : statsWU 250 77 40 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_251_77_40 : statsWU 251 77 40 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_252_77_40 : statsWU 252 77 40 = (334620, 48400820, 16715920, 8327226440) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_256_77_40 : statsWU 256 77 40 = (340860, 49988900, 17035200, 8731400600) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_257_77_40 : statsWU 257 77 40 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_258_77_40 : statsWU 258 77 40 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_259_77_40 : statsWU 259 77 40 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_260_77_40 : statsWU 260 77 40 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_261_77_40 : statsWU 261 77 40 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_262_77_40 : statsWU 262 77 40 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_275_77_40 : statsWU 275 77 40 = (370500, 57873140, 18551780, 10829497640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_281_77_40 : statsWU 281 77 40 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_282_77_40 : statsWU 282 77 40 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_283_77_40 : statsWU 283 77 40 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)
theorem groupStats_287_77_40 : statsWU 287 77 40 = (389220, 63142820, 19509620, 12313135640) :=
  statsWU_of_cached (by decide) baseStats_77_40 plateStats_77_40 (by decide +kernel)

def baseRank_77_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_41 : buildWUTables 77 41 = (baseRank_77_41, tailRank_77_41) := by decide +kernel
private theorem baseStats_77_41 : tailBase 77 41 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_41 : tailPlate 77 41 = (1560, 79820) := by decide +kernel
theorem groupStats_233_77_41 : statsWU 233 77 41 = (304980, 41198300, 15199340, 6576124880) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_246_77_41 : statsWU 246 77 41 = (325260, 46065500, 16237000, 7744536800) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_247_77_41 : statsWU 247 77 41 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_248_77_41 : statsWU 248 77 41 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_249_77_41 : statsWU 249 77 41 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_250_77_41 : statsWU 250 77 41 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_251_77_41 : statsWU 251 77 41 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_256_77_41 : statsWU 256 77 41 = (340860, 49988900, 17035200, 8731400600) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_257_77_41 : statsWU 257 77 41 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_258_77_41 : statsWU 258 77 41 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_259_77_41 : statsWU 259 77 41 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_260_77_41 : statsWU 260 77 41 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_261_77_41 : statsWU 261 77 41 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_262_77_41 : statsWU 262 77 41 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_275_77_41 : statsWU 275 77 41 = (370500, 57873140, 18551780, 10829497640) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_281_77_41 : statsWU 281 77 41 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_282_77_41 : statsWU 282 77 41 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)
theorem groupStats_283_77_41 : statsWU 283 77 41 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_41 plateStats_77_41 (by decide +kernel)

def baseRank_77_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_42 : buildWUTables 77 42 = (baseRank_77_42, tailRank_77_42) := by decide +kernel
private theorem baseStats_77_42 : tailBase 77 42 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_42 : tailPlate 77 42 = (1560, 79820) := by decide +kernel
theorem groupStats_233_77_42 : statsWU 233 77 42 = (304980, 41198300, 15199340, 6576124880) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_246_77_42 : statsWU 246 77 42 = (325260, 46065500, 16237000, 7744536800) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_247_77_42 : statsWU 247 77 42 = (326820, 46450820, 16316820, 7839710840) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_248_77_42 : statsWU 248 77 42 = (328380, 46837700, 16396640, 7935657080) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_249_77_42 : statsWU 249 77 42 = (329940, 47226140, 16476460, 8032378640) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_250_77_42 : statsWU 250 77 42 = (331500, 47616140, 16556280, 8129878640) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_251_77_42 : statsWU 251 77 42 = (333060, 48007700, 16636100, 8228160200) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_256_77_42 : statsWU 256 77 42 = (340860, 49988900, 17035200, 8731400600) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_257_77_42 : statsWU 257 77 42 = (342420, 50389820, 17115020, 8834437040) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_258_77_42 : statsWU 258 77 42 = (343980, 50792300, 17194840, 8938276880) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_259_77_42 : statsWU 259 77 42 = (345540, 51196340, 17274660, 9042923240) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_260_77_42 : statsWU 260 77 42 = (347100, 51601940, 17354480, 9148379240) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_261_77_42 : statsWU 261 77 42 = (348660, 52009100, 17434300, 9254648000) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_262_77_42 : statsWU 262 77 42 = (350220, 52417820, 17514120, 9361732640) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_281_77_42 : statsWU 281 77 42 = (379860, 60479900, 19030700, 11555507600) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_282_77_42 : statsWU 282 77 42 = (381420, 60919820, 19110520, 11679565040) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)
theorem groupStats_283_77_42 : statsWU 283 77 42 = (382980, 61361300, 19190340, 11804503880) :=
  statsWU_of_cached (by decide) baseStats_77_42 plateStats_77_42 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece22

section BundlePiece23

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q23 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_78_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData428
def tailRank_78_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData123
theorem rank_eq_78_35 : buildWUTables 78 35 = (baseRank_78_35, tailRank_78_35) := by decide +kernel
private theorem baseStats_78_35 : tailBase 78 35 = (61776, 3369828, 2760954, 199224564) := by decide +kernel
private theorem plateStats_78_35 : tailPlate 78 35 = (1584, 81726) := by decide +kernel
theorem groupStats_287_78_35 : statsWU 287 78 35 = (394416, 64076628, 19923414, 12500639844) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)
theorem groupStats_288_78_35 : statsWU 288 78 35 = (396000, 64532820, 20005140, 12632023140) :=
  statsWU_of_cached (by decide) baseStats_78_35 plateStats_78_35 (by decide +kernel)

def baseRank_78_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData429
def tailRank_78_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData130
theorem rank_eq_78_36 : buildWUTables 78 36 = (baseRank_78_36, tailRank_78_36) := by decide +kernel
private theorem baseStats_78_36 : tailBase 78 36 = (62049, 3385648, 2781401, 200176438) := by decide +kernel
private theorem plateStats_78_36 : tailPlate 78 36 = (1591, 82251) := by decide +kernel
theorem groupStats_203_78_36 : statsWU 203 78 36 = (262515, 31551121, 13145027, 4422625207) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_278_78_36 : statsWU 278 78 36 = (381840, 60308446, 19313852, 11409064182) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_279_78_36 : statsWU 279 78 36 = (383431, 60752335, 19396103, 11532909213) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_280_78_36 : statsWU 280 78 36 = (385022, 61197815, 19478354, 11657643613) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_281_78_36 : statsWU 281 78 36 = (386613, 61644886, 19560605, 11783270564) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_282_78_36 : statsWU 282 78 36 = (388204, 62093548, 19642856, 11909793248) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_283_78_36 : statsWU 283 78 36 = (389795, 62543801, 19725107, 12037214847) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_284_78_36 : statsWU 284 78 36 = (391386, 62995645, 19807358, 12165538543) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_285_78_36 : statsWU 285 78 36 = (392977, 63449080, 19889609, 12294767518) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_286_78_36 : statsWU 286 78 36 = (394568, 63904106, 19971860, 12424904954) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_287_78_36 : statsWU 287 78 36 = (396159, 64360723, 20054111, 12555954033) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_288_78_36 : statsWU 288 78 36 = (397750, 64818931, 20136362, 12687917937) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_289_78_36 : statsWU 289 78 36 = (399341, 65278730, 20218613, 12820799848) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)

def baseRank_78_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData430
def tailRank_78_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData137
theorem rank_eq_78_37 : buildWUTables 78 37 = (baseRank_78_37, tailRank_78_37) := by decide +kernel
private theorem baseStats_78_37 : tailBase 78 37 = (62244, 3396953, 2796211, 200856733) := by decide +kernel
private theorem plateStats_78_37 : tailPlate 78 37 = (1596, 82631) := by decide +kernel
theorem groupStats_195_78_37 : statsWU 195 78 37 = (250572, 29103725, 12546669, 3928338673) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_203_78_37 : statsWU 203 78 37 = (263340, 31650941, 13207717, 4436575297) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_204_78_37 : statsWU 204 78 37 = (264936, 31976525, 13290348, 4502994433) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_220_78_37 : statsWU 220 78 37 = (290472, 37402925, 14612444, 5656647073) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_227_78_37 : statsWU 227 78 37 = (301644, 39905453, 15190861, 6217258033) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_277_78_37 : statsWU 277 78 37 = (381444, 60054953, 19322411, 11321625133) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_278_78_37 : statsWU 278 78 37 = (383040, 60498641, 19405042, 11444970397) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_279_78_37 : statsWU 279 78 37 = (384636, 60943925, 19487673, 11569204633) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_280_78_37 : statsWU 280 78 37 = (386232, 61390805, 19570304, 11694331033) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_281_78_37 : statsWU 281 78 37 = (387828, 61839281, 19652935, 11820352789) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_282_78_37 : statsWU 282 78 37 = (389424, 62289353, 19735566, 11947273093) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_283_78_37 : statsWU 283 78 37 = (391020, 62741021, 19818197, 12075095137) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_284_78_37 : statsWU 284 78 37 = (392616, 63194285, 19900828, 12203822113) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_285_78_37 : statsWU 285 78 37 = (394212, 63649145, 19983459, 12333457213) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_286_78_37 : statsWU 286 78 37 = (395808, 64105601, 20066090, 12464003629) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_287_78_37 : statsWU 287 78 37 = (397404, 64563653, 20148721, 12595464553) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_288_78_37 : statsWU 288 78 37 = (399000, 65023301, 20231352, 12727843177) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_291_78_37 : statsWU 291 78 37 = (403788, 66411821, 20479245, 13130517169) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)

def baseRank_78_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData431
def tailRank_78_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData145
theorem rank_eq_78_38 : buildWUTables 78 38 = (baseRank_78_38, tailRank_78_38) := by decide +kernel
private theorem baseStats_78_38 : tailBase 78 38 = (62361, 3403738, 2805218, 201265064) := by decide +kernel
private theorem plateStats_78_38 : tailPlate 78 38 = (1599, 82862) := by decide +kernel
theorem groupStats_204_78_38 : statsWU 204 78 38 = (265434, 32037031, 13328692, 4511489489) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_243_78_38 : statsWU 243 78 38 = (327795, 46005895, 16560310, 7648414085) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_244_78_38 : statsWU 244 78 38 = (329394, 46396051, 16643172, 7743612149) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_245_78_38 : statsWU 245 78 38 = (330993, 46787806, 16726034, 7839592124) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_246_78_38 : statsWU 246 78 38 = (332592, 47181160, 16808896, 7936357208) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_247_78_38 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_248_78_38 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_250_78_38 : statsWU 250 78 38 = (338988, 48770566, 17140344, 8331332594) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_251_78_38 : statsWU 251 78 38 = (340587, 49171915, 17223206, 8432071193) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_252_78_38 : statsWU 252 78 38 = (342186, 49574863, 17306068, 8533614089) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_253_78_38 : statsWU 253 78 38 = (343785, 49979410, 17388930, 8635964480) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_254_78_38 : statsWU 254 78 38 = (345384, 50385556, 17471792, 8739125564) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_255_78_38 : statsWU 255 78 38 = (346983, 50793301, 17554654, 8843100539) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_256_78_38 : statsWU 256 78 38 = (348582, 51202645, 17637516, 8947892603) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_257_78_38 : statsWU 257 78 38 = (350181, 51613588, 17720378, 9053504954) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_258_78_38 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_262_78_38 : statsWU 262 78 38 = (358176, 53692288, 18134688, 9593982944) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_264_78_38 : statsWU 264 78 38 = (361374, 54534961, 18300412, 9816028079) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_270_78_38 : statsWU 270 78 38 = (370968, 57101356, 18797584, 10502566724) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_271_78_38 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_272_78_38 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_276_78_38 : statsWU 276 78 38 = (380562, 59725315, 19294756, 11220247493) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_277_78_38 : statsWU 277 78 38 = (382161, 60168238, 19377618, 11342937164) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_278_78_38 : statsWU 278 78 38 = (383760, 60612760, 19460480, 11466514280) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_279_78_38 : statsWU 279 78 38 = (385359, 61058881, 19543342, 11590982039) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_280_78_38 : statsWU 280 78 38 = (386958, 61506601, 19626204, 11716343639) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_281_78_38 : statsWU 281 78 38 = (388557, 61955920, 19709066, 11842602278) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_282_78_38 : statsWU 282 78 38 = (390156, 62406838, 19791928, 11969761154) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_283_78_38 : statsWU 283 78 38 = (391755, 62859355, 19874790, 12097823465) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_284_78_38 : statsWU 284 78 38 = (393354, 63313471, 19957652, 12226792409) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_285_78_38 : statsWU 285 78 38 = (394953, 63769186, 20040514, 12356671184) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_286_78_38 : statsWU 286 78 38 = (396552, 64226500, 20123376, 12487462988) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_287_78_38 : statsWU 287 78 38 = (398151, 64685413, 20206238, 12619171019) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_288_78_38 : statsWU 288 78 38 = (399750, 65145925, 20289100, 12751798475) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)
theorem groupStats_290_78_38 : statsWU 290 78 38 = (402948, 66071746, 20454824, 13019824454) :=
  statsWU_of_cached (by decide) baseStats_78_38 plateStats_78_38 (by decide +kernel)

def baseRank_78_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_39 : buildWUTables 78 39 = (baseRank_78_39, tailRank_78_39) := by decide +kernel
private theorem baseStats_78_39 : tailBase 78 39 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_39 : tailPlate 78 39 = (1600, 82940) := by decide +kernel
theorem groupStats_204_78_39 : statsWU 204 78 39 = (265600, 32057200, 13341640, 4514321200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_232_78_39 : statsWU 232 78 39 = (310400, 41846000, 15663960, 6656097200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_243_78_39 : statsWU 243 78 39 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_244_78_39 : statsWU 244 78 39 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_245_78_39 : statsWU 245 78 39 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_246_78_39 : statsWU 246 78 39 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_247_78_39 : statsWU 247 78 39 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_249_78_39 : statsWU 249 78 39 = (337600, 48401200, 17073940, 8236553200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_250_78_39 : statsWU 250 78 39 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_251_78_39 : statsWU 251 78 39 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_252_78_39 : statsWU 252 78 39 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_253_78_39 : statsWU 253 78 39 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_254_78_39 : statsWU 254 78 39 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_255_78_39 : statsWU 255 78 39 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_256_78_39 : statsWU 256 78 39 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_257_78_39 : statsWU 257 78 39 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_258_78_39 : statsWU 258 78 39 = (352000, 52058800, 17820400, 9165679600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_263_78_39 : statsWU 263 78 39 = (360000, 54146800, 18235100, 9710663600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_264_78_39 : statsWU 264 78 39 = (361600, 54569200, 18318040, 9822177200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_265_78_39 : statsWU 265 78 39 = (363200, 54993200, 18400980, 9934537200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_269_78_39 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_270_78_39 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_271_78_39 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_276_78_39 : statsWU 276 78 39 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_277_78_39 : statsWU 277 78 39 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_278_78_39 : statsWU 278 78 39 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_279_78_39 : statsWU 279 78 39 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_280_78_39 : statsWU 280 78 39 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_281_78_39 : statsWU 281 78 39 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_282_78_39 : statsWU 282 78 39 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_283_78_39 : statsWU 283 78 39 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_284_78_39 : statsWU 284 78 39 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_285_78_39 : statsWU 285 78 39 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_286_78_39 : statsWU 286 78 39 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_287_78_39 : statsWU 287 78 39 = (398400, 64726000, 20225660, 12627073200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_289_78_39 : statsWU 289 78 39 = (401600, 65649200, 20391540, 12893417200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)
theorem groupStats_290_78_39 : statsWU 290 78 39 = (403200, 66113200, 20474480, 13027977200) :=
  statsWU_of_cached (by decide) baseStats_78_39 plateStats_78_39 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece23
