import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_65_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_34 : buildWUTables 65 34 = (baseRank_65_34, tailRank_65_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_65_34
theorem groupStats_258_65_34 : statsWU 258 65 34 = (254133, 36807958, 10760354, 6441320842) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_65_34
theorem groupStats_259_65_34 : statsWU 259 65 34 = (255255, 37098556, 10808787, 6516585724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_65_34
theorem groupStats_260_65_34 : statsWU 260 65 34 = (256377, 37390276, 10857220, 6592432924) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_65_34
theorem groupStats_261_65_34 : statsWU 261 65 34 = (257499, 37683118, 10905653, 6668864686) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_65_34
theorem groupStats_262_65_34 : statsWU 262 65 34 = (258621, 37977082, 10954086, 6745883254) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_65_34

def baseRank_65_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData373
def tailRank_65_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_65_35 : buildWUTables 65 35 = (baseRank_65_35, tailRank_65_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_65_35
theorem groupStats_258_65_35 : statsWU 258 65 35 = (254133, 36807958, 10760354, 6441320842) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_65_35
theorem groupStats_259_65_35 : statsWU 259 65 35 = (255255, 37098556, 10808787, 6516585724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_65_35
theorem groupStats_260_65_35 : statsWU 260 65 35 = (256377, 37390276, 10857220, 6592432924) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_65_35
theorem groupStats_261_65_35 : statsWU 261 65 35 = (257499, 37683118, 10905653, 6668864686) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_65_35

def baseRank_66_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData374
def tailRank_66_29 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData69
theorem rank_eq_66_29 : buildWUTables 66 29 = (baseRank_66_29, tailRank_66_29) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_29
theorem groupStats_167_66_29 : statsWU 167 66 29 = (153900, 15278755, 6480935, 1765491875) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_66_29
theorem groupStats_184_66_29 : statsWU 184 66 29 = (173280, 18689635, 7325070, 2366271875) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_66_29
theorem groupStats_185_66_29 : statsWU 185 66 29 = (174420, 18900535, 7374725, 2405288375) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_66_29

def baseRank_66_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData375
def tailRank_66_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData76
theorem rank_eq_66_30 : buildWUTables 66 30 = (baseRank_66_30, tailRank_66_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_30
private theorem baseStats_66_30 : tailBase 66 30 = (37851, 1743440, 1430650, 87080240) := by decide +kernel
private theorem plateStats_66_30 : tailPlate 66 30 = (1147, 50096) := by decide +kernel
theorem groupStats_141_66_30 : statsWU 141 66 30 = (125023, 10765742, 5237946, 1062840022) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_66_30
theorem groupStats_142_66_30 : statsWU 142 66 30 = (126170, 10928616, 5288042, 1085968130) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_66_30
theorem groupStats_143_66_30 : statsWU 143 66 30 = (127317, 11092637, 5338138, 1109423133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_66_30
theorem groupStats_144_66_30 : statsWU 144 66 30 = (128464, 11257805, 5388234, 1133207325) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_66_30
theorem groupStats_145_66_30 : statsWU 145 66 30 = (129611, 11424120, 5438330, 1157323000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_66_30
theorem groupStats_146_66_30 : statsWU 146 66 30 = (130758, 11591582, 5488426, 1181772452) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_66_30
theorem groupStats_147_66_30 : statsWU 147 66 30 = (131905, 11760191, 5538522, 1206557975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_66_30
theorem groupStats_148_66_30 : statsWU 148 66 30 = (133052, 11929947, 5588618, 1231681863) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_66_30
theorem groupStats_149_66_30 : statsWU 149 66 30 = (134199, 12100850, 5638714, 1257146410) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_149_66_30
theorem groupStats_150_66_30 : statsWU 150 66 30 = (135346, 12272900, 5688810, 1282953910) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_151_66_30 : statsWU 151 66 30 = (136493, 12446097, 5738906, 1309106657) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_151_66_30
theorem groupStats_152_66_30 : statsWU 152 66 30 = (137640, 12620441, 5789002, 1335606945) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_152_66_30
theorem groupStats_153_66_30 : statsWU 153 66 30 = (138787, 12795932, 5839098, 1362457068) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_153_66_30
theorem groupStats_154_66_30 : statsWU 154 66 30 = (139934, 12972570, 5889194, 1389659320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_66_30
theorem groupStats_155_66_30 : statsWU 155 66 30 = (141081, 13150355, 5939290, 1417215995) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_66_30
theorem groupStats_156_66_30 : statsWU 156 66 30 = (142228, 13329287, 5989386, 1445129387) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_66_30
theorem groupStats_157_66_30 : statsWU 157 66 30 = (143375, 13509366, 6039482, 1473401790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_66_30
theorem groupStats_158_66_30 : statsWU 158 66 30 = (144522, 13690592, 6089578, 1502035498) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_66_30
theorem groupStats_159_66_30 : statsWU 159 66 30 = (145669, 13872965, 6139674, 1531032805) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_66_30
theorem groupStats_160_66_30 : statsWU 160 66 30 = (146816, 14056485, 6189770, 1560396005) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_66_30
theorem groupStats_161_66_30 : statsWU 161 66 30 = (147963, 14241152, 6239866, 1590127392) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_66_30
theorem groupStats_162_66_30 : statsWU 162 66 30 = (149110, 14426966, 6289962, 1620229260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_66_30
theorem groupStats_163_66_30 : statsWU 163 66 30 = (150257, 14613927, 6340058, 1650703903) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_66_30
theorem groupStats_167_66_30 : statsWU 167 66 30 = (154845, 15373241, 6540442, 1776376105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_66_30
theorem groupStats_168_66_30 : statsWU 168 66 30 = (155992, 15565937, 6590538, 1808749033) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_66_30
theorem groupStats_169_66_30 : statsWU 169 66 30 = (157139, 15759780, 6640634, 1841508500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_66_30
theorem groupStats_174_66_30 : statsWU 174 66 30 = (162874, 16746200, 6891114, 2011184210) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_66_30
theorem groupStats_175_66_30 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_66_30
theorem groupStats_176_66_30 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_66_30
theorem groupStats_177_66_30 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_177_66_30
theorem groupStats_178_66_30 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_178_66_30
theorem groupStats_180_66_30 : statsWU 180 66 30 = (169756, 17967755, 7191690, 2228030295) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_66_30
theorem groupStats_181_66_30 : statsWU 181 66 30 = (170903, 18175362, 7241786, 2265607162) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_66_30
theorem groupStats_183_66_30 : statsWU 183 66 30 = (173197, 18594017, 7341978, 2342012273) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_66_30
theorem groupStats_184_66_30 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_66_30
theorem groupStats_191_66_30 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_66_30
theorem groupStats_254_66_30 : statsWU 254 66 30 = (254634, 36428720, 10898794, 6282015770) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_66_30
theorem groupStats_255_66_30 : statsWU 255 66 30 = (255781, 36721205, 10948890, 6356599445) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_66_30
theorem groupStats_256_66_30 : statsWU 256 66 30 = (256928, 37014837, 10998986, 6431769237) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_66_30
theorem groupStats_257_66_30 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_66_30
theorem groupStats_258_66_30 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_66_30
theorem groupStats_259_66_30 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_66_30
theorem groupStats_260_66_30 : statsWU 260 66 30 = (261516, 38200835, 11199370, 6738355455) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_66_30
theorem groupStats_261_66_30 : statsWU 261 66 30 = (262663, 38500202, 11249466, 6816490242) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_66_30
theorem groupStats_262_66_30 : statsWU 262 66 30 = (263810, 38800716, 11299562, 6895224910) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_66_30
theorem groupStats_263_66_30 : statsWU 263 66 30 = (264957, 39102377, 11349658, 6974561753) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_66_30
theorem groupStats_264_66_30 : statsWU 264 66 30 = (266104, 39405185, 11399754, 7054503065) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_66_30
theorem groupStats_265_66_30 : statsWU 265 66 30 = (267251, 39709140, 11449850, 7135051140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_66_30
theorem groupStats_266_66_30 : statsWU 266 66 30 = (268398, 40014242, 11499946, 7216208272) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_66_30
theorem groupStats_267_66_30 : statsWU 267 66 30 = (269545, 40320491, 11550042, 7297976755) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_66_30

def baseRank_66_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData376
def tailRank_66_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData82
theorem rank_eq_66_31 : buildWUTables 66 31 = (baseRank_66_31, tailRank_66_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_31
private theorem baseStats_66_31 : tailBase 66 31 = (38016, 1751520, 1441200, 87491040) := by decide +kernel
private theorem plateStats_66_31 : tailPlate 66 31 = (1152, 50416) := by decide +kernel
theorem groupStats_141_66_31 : statsWU 141 66 31 = (125568, 10813152, 5272816, 1067504352) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_141_66_31
theorem groupStats_142_66_31 : statsWU 142 66 31 = (126720, 10976736, 5323232, 1090733280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_142_66_31
theorem groupStats_143_66_31 : statsWU 143 66 31 = (127872, 11141472, 5373648, 1114290528) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_66_31
theorem groupStats_144_66_31 : statsWU 144 66 31 = (129024, 11307360, 5424064, 1138178400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_66_31
theorem groupStats_145_66_31 : statsWU 145 66 31 = (130176, 11474400, 5474480, 1162399200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_66_31
theorem groupStats_146_66_31 : statsWU 146 66 31 = (131328, 11642592, 5524896, 1186955232) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_66_31
theorem groupStats_147_66_31 : statsWU 147 66 31 = (132480, 11811936, 5575312, 1211848800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_66_31
theorem groupStats_148_66_31 : statsWU 148 66 31 = (133632, 11982432, 5625728, 1237082208) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_66_31
theorem groupStats_149_66_31 : statsWU 149 66 31 = (134784, 12154080, 5676144, 1262657760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_149_66_31
theorem groupStats_150_66_31 : statsWU 150 66 31 = (135936, 12326880, 5726560, 1288577760) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_151_66_31 : statsWU 151 66 31 = (137088, 12500832, 5776976, 1314844512) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_151_66_31
theorem groupStats_152_66_31 : statsWU 152 66 31 = (138240, 12675936, 5827392, 1341460320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_152_66_31
theorem groupStats_153_66_31 : statsWU 153 66 31 = (139392, 12852192, 5877808, 1368427488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_153_66_31
theorem groupStats_154_66_31 : statsWU 154 66 31 = (140544, 13029600, 5928224, 1395748320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_66_31
theorem groupStats_155_66_31 : statsWU 155 66 31 = (141696, 13208160, 5978640, 1423425120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_66_31
theorem groupStats_156_66_31 : statsWU 156 66 31 = (142848, 13387872, 6029056, 1451460192) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_66_31
theorem groupStats_157_66_31 : statsWU 157 66 31 = (144000, 13568736, 6079472, 1479855840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_66_31
theorem groupStats_158_66_31 : statsWU 158 66 31 = (145152, 13750752, 6129888, 1508614368) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_66_31
theorem groupStats_159_66_31 : statsWU 159 66 31 = (146304, 13933920, 6180304, 1537738080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_66_31
theorem groupStats_160_66_31 : statsWU 160 66 31 = (147456, 14118240, 6230720, 1567229280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_66_31
theorem groupStats_161_66_31 : statsWU 161 66 31 = (148608, 14303712, 6281136, 1597090272) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_66_31
theorem groupStats_162_66_31 : statsWU 162 66 31 = (149760, 14490336, 6331552, 1627323360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_66_31
theorem groupStats_163_66_31 : statsWU 163 66 31 = (150912, 14678112, 6381968, 1657930848) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_66_31
theorem groupStats_166_66_31 : statsWU 166 66 31 = (154368, 15248352, 6533216, 1752022752) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_66_31
theorem groupStats_167_66_31 : statsWU 167 66 31 = (155520, 15440736, 6583632, 1784150880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_66_31
theorem groupStats_168_66_31 : statsWU 168 66 31 = (156672, 15634272, 6634048, 1816664928) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_66_31
theorem groupStats_169_66_31 : statsWU 169 66 31 = (157824, 15828960, 6684464, 1849567200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_66_31
theorem groupStats_174_66_31 : statsWU 174 66 31 = (163584, 16819680, 6936544, 2019982560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_66_31
theorem groupStats_175_66_31 : statsWU 175 66 31 = (164736, 17021280, 6986960, 2055262560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_66_31
theorem groupStats_176_66_31 : statsWU 176 66 31 = (165888, 17224032, 7037376, 2090946912) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_66_31
theorem groupStats_177_66_31 : statsWU 177 66 31 = (167040, 17427936, 7087792, 2127037920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_177_66_31
theorem groupStats_178_66_31 : statsWU 178 66 31 = (168192, 17632992, 7138208, 2163537888) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_178_66_31
theorem groupStats_180_66_31 : statsWU 180 66 31 = (170496, 18046560, 7239040, 2237773920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_66_31
theorem groupStats_181_66_31 : statsWU 181 66 31 = (171648, 18255072, 7289456, 2275514592) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_66_31
theorem groupStats_253_66_31 : statsWU 253 66 31 = (254592, 36295392, 10919408, 6235109088) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_66_31
theorem groupStats_254_66_31 : statsWU 254 66 31 = (255744, 36588000, 10969824, 6309431520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_66_31
theorem groupStats_255_66_31 : statsWU 255 66 31 = (256896, 36881760, 11020240, 6384340320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_66_31
theorem groupStats_256_66_31 : statsWU 256 66 31 = (258048, 37176672, 11070656, 6459837792) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_66_31
theorem groupStats_257_66_31 : statsWU 257 66 31 = (259200, 37472736, 11121072, 6535926240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_66_31
theorem groupStats_258_66_31 : statsWU 258 66 31 = (260352, 37769952, 11171488, 6612607968) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_66_31
theorem groupStats_259_66_31 : statsWU 259 66 31 = (261504, 38068320, 11221904, 6689885280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_66_31
theorem groupStats_260_66_31 : statsWU 260 66 31 = (262656, 38367840, 11272320, 6767760480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_66_31
theorem groupStats_261_66_31 : statsWU 261 66 31 = (263808, 38668512, 11322736, 6846235872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_66_31
theorem groupStats_262_66_31 : statsWU 262 66 31 = (264960, 38970336, 11373152, 6925313760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_66_31
theorem groupStats_263_66_31 : statsWU 263 66 31 = (266112, 39273312, 11423568, 7004996448) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_66_31
theorem groupStats_264_66_31 : statsWU 264 66 31 = (267264, 39577440, 11473984, 7085286240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_66_31
theorem groupStats_265_66_31 : statsWU 265 66 31 = (268416, 39882720, 11524400, 7166185440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_66_31
theorem groupStats_266_66_31 : statsWU 266 66 31 = (269568, 40189152, 11574816, 7247696352) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_66_31


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_66_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData377
def tailRank_66_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_66_32 : buildWUTables 66 32 = (baseRank_66_32, tailRank_66_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_32
theorem groupStats_253_66_32 : statsWU 253 66 32 = (255255, 36390200, 10962501, 6251365120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_66_32
theorem groupStats_254_66_32 : statsWU 254 66 32 = (256410, 36683570, 11013112, 6325881100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_66_32
theorem groupStats_255_66_32 : statsWU 255 66 32 = (257565, 36978095, 11063723, 6400984975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_66_32
theorem groupStats_256_66_32 : statsWU 256 66 32 = (258720, 37273775, 11114334, 6476679055) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_66_32
theorem groupStats_257_66_32 : statsWU 257 66 32 = (259875, 37570610, 11164945, 6552965650) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_66_32
theorem groupStats_258_66_32 : statsWU 258 66 32 = (261030, 37868600, 11215556, 6629847070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_66_32
theorem groupStats_259_66_32 : statsWU 259 66 32 = (262185, 38167745, 11266167, 6707325625) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_66_32
theorem groupStats_260_66_32 : statsWU 260 66 32 = (263340, 38468045, 11316778, 6785403625) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_66_32
theorem groupStats_261_66_32 : statsWU 261 66 32 = (264495, 38769500, 11367389, 6864083380) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_66_32
theorem groupStats_262_66_32 : statsWU 262 66 32 = (265650, 39072110, 11418000, 6943367200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_66_32
theorem groupStats_263_66_32 : statsWU 263 66 32 = (266805, 39375875, 11468611, 7023257395) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_66_32
theorem groupStats_264_66_32 : statsWU 264 66 32 = (267960, 39680795, 11519222, 7103756275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_66_32
theorem groupStats_265_66_32 : statsWU 265 66 32 = (269115, 39986870, 11569833, 7184866150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_66_32

def baseRank_66_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_33 : buildWUTables 66 33 = (baseRank_66_33, tailRank_66_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_33
theorem groupStats_252_66_33 : statsWU 252 66 33 = (254320, 36129335, 10926410, 6182789415) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_66_33
theorem groupStats_253_66_33 : statsWU 253 66 33 = (255476, 36421803, 10977087, 6256783819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_66_33
theorem groupStats_254_66_33 : statsWU 254 66 33 = (256632, 36715427, 11027764, 6331364315) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_66_33
theorem groupStats_255_66_33 : statsWU 255 66 33 = (257788, 37010207, 11078441, 6406533215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_66_33
theorem groupStats_256_66_33 : statsWU 256 66 33 = (258944, 37306143, 11129118, 6482292831) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_66_33
theorem groupStats_257_66_33 : statsWU 257 66 33 = (260100, 37603235, 11179795, 6558645475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_66_33
theorem groupStats_258_66_33 : statsWU 258 66 33 = (261256, 37901483, 11230472, 6635593459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_66_33
theorem groupStats_259_66_33 : statsWU 259 66 33 = (262412, 38200887, 11281149, 6713139095) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_66_33
theorem groupStats_260_66_33 : statsWU 260 66 33 = (263568, 38501447, 11331826, 6791284695) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_66_33
theorem groupStats_261_66_33 : statsWU 261 66 33 = (264724, 38803163, 11382503, 6870032571) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_66_33
theorem groupStats_262_66_33 : statsWU 262 66 33 = (265880, 39106035, 11433180, 6949385035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_66_33
theorem groupStats_263_66_33 : statsWU 263 66 33 = (267036, 39410063, 11483857, 7029344399) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_66_33
theorem groupStats_264_66_33 : statsWU 264 66 33 = (268192, 39715247, 11534534, 7109912975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_66_33

def baseRank_66_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_34 : buildWUTables 66 34 = (baseRank_66_34, tailRank_66_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_34
theorem groupStats_242_66_34 : statsWU 242 66 34 = (242760, 33268235, 10419640, 5474571795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_66_34
theorem groupStats_243_66_34 : statsWU 243 66 34 = (243916, 33549143, 10470317, 5542832439) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_66_34
theorem groupStats_252_66_34 : statsWU 252 66 34 = (254320, 36129335, 10926410, 6182789415) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_66_34
theorem groupStats_253_66_34 : statsWU 253 66 34 = (255476, 36421803, 10977087, 6256783819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_66_34
theorem groupStats_254_66_34 : statsWU 254 66 34 = (256632, 36715427, 11027764, 6331364315) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_66_34
theorem groupStats_255_66_34 : statsWU 255 66 34 = (257788, 37010207, 11078441, 6406533215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_66_34
theorem groupStats_256_66_34 : statsWU 256 66 34 = (258944, 37306143, 11129118, 6482292831) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_66_34
theorem groupStats_257_66_34 : statsWU 257 66 34 = (260100, 37603235, 11179795, 6558645475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_66_34
theorem groupStats_258_66_34 : statsWU 258 66 34 = (261256, 37901483, 11230472, 6635593459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_66_34
theorem groupStats_259_66_34 : statsWU 259 66 34 = (262412, 38200887, 11281149, 6713139095) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_66_34
theorem groupStats_260_66_34 : statsWU 260 66 34 = (263568, 38501447, 11331826, 6791284695) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_66_34
theorem groupStats_261_66_34 : statsWU 261 66 34 = (264724, 38803163, 11382503, 6870032571) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_66_34
theorem groupStats_262_66_34 : statsWU 262 66 34 = (265880, 39106035, 11433180, 6949385035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_66_34
theorem groupStats_263_66_34 : statsWU 263 66 34 = (267036, 39410063, 11483857, 7029344399) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_66_34

def baseRank_66_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_35 : buildWUTables 66 35 = (baseRank_66_35, tailRank_66_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_35
theorem groupStats_241_66_35 : statsWU 241 66 35 = (241604, 32988483, 10368963, 5406871811) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_66_35
theorem groupStats_242_66_35 : statsWU 242 66 35 = (242760, 33268235, 10419640, 5474571795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_66_35
theorem groupStats_252_66_35 : statsWU 252 66 35 = (254320, 36129335, 10926410, 6182789415) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_66_35
theorem groupStats_253_66_35 : statsWU 253 66 35 = (255476, 36421803, 10977087, 6256783819) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_66_35
theorem groupStats_254_66_35 : statsWU 254 66 35 = (256632, 36715427, 11027764, 6331364315) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_66_35
theorem groupStats_255_66_35 : statsWU 255 66 35 = (257788, 37010207, 11078441, 6406533215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_66_35
theorem groupStats_256_66_35 : statsWU 256 66 35 = (258944, 37306143, 11129118, 6482292831) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_66_35
theorem groupStats_257_66_35 : statsWU 257 66 35 = (260100, 37603235, 11179795, 6558645475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_66_35
theorem groupStats_258_66_35 : statsWU 258 66 35 = (261256, 37901483, 11230472, 6635593459) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_66_35
theorem groupStats_259_66_35 : statsWU 259 66 35 = (262412, 38200887, 11281149, 6713139095) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_66_35
theorem groupStats_260_66_35 : statsWU 260 66 35 = (263568, 38501447, 11331826, 6791284695) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_66_35
theorem groupStats_261_66_35 : statsWU 261 66 35 = (264724, 38803163, 11382503, 6870032571) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_66_35
theorem groupStats_262_66_35 : statsWU 262 66 35 = (265880, 39106035, 11433180, 6949385035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_66_35

def baseRank_66_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_36 : buildWUTables 66 36 = (baseRank_66_36, tailRank_66_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_36
theorem groupStats_241_66_36 : statsWU 241 66 36 = (241604, 32988483, 10368963, 5406871811) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_66_36
theorem groupStats_242_66_36 : statsWU 242 66 36 = (242760, 33268235, 10419640, 5474571795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_66_36


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_66_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData378
def tailRank_66_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_66_37 : buildWUTables 66 37 = (baseRank_66_37, tailRank_66_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_66_37
theorem groupStats_241_66_37 : statsWU 241 66 37 = (241604, 32988483, 10368963, 5406871811) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_66_37
theorem groupStats_242_66_37 : statsWU 242 66 37 = (242760, 33268235, 10419640, 5474571795) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_66_37

def baseRank_67_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData379
def tailRank_67_30 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData77
theorem rank_eq_67_30 : buildWUTables 67 30 = (baseRank_67_30, tailRank_67_30) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_67_30
theorem groupStats_143_67_30 : statsWU 143 67 30 = (130169, 11369467, 5529222, 1138418611) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_67_30
theorem groupStats_144_67_30 : statsWU 144 67 30 = (131347, 11539099, 5581395, 1162845619) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_67_30
theorem groupStats_145_67_30 : statsWU 145 67 30 = (132525, 11709909, 5633568, 1187613069) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_67_30
theorem groupStats_146_67_30 : statsWU 146 67 30 = (133703, 11881897, 5685741, 1212723317) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_67_30
theorem groupStats_147_67_30 : statsWU 147 67 30 = (134881, 12055063, 5737914, 1238178719) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_67_30
theorem groupStats_148_67_30 : statsWU 148 67 30 = (136059, 12229407, 5790087, 1263981631) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_67_30
theorem groupStats_149_67_30 : statsWU 149 67 30 = (137237, 12404929, 5842260, 1290134409) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_149_67_30
theorem groupStats_150_67_30 : statsWU 150 67 30 = (138415, 12581629, 5894433, 1316639409) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_150_67_30
theorem groupStats_151_67_30 : statsWU 151 67 30 = (139593, 12759507, 5946606, 1343498987) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_151_67_30
theorem groupStats_152_67_30 : statsWU 152 67 30 = (140771, 12938563, 5998779, 1370715499) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_152_67_30
theorem groupStats_153_67_30 : statsWU 153 67 30 = (141949, 13118797, 6050952, 1398291301) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_153_67_30
theorem groupStats_154_67_30 : statsWU 154 67 30 = (143127, 13300209, 6103125, 1426228749) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_67_30
theorem groupStats_155_67_30 : statsWU 155 67 30 = (144305, 13482799, 6155298, 1454530199) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_67_30
theorem groupStats_156_67_30 : statsWU 156 67 30 = (145483, 13666567, 6207471, 1483198007) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_67_30
theorem groupStats_157_67_30 : statsWU 157 67 30 = (146661, 13851513, 6259644, 1512234529) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_67_30
theorem groupStats_158_67_30 : statsWU 158 67 30 = (147839, 14037637, 6311817, 1541642121) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_67_30
theorem groupStats_159_67_30 : statsWU 159 67 30 = (149017, 14224939, 6363990, 1571423139) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_67_30
theorem groupStats_160_67_30 : statsWU 160 67 30 = (150195, 14413419, 6416163, 1601579939) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_67_30
theorem groupStats_161_67_30 : statsWU 161 67 30 = (151373, 14603077, 6468336, 1632114877) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_67_30
theorem groupStats_162_67_30 : statsWU 162 67 30 = (152551, 14793913, 6520509, 1663030309) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_67_30
theorem groupStats_163_67_30 : statsWU 163 67 30 = (153729, 14985927, 6572682, 1694328591) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_67_30
theorem groupStats_164_67_30 : statsWU 164 67 30 = (154907, 15179119, 6624855, 1726012079) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_67_30
theorem groupStats_165_67_30 : statsWU 165 67 30 = (156085, 15373489, 6677028, 1758083129) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_67_30
theorem groupStats_166_67_30 : statsWU 166 67 30 = (157263, 15569037, 6729201, 1790544097) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_67_30
theorem groupStats_167_67_30 : statsWU 167 67 30 = (158441, 15765763, 6781374, 1823397339) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_67_30
theorem groupStats_168_67_30 : statsWU 168 67 30 = (159619, 15963667, 6833547, 1856645211) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_67_30
theorem groupStats_169_67_30 : statsWU 169 67 30 = (160797, 16162749, 6885720, 1890290069) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_67_30
theorem groupStats_170_67_30 : statsWU 170 67 30 = (161975, 16363009, 6937893, 1924334269) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_67_30
theorem groupStats_173_67_30 : statsWU 173 67 30 = (165509, 16970857, 7094412, 2028886481) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_173_67_30
theorem groupStats_176_67_30 : statsWU 176 67 30 = (169043, 17589307, 7250931, 2137117587) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_67_30
theorem groupStats_177_67_30 : statsWU 177 67 30 = (170221, 17797813, 7303104, 2174023149) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_177_67_30
theorem groupStats_178_67_30 : statsWU 178 67 30 = (171399, 18007497, 7355277, 2211346901) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_178_67_30
theorem groupStats_182_67_30 : statsWU 182 67 30 = (176111, 18858013, 7563969, 2364870929) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_182_67_30
theorem groupStats_184_67_30 : statsWU 184 67 30 = (178467, 19290339, 7668315, 2444203339) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_67_30
theorem groupStats_185_67_30 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_67_30
theorem groupStats_190_67_30 : statsWU 190 67 30 = (185535, 20615589, 7981353, 2692708329) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_67_30
theorem groupStats_249_67_30 : statsWU 249 67 30 = (255037, 35906029, 11059560, 6076760709) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_67_30
theorem groupStats_250_67_30 : statsWU 250 67 30 = (256215, 36200529, 11111733, 6150385709) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_67_30
theorem groupStats_251_67_30 : statsWU 251 67 30 = (257393, 36496207, 11163906, 6224600887) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_67_30
theorem groupStats_252_67_30 : statsWU 252 67 30 = (258571, 36793063, 11216079, 6299408599) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_67_30
theorem groupStats_253_67_30 : statsWU 253 67 30 = (259749, 37091097, 11268252, 6374811201) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_67_30
theorem groupStats_254_67_30 : statsWU 254 67 30 = (260927, 37390309, 11320425, 6450811049) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_67_30
theorem groupStats_255_67_30 : statsWU 255 67 30 = (262105, 37690699, 11372598, 6527410499) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_67_30
theorem groupStats_256_67_30 : statsWU 256 67 30 = (263283, 37992267, 11424771, 6604611907) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_67_30
theorem groupStats_257_67_30 : statsWU 257 67 30 = (264461, 38295013, 11476944, 6682417629) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_67_30
theorem groupStats_258_67_30 : statsWU 258 67 30 = (265639, 38598937, 11529117, 6760830021) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_67_30
theorem groupStats_259_67_30 : statsWU 259 67 30 = (266817, 38904039, 11581290, 6839851439) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_67_30

def baseRank_67_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData380
def tailRank_67_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData83
theorem rank_eq_67_31 : buildWUTables 67 31 = (baseRank_67_31, tailRank_67_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_67_31
private theorem baseStats_67_31 : tailBase 67 31 = (39664, 1855328, 1524848, 94091888) := by decide +kernel
private theorem plateStats_67_31 : tailPlate 67 31 = (1184, 52560) := by decide +kernel
theorem groupStats_143_67_31 : statsWU 143 67 31 = (130832, 11427968, 5571968, 1144256080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_143_67_31
theorem groupStats_144_67_31 : statsWU 144 67 31 = (132016, 11598464, 5624528, 1168807504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_144_67_31
theorem groupStats_145_67_31 : statsWU 145 67 31 = (133200, 11770144, 5677088, 1193701104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_67_31
theorem groupStats_146_67_31 : statsWU 146 67 31 = (134384, 11943008, 5729648, 1218939248) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_67_31
theorem groupStats_147_67_31 : statsWU 147 67 31 = (135568, 12117056, 5782208, 1244524304) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_67_31
theorem groupStats_148_67_31 : statsWU 148 67 31 = (136752, 12292288, 5834768, 1270458640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_67_31
theorem groupStats_149_67_31 : statsWU 149 67 31 = (137936, 12468704, 5887328, 1296744624) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_149_67_31
theorem groupStats_150_67_31 : statsWU 150 67 31 = (139120, 12646304, 5939888, 1323384624) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_150_67_31
theorem groupStats_151_67_31 : statsWU 151 67 31 = (140304, 12825088, 5992448, 1350381008) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_151_67_31
theorem groupStats_152_67_31 : statsWU 152 67 31 = (141488, 13005056, 6045008, 1377736144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_152_67_31
theorem groupStats_153_67_31 : statsWU 153 67 31 = (142672, 13186208, 6097568, 1405452400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_153_67_31
theorem groupStats_154_67_31 : statsWU 154 67 31 = (143856, 13368544, 6150128, 1433532144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_67_31
theorem groupStats_155_67_31 : statsWU 155 67 31 = (145040, 13552064, 6202688, 1461977744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_67_31
theorem groupStats_156_67_31 : statsWU 156 67 31 = (146224, 13736768, 6255248, 1490791568) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_67_31
theorem groupStats_157_67_31 : statsWU 157 67 31 = (147408, 13922656, 6307808, 1519975984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_67_31
theorem groupStats_158_67_31 : statsWU 158 67 31 = (148592, 14109728, 6360368, 1549533360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_67_31
theorem groupStats_159_67_31 : statsWU 159 67 31 = (149776, 14297984, 6412928, 1579466064) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_67_31
theorem groupStats_160_67_31 : statsWU 160 67 31 = (150960, 14487424, 6465488, 1609776464) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_67_31
theorem groupStats_161_67_31 : statsWU 161 67 31 = (152144, 14678048, 6518048, 1640466928) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_67_31
theorem groupStats_162_67_31 : statsWU 162 67 31 = (153328, 14869856, 6570608, 1671539824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_67_31
theorem groupStats_163_67_31 : statsWU 163 67 31 = (154512, 15062848, 6623168, 1702997520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_67_31
theorem groupStats_164_67_31 : statsWU 164 67 31 = (155696, 15257024, 6675728, 1734842384) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_67_31
theorem groupStats_165_67_31 : statsWU 165 67 31 = (156880, 15452384, 6728288, 1767076784) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_67_31
theorem groupStats_166_67_31 : statsWU 166 67 31 = (158064, 15648928, 6780848, 1799703088) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_67_31
theorem groupStats_167_67_31 : statsWU 167 67 31 = (159248, 15846656, 6833408, 1832723664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_67_31
theorem groupStats_168_67_31 : statsWU 168 67 31 = (160432, 16045568, 6885968, 1866140880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_67_31
theorem groupStats_169_67_31 : statsWU 169 67 31 = (161616, 16245664, 6938528, 1899957104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_67_31
theorem groupStats_170_67_31 : statsWU 170 67 31 = (162800, 16446944, 6991088, 1934174704) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_67_31
theorem groupStats_172_67_31 : statsWU 172 67 31 = (165168, 16853056, 7096208, 2003823504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_172_67_31
theorem groupStats_173_67_31 : statsWU 173 67 31 = (166352, 17057888, 7148768, 2039259440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_173_67_31
theorem groupStats_176_67_31 : statsWU 176 67 31 = (169904, 17679488, 7306448, 2148041808) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_67_31
theorem groupStats_177_67_31 : statsWU 177 67 31 = (171088, 17889056, 7359008, 2185135344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_177_67_31
theorem groupStats_178_67_31 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_178_67_31
theorem groupStats_185_67_31 : statsWU 185 67 31 = (180560, 19608224, 7779488, 2497214064) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_248_67_31 : statsWU 248 67 31 = (255152, 35794688, 11090768, 6034341840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_67_31
theorem groupStats_249_67_31 : statsWU 249 67 31 = (256336, 36089504, 11143328, 6107751024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_67_31
theorem groupStats_250_67_31 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_67_31
theorem groupStats_251_67_31 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_67_31
theorem groupStats_252_67_31 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_67_31
theorem groupStats_253_67_31 : statsWU 253 67 31 = (261072, 37280608, 11353568, 6407319600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_67_31
theorem groupStats_254_67_31 : statsWU 254 67 31 = (262256, 37581344, 11406128, 6483706544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_67_31
theorem groupStats_255_67_31 : statsWU 255 67 31 = (263440, 37883264, 11458688, 6560696144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_67_31
theorem groupStats_256_67_31 : statsWU 256 67 31 = (264624, 38186368, 11511248, 6638290768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_67_31
theorem groupStats_257_67_31 : statsWU 257 67 31 = (265808, 38490656, 11563808, 6716492784) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_67_31
theorem groupStats_258_67_31 : statsWU 258 67 31 = (266992, 38796128, 11616368, 6795304560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_67_31

def baseRank_67_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData381
def tailRank_67_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData91
theorem rank_eq_67_32 : buildWUTables 67 32 = (baseRank_67_32, tailRank_67_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_67_32
theorem groupStats_248_67_32 : statsWU 248 67 32 = (256014, 35916012, 11147224, 6054754266) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_67_32
theorem groupStats_249_67_32 : statsWU 249 67 32 = (257202, 36211824, 11200046, 6128411454) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_67_32
theorem groupStats_250_67_32 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_67_32
theorem groupStats_251_67_32 : statsWU 251 67 32 = (259578, 36807012, 11305690, 6277506642) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_67_32
theorem groupStats_252_67_32 : statsWU 252 67 32 = (260766, 37106388, 11358512, 6352949394) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_67_32
theorem groupStats_253_67_32 : statsWU 253 67 32 = (261954, 37406952, 11411334, 6428992086) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_67_32
theorem groupStats_254_67_32 : statsWU 254 67 32 = (263142, 37708704, 11464156, 6505637094) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_67_32
theorem groupStats_255_67_32 : statsWU 255 67 32 = (264330, 38011644, 11516978, 6582886794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_67_32
theorem groupStats_256_67_32 : statsWU 256 67 32 = (265518, 38315772, 11569800, 6660743562) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_67_32
theorem groupStats_257_67_32 : statsWU 257 67 32 = (266706, 38621088, 11622622, 6739209774) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_67_32

def baseRank_67_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_33 : buildWUTables 67 33 = (baseRank_67_33, tailRank_67_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_67_33
theorem groupStats_247_67_33 : statsWU 247 67 33 = (255255, 35681555, 11122930, 5991770785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_67_33
theorem groupStats_248_67_33 : statsWU 248 67 33 = (256445, 35976675, 11175885, 6064960545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_67_33
theorem groupStats_249_67_33 : statsWU 249 67 33 = (257635, 36272985, 11228840, 6138741735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_67_33
theorem groupStats_250_67_33 : statsWU 250 67 33 = (258825, 36570485, 11281795, 6213116735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_67_33
theorem groupStats_251_67_33 : statsWU 251 67 33 = (260015, 36869175, 11334750, 6288087925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_67_33
theorem groupStats_252_67_33 : statsWU 252 67 33 = (261205, 37169055, 11387705, 6363657685) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_67_33
theorem groupStats_253_67_33 : statsWU 253 67 33 = (262395, 37470125, 11440660, 6439828395) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_67_33
theorem groupStats_254_67_33 : statsWU 254 67 33 = (263585, 37772385, 11493615, 6516602435) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_67_33
theorem groupStats_255_67_33 : statsWU 255 67 33 = (264775, 38075835, 11546570, 6593982185) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_67_33
theorem groupStats_256_67_33 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_67_33


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_67_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_34 : buildWUTables 67 34 = (baseRank_67_34, tailRank_67_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_67_34
theorem groupStats_247_67_34 : statsWU 247 67 34 = (255255, 35681555, 11122930, 5991770785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_67_34
theorem groupStats_248_67_34 : statsWU 248 67 34 = (256445, 35976675, 11175885, 6064960545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_67_34
theorem groupStats_249_67_34 : statsWU 249 67 34 = (257635, 36272985, 11228840, 6138741735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_67_34
theorem groupStats_250_67_34 : statsWU 250 67 34 = (258825, 36570485, 11281795, 6213116735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_67_34
theorem groupStats_251_67_34 : statsWU 251 67 34 = (260015, 36869175, 11334750, 6288087925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_67_34
theorem groupStats_252_67_34 : statsWU 252 67 34 = (261205, 37169055, 11387705, 6363657685) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_67_34
theorem groupStats_253_67_34 : statsWU 253 67 34 = (262395, 37470125, 11440660, 6439828395) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_67_34
theorem groupStats_254_67_34 : statsWU 254 67 34 = (263585, 37772385, 11493615, 6516602435) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_67_34
theorem groupStats_255_67_34 : statsWU 255 67 34 = (264775, 38075835, 11546570, 6593982185) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_67_34
theorem groupStats_256_67_34 : statsWU 256 67 34 = (265965, 38380475, 11599525, 6671970025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_67_34

def baseRank_67_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData382
def tailRank_67_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_67_35 : buildWUTables 67 35 = (baseRank_67_35, tailRank_67_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_67_35
theorem groupStats_247_67_35 : statsWU 247 67 35 = (255255, 35681555, 11122930, 5991770785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_67_35
theorem groupStats_248_67_35 : statsWU 248 67 35 = (256445, 35976675, 11175885, 6064960545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_67_35
theorem groupStats_249_67_35 : statsWU 249 67 35 = (257635, 36272985, 11228840, 6138741735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_67_35
theorem groupStats_250_67_35 : statsWU 250 67 35 = (258825, 36570485, 11281795, 6213116735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_67_35
theorem groupStats_251_67_35 : statsWU 251 67 35 = (260015, 36869175, 11334750, 6288087925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_67_35
theorem groupStats_252_67_35 : statsWU 252 67 35 = (261205, 37169055, 11387705, 6363657685) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_67_35
theorem groupStats_253_67_35 : statsWU 253 67 35 = (262395, 37470125, 11440660, 6439828395) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_67_35
theorem groupStats_254_67_35 : statsWU 254 67 35 = (263585, 37772385, 11493615, 6516602435) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_67_35
theorem groupStats_255_67_35 : statsWU 255 67 35 = (264775, 38075835, 11546570, 6593982185) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_67_35
theorem groupStats_256_67_35 : statsWU 256 67 35 = (265965, 38380475, 11599525, 6671970025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_67_35

def baseRank_68_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData383
def tailRank_68_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_68_31 : buildWUTables 68 31 = (baseRank_68_31, tailRank_68_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_31
theorem groupStats_145_68_31 : statsWU 145 68 31 = (136192, 12064240, 5880544, 1224915408) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_145_68_31
theorem groupStats_146_68_31 : statsWU 146 68 31 = (137408, 12241776, 5935280, 1250835664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_146_68_31
theorem groupStats_147_68_31 : statsWU 147 68 31 = (138624, 12420528, 5990016, 1277112208) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_147_68_31
theorem groupStats_148_68_31 : statsWU 148 68 31 = (139840, 12600496, 6044752, 1303747472) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_148_68_31
theorem groupStats_153_68_31 : statsWU 153 68 31 = (145920, 13518576, 6318432, 1442389712) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_153_68_31
theorem groupStats_154_68_31 : statsWU 154 68 31 = (147136, 13705840, 6373168, 1471228368) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_154_68_31
theorem groupStats_155_68_31 : statsWU 155 68 31 = (148352, 13894320, 6427904, 1500442768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_68_31
theorem groupStats_156_68_31 : statsWU 156 68 31 = (149568, 14084016, 6482640, 1530035344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_68_31
theorem groupStats_157_68_31 : statsWU 157 68 31 = (150784, 14274928, 6537376, 1560008528) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_68_31
theorem groupStats_158_68_31 : statsWU 158 68 31 = (152000, 14467056, 6592112, 1590364752) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_158_68_31
theorem groupStats_159_68_31 : statsWU 159 68 31 = (153216, 14660400, 6646848, 1621106448) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_159_68_31
theorem groupStats_160_68_31 : statsWU 160 68 31 = (154432, 14854960, 6701584, 1652236048) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_68_31
theorem groupStats_161_68_31 : statsWU 161 68 31 = (155648, 15050736, 6756320, 1683755984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_68_31
theorem groupStats_162_68_31 : statsWU 162 68 31 = (156864, 15247728, 6811056, 1715668688) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_68_31
theorem groupStats_163_68_31 : statsWU 163 68 31 = (158080, 15445936, 6865792, 1747976592) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_68_31
theorem groupStats_164_68_31 : statsWU 164 68 31 = (159296, 15645360, 6920528, 1780682128) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_68_31
theorem groupStats_165_68_31 : statsWU 165 68 31 = (160512, 15846000, 6975264, 1813787728) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_68_31
theorem groupStats_166_68_31 : statsWU 166 68 31 = (161728, 16047856, 7030000, 1847295824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_68_31
theorem groupStats_167_68_31 : statsWU 167 68 31 = (162944, 16250928, 7084736, 1881208848) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_68_31
theorem groupStats_168_68_31 : statsWU 168 68 31 = (164160, 16455216, 7139472, 1915529232) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_68_31
theorem groupStats_169_68_31 : statsWU 169 68 31 = (165376, 16660720, 7194208, 1950259408) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_68_31
theorem groupStats_170_68_31 : statsWU 170 68 31 = (166592, 16867440, 7248944, 1985401808) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_68_31
theorem groupStats_171_68_31 : statsWU 171 68 31 = (167808, 17075376, 7303680, 2020958864) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_171_68_31
theorem groupStats_172_68_31 : statsWU 172 68 31 = (169024, 17284528, 7358416, 2056933008) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_172_68_31
theorem groupStats_173_68_31 : statsWU 173 68 31 = (170240, 17494896, 7413152, 2093326672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_173_68_31
theorem groupStats_174_68_31 : statsWU 174 68 31 = (171456, 17706480, 7467888, 2130142288) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_68_31
theorem groupStats_175_68_31 : statsWU 175 68 31 = (172672, 17919280, 7522624, 2167382288) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_68_31
theorem groupStats_176_68_31 : statsWU 176 68 31 = (173888, 18133296, 7577360, 2205049104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_68_31
theorem groupStats_179_68_31 : statsWU 179 68 31 = (177536, 18782640, 7741568, 2320634768) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_68_31
theorem groupStats_188_68_31 : statsWU 188 68 31 = (188480, 20796336, 8234192, 2691227792) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_68_31
theorem groupStats_217_68_31 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_68_31
theorem groupStats_244_68_31 : statsWU 244 68 31 = (256576, 35539120, 11299408, 5900830608) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_31
theorem groupStats_245_68_31 : statsWU 245 68 31 = (257792, 35837040, 11354144, 5973821008) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_31
theorem groupStats_246_68_31 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_68_31
theorem groupStats_247_68_31 : statsWU 247 68 31 = (260224, 36436528, 11463616, 6121595408) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_68_31
theorem groupStats_248_68_31 : statsWU 248 68 31 = (261440, 36738096, 11518352, 6196384272) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_68_31
theorem groupStats_267_68_31 : statsWU 267 68 31 = (284544, 42698928, 12558336, 7734972048) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_68_31
theorem groupStats_268_68_31 : statsWU 268 68 31 = (285760, 43024816, 12613072, 7822310032) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_68_31

def baseRank_68_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData384
def tailRank_68_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData92
theorem rank_eq_68_32 : buildWUTables 68 32 = (baseRank_68_32, tailRank_68_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_32
theorem groupStats_243_68_32 : statsWU 243 68 32 = (256410, 35387836, 11313962, 5852434522) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_68_32
theorem groupStats_244_68_32 : statsWU 244 68 32 = (257631, 35685760, 11369028, 5925127978) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_32
theorem groupStats_245_68_32 : statsWU 245 68 32 = (258852, 35984905, 11424094, 5998418503) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_32
theorem groupStats_246_68_32 : statsWU 246 68 32 = (260073, 36285271, 11479160, 6072308539) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_68_32
theorem groupStats_266_68_32 : statsWU 266 68 32 = (284493, 42549001, 12580480, 7679767249) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_68_32
theorem groupStats_267_68_32 : statsWU 267 68 32 = (285714, 42875008, 12635546, 7766811118) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_68_32

def baseRank_68_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData385
def tailRank_68_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData99
theorem rank_eq_68_33 : buildWUTables 68 33 = (baseRank_68_33, tailRank_68_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_33
theorem groupStats_242_68_33 : statsWU 242 68 33 = (255816, 35177658, 11300903, 5794558494) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_68_33
theorem groupStats_243_68_33 : statsWU 243 68 33 = (257040, 35475090, 11356170, 5866834470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_68_33
theorem groupStats_244_68_33 : statsWU 244 68 33 = (258264, 35773746, 11411437, 5939706534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_33
theorem groupStats_245_68_33 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_33
theorem groupStats_266_68_33 : statsWU 266 68 33 = (285192, 42653850, 12627311, 7698656958) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_68_33


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_34 : buildWUTables 68 34 = (baseRank_68_34, tailRank_68_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_34
theorem groupStats_242_68_34 : statsWU 242 68 34 = (256025, 35206500, 11315115, 5799299450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_68_34
theorem groupStats_243_68_34 : statsWU 243 68 34 = (257250, 35504175, 11370450, 5871634475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_68_34
theorem groupStats_244_68_34 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_34
theorem groupStats_245_68_34 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_34
theorem groupStats_263_68_34 : statsWU 263 68 34 = (281750, 41714925, 12477150, 7446874225) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_68_34

def baseRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData386
def tailRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_68_35 : buildWUTables 68 35 = (baseRank_68_35, tailRank_68_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_68_35
theorem groupStats_242_68_35 : statsWU 242 68 35 = (256025, 35206500, 11315115, 5799299450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_68_35
theorem groupStats_243_68_35 : statsWU 243 68 35 = (257250, 35504175, 11370450, 5871634475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_68_35
theorem groupStats_244_68_35 : statsWU 244 68 35 = (258475, 35803075, 11425785, 5944566075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_68_35
theorem groupStats_245_68_35 : statsWU 245 68 35 = (259700, 36103200, 11481120, 6018096700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_68_35

def baseRank_69_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData387
def tailRank_69_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData85
theorem rank_eq_69_31 : buildWUTables 69 31 = (baseRank_69_31, tailRank_69_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_31
theorem groupStats_155_69_31 : statsWU 155 69 31 = (151632, 14234896, 6654224, 1538816864) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_155_69_31
theorem groupStats_156_69_31 : statsWU 156 69 31 = (152880, 14429584, 6711168, 1569188192) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_156_69_31
theorem groupStats_157_69_31 : statsWU 157 69 31 = (154128, 14625520, 6768112, 1599950144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_157_69_31
theorem groupStats_160_69_31 : statsWU 160 69 31 = (157872, 15220816, 6938944, 1694604704) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_160_69_31
theorem groupStats_161_69_31 : statsWU 161 69 31 = (159120, 15421744, 6995888, 1726954112) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_161_69_31
theorem groupStats_162_69_31 : statsWU 162 69 31 = (160368, 15623920, 7052832, 1759706624) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_162_69_31
theorem groupStats_163_69_31 : statsWU 163 69 31 = (161616, 15827344, 7109776, 1792864736) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_163_69_31
theorem groupStats_164_69_31 : statsWU 164 69 31 = (162864, 16032016, 7166720, 1826430944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_164_69_31
theorem groupStats_165_69_31 : statsWU 165 69 31 = (164112, 16237936, 7223664, 1860407744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_165_69_31
theorem groupStats_166_69_31 : statsWU 166 69 31 = (165360, 16445104, 7280608, 1894797632) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_166_69_31
theorem groupStats_167_69_31 : statsWU 167 69 31 = (166608, 16653520, 7337552, 1929603104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_167_69_31
theorem groupStats_168_69_31 : statsWU 168 69 31 = (167856, 16863184, 7394496, 1964826656) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_168_69_31
theorem groupStats_169_69_31 : statsWU 169 69 31 = (169104, 17074096, 7451440, 2000470784) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_169_69_31
theorem groupStats_170_69_31 : statsWU 170 69 31 = (170352, 17286256, 7508384, 2036537984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_170_69_31
theorem groupStats_171_69_31 : statsWU 171 69 31 = (171600, 17499664, 7565328, 2073030752) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_171_69_31
theorem groupStats_172_69_31 : statsWU 172 69 31 = (172848, 17714320, 7622272, 2109951584) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_172_69_31
theorem groupStats_173_69_31 : statsWU 173 69 31 = (174096, 17930224, 7679216, 2147302976) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_173_69_31
theorem groupStats_174_69_31 : statsWU 174 69 31 = (175344, 18147376, 7736160, 2185087424) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_174_69_31
theorem groupStats_175_69_31 : statsWU 175 69 31 = (176592, 18365776, 7793104, 2223307424) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_175_69_31
theorem groupStats_176_69_31 : statsWU 176 69 31 = (177840, 18585424, 7850048, 2261965472) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_176_69_31
theorem groupStats_177_69_31 : statsWU 177 69 31 = (179088, 18806320, 7906992, 2301064064) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_177_69_31
theorem groupStats_178_69_31 : statsWU 178 69 31 = (180336, 19028464, 7963936, 2340605696) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_178_69_31
theorem groupStats_179_69_31 : statsWU 179 69 31 = (181584, 19251856, 8020880, 2380592864) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_179_69_31
theorem groupStats_239_69_31 : statsWU 239 69 31 = (256464, 34939216, 11437520, 5689552544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_69_31
theorem groupStats_263_69_31 : statsWU 263 69 31 = (286416, 42472144, 12804176, 7585519136) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_69_31
theorem groupStats_264_69_31 : statsWU 264 69 31 = (287664, 42801616, 12861120, 7672499744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_69_31
theorem groupStats_265_69_31 : statsWU 265 69 31 = (288912, 43132336, 12918064, 7760140544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_69_31
theorem groupStats_266_69_31 : statsWU 266 69 31 = (290160, 43464304, 12975008, 7848444032) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_69_31
theorem groupStats_267_69_31 : statsWU 267 69 31 = (291408, 43797520, 13031952, 7937412704) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_69_31
theorem groupStats_268_69_31 : statsWU 268 69 31 = (292656, 44131984, 13088896, 8027049056) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_69_31
theorem groupStats_269_69_31 : statsWU 269 69 31 = (293904, 44467696, 13145840, 8117355584) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_69_31

def baseRank_69_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData388
def tailRank_69_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData93
theorem rank_eq_69_32 : buildWUTables 69 32 = (baseRank_69_32, tailRank_69_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_32
theorem groupStats_262_69_32 : statsWU 262 69 32 = (286539, 42347162, 12838386, 7535292688) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_69_32
theorem groupStats_263_69_32 : statsWU 263 69 32 = (287793, 42676964, 12895729, 7622030614) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_69_32
theorem groupStats_264_69_32 : statsWU 264 69 32 = (289047, 43008020, 12953072, 7709429398) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_69_32
theorem groupStats_265_69_32 : statsWU 265 69 32 = (290301, 43340330, 13010415, 7797491548) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_69_32
theorem groupStats_266_69_32 : statsWU 266 69 32 = (291555, 43673894, 13067758, 7886219572) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_69_32
theorem groupStats_267_69_32 : statsWU 267 69 32 = (292809, 44008712, 13125101, 7975615978) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_69_32
theorem groupStats_268_69_32 : statsWU 268 69 32 = (294063, 44344784, 13182444, 8065683274) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_69_32

def baseRank_69_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData389
def tailRank_69_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData100
theorem rank_eq_69_33 : buildWUTables 69 33 = (baseRank_69_33, tailRank_69_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_33
theorem groupStats_261_69_33 : statsWU 261 69 33 = (286195, 42153064, 12842463, 7473003072) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_69_33
theorem groupStats_262_69_33 : statsWU 262 69 33 = (287453, 42482660, 12900076, 7559357224) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_69_33
theorem groupStats_263_69_33 : statsWU 263 69 33 = (288711, 42813514, 12957689, 7646371826) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_69_33
theorem groupStats_264_69_33 : statsWU 264 69 33 = (289969, 43145626, 13015302, 7734049394) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_69_33
theorem groupStats_265_69_33 : statsWU 265 69 33 = (291227, 43478996, 13072915, 7822392444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_69_33
theorem groupStats_266_69_33 : statsWU 266 69 33 = (292485, 43813624, 13130528, 7911403492) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_69_33
theorem groupStats_267_69_33 : statsWU 267 69 33 = (293743, 44149510, 13188141, 8001085054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_69_33


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_69_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_34 : buildWUTables 69 34 = (baseRank_69_34, tailRank_69_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_34
theorem groupStats_261_69_34 : statsWU 261 69 34 = (286650, 42220290, 12873630, 7484898120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_69_34
theorem groupStats_262_69_34 : statsWU 262 69 34 = (287910, 42550410, 12931380, 7571389560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_69_34
theorem groupStats_263_69_34 : statsWU 263 69 34 = (289170, 42881790, 12989130, 7658542500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_69_34
theorem groupStats_264_69_34 : statsWU 264 69 34 = (290430, 43214430, 13046880, 7746359460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_69_34
theorem groupStats_265_69_34 : statsWU 265 69 34 = (291690, 43548330, 13104630, 7834842960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_69_34
theorem groupStats_266_69_34 : statsWU 266 69 34 = (292950, 43883490, 13162380, 7923995520) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_69_34

def baseRank_69_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData390
def tailRank_69_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_69_35 : buildWUTables 69 35 = (baseRank_69_35, tailRank_69_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_69_35
private theorem baseStats_69_35 : tailBase 69 35 = (43470, 2095590, 1727880, 109491900) := by decide +kernel
private theorem plateStats_69_35 : tailPlate 69 35 = (1260, 57750) := by decide +kernel
theorem groupStats_249_69_35 : statsWU 249 69 35 = (271530, 38357130, 12180630, 6497680560) :=
  statsWU_of_cached (by decide) baseStats_69_35 plateStats_69_35 (by decide +kernel)
theorem groupStats_261_69_35 : statsWU 261 69 35 = (286650, 42220290, 12873630, 7484898120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_69_35
theorem groupStats_262_69_35 : statsWU 262 69 35 = (287910, 42550410, 12931380, 7571389560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_69_35
theorem groupStats_263_69_35 : statsWU 263 69 35 = (289170, 42881790, 12989130, 7658542500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_69_35
theorem groupStats_264_69_35 : statsWU 264 69 35 = (290430, 43214430, 13046880, 7746359460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_69_35
theorem groupStats_265_69_35 : statsWU 265 69 35 = (291690, 43548330, 13104630, 7834842960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_69_35

def baseRank_70_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData391
def tailRank_70_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData86
theorem rank_eq_70_31 : buildWUTables 70 31 = (baseRank_70_31, tailRank_70_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_31
theorem groupStats_222_70_31 : statsWU 222 70 31 = (240640, 30782400, 10846912, 4672603840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_222_70_31
theorem groupStats_223_70_31 : statsWU 223 70 31 = (241920, 31067840, 10906096, 4736256960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_223_70_31

def baseRank_70_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData392
def tailRank_70_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData94
theorem rank_eq_70_32 : buildWUTables 70 32 = (baseRank_70_32, tailRank_70_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_32
private theorem baseStats_70_32 : tailBase 70 32 = (45045, 2202486, 1808147, 116746344) := by decide +kernel
private theorem plateStats_70_32 : tailPlate 70 32 = (1287, 59653) := by decide +kernel
theorem groupStats_222_70_32 : statsWU 222 70 32 = (241956, 30951492, 10935056, 4698208944) :=
  statsWU_of_cached (by decide) baseStats_70_32 plateStats_70_32 (by decide +kernel)
theorem groupStats_257_70_32 : statsWU 257 70 32 = (287001, 41762292, 13022911, 7297395534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_32
theorem groupStats_258_70_32 : statsWU 258 70 32 = (288288, 42094338, 13082564, 7383063402) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_32
theorem groupStats_259_70_32 : statsWU 259 70 32 = (289575, 42427671, 13142217, 7469396649) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_32
theorem groupStats_260_70_32 : statsWU 260 70 32 = (290862, 42762291, 13201870, 7556397849) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_70_32
theorem groupStats_261_70_32 : statsWU 261 70 32 = (292149, 43098198, 13261523, 7644069576) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_70_32
theorem groupStats_262_70_32 : statsWU 262 70 32 = (293436, 43435392, 13321176, 7732414404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_70_32
theorem groupStats_263_70_32 : statsWU 263 70 32 = (294723, 43773873, 13380829, 7821434907) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_70_32
theorem groupStats_264_70_32 : statsWU 264 70 32 = (296010, 44113641, 13440482, 7911133659) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_70_32
theorem groupStats_269_70_32 : statsWU 269 70 32 = (302445, 45831786, 13738747, 8369891244) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_70_32

def baseRank_70_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData393
def tailRank_70_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData101
theorem rank_eq_70_33 : buildWUTables 70 33 = (baseRank_70_33, tailRank_70_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_33
private theorem baseStats_70_33 : tailBase 70 33 = (45220, 2211581, 1820037, 117237049) := by decide +kernel
private theorem plateStats_70_33 : tailPlate 70 33 = (1292, 59993) := by decide +kernel
theorem groupStats_243_70_33 : statsWU 243 70 33 = (270028, 37394033, 12258819, 6190462637) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)
theorem groupStats_256_70_33 : statsWU 256 70 33 = (286824, 41593033, 13038728, 7240447781) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_70_33
theorem groupStats_257_70_33 : statsWU 257 70 33 = (288116, 41925077, 13098721, 7325783089) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_33
theorem groupStats_258_70_33 : statsWU 258 70 33 = (289408, 42258413, 13158714, 7411783777) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_33
theorem groupStats_259_70_33 : statsWU 259 70 33 = (290700, 42593041, 13218707, 7498452429) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_33
theorem groupStats_260_70_33 : statsWU 260 70 33 = (291992, 42928961, 13278700, 7585791629) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_70_33
theorem groupStats_261_70_33 : statsWU 261 70 33 = (293284, 43266173, 13338693, 7673803961) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_70_33
theorem groupStats_262_70_33 : statsWU 262 70 33 = (294576, 43604677, 13398686, 7762492009) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_70_33
theorem groupStats_263_70_33 : statsWU 263 70 33 = (295868, 43944473, 13458679, 7851858357) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_70_33


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_70_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData394
def tailRank_70_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData108
theorem rank_eq_70_34 : buildWUTables 70 34 = (baseRank_70_34, tailRank_70_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_34
theorem groupStats_256_70_34 : statsWU 256 70 34 = (287490, 41689935, 13084680, 7257282305) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_70_34
theorem groupStats_257_70_34 : statsWU 257 70 34 = (288785, 42022750, 13144880, 7342815760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_34
theorem groupStats_258_70_34 : statsWU 258 70 34 = (290080, 42356860, 13205080, 7429016140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_34
theorem groupStats_259_70_34 : statsWU 259 70 34 = (291375, 42692265, 13265280, 7515886035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_34
theorem groupStats_260_70_34 : statsWU 260 70 34 = (292670, 43028965, 13325480, 7603428035) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_70_34
theorem groupStats_261_70_34 : statsWU 261 70 34 = (293965, 43366960, 13385680, 7691644730) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_70_34
theorem groupStats_262_70_34 : statsWU 262 70 34 = (295260, 43706250, 13445880, 7780538710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_70_34

def baseRank_70_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData395
def tailRank_70_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
theorem rank_eq_70_35 : buildWUTables 70 35 = (baseRank_70_35, tailRank_70_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_70_35
theorem groupStats_256_70_35 : statsWU 256 70 35 = (287712, 41722236, 13100220, 7262893836) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_70_35
theorem groupStats_257_70_35 : statsWU 257 70 35 = (289008, 42055308, 13160490, 7348493340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_70_35
theorem groupStats_258_70_35 : statsWU 258 70 35 = (290304, 42389676, 13220760, 7434760284) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_70_35
theorem groupStats_259_70_35 : statsWU 259 70 35 = (291600, 42725340, 13281030, 7521697260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_70_35
theorem groupStats_260_70_35 : statsWU 260 70 35 = (292896, 43062300, 13341300, 7609306860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_70_35
theorem groupStats_261_70_35 : statsWU 261 70 35 = (294192, 43400556, 13401570, 7697591676) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_70_35
theorem groupStats_262_70_35 : statsWU 262 70 35 = (295488, 43740108, 13461840, 7786554300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_70_35
theorem groupStats_267_70_35 : statsWU 267 70 35 = (301968, 45457308, 13763190, 8241625260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_70_35

def baseRank_71_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData396
def tailRank_71_31 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData87
theorem rank_eq_71_31 : buildWUTables 71 31 = (baseRank_71_31, tailRank_71_31) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_31
theorem groupStats_210_71_31 : statsWU 210 71 31 = (230256, 28116160, 10490000, 4050029200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_210_71_31

def baseRank_71_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData397
def tailRank_71_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData95
theorem rank_eq_71_32 : buildWUTables 71 32 = (baseRank_71_32, tailRank_71_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_32
theorem groupStats_185_71_32 : statsWU 185 71 32 = (198660, 21754480, 9034828, 2779338100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_32
theorem groupStats_186_71_32 : statsWU 186 71 32 = (199980, 22000000, 9096824, 2825004820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_71_32
theorem groupStats_191_71_32 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_191_71_32
theorem groupStats_253_71_32 : statsWU 253 71 32 = (288420, 41456800, 13250556, 7138577380) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_71_32
theorem groupStats_254_71_32 : statsWU 254 71 32 = (289740, 41792080, 13312552, 7223738500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_71_32
theorem groupStats_266_71_32 : statsWU 266 71 32 = (305580, 45918400, 14056504, 8298833620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_71_32
theorem groupStats_267_71_32 : statsWU 267 71 32 = (306900, 46270840, 14118500, 8392935100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_71_32
theorem groupStats_268_71_32 : statsWU 268 71 32 = (308220, 46624600, 14180496, 8487742780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_71_32
theorem groupStats_269_71_32 : statsWU 269 71 32 = (309540, 46979680, 14242492, 8583259300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_71_32
theorem groupStats_270_71_32 : statsWU 270 71 32 = (310860, 47336080, 14304488, 8679487300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_71_32

def baseRank_71_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData398
def tailRank_71_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData102
theorem rank_eq_71_33 : buildWUTables 71 33 = (baseRank_71_33, tailRank_71_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_33
private theorem baseStats_71_33 : tailBase 71 33 = (47073, 2335307, 1919861, 125577725) := by decide +kernel
private theorem plateStats_71_33 : tailPlate 71 33 = (1326, 62407) := by decide +kernel
theorem groupStats_184_71_33 : statsWU 184 71 33 = (198237, 21608717, 9034259, 2746635515) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_71_33
theorem groupStats_185_71_33 : statsWU 185 71 33 = (199563, 21854027, 9096666, 2792017865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_33
theorem groupStats_205_71_33 : statsWU 205 71 33 = (226083, 27038687, 10344806, 3806500685) :=
  statsWU_of_cached (by decide) baseStats_71_33 plateStats_71_33 (by decide +kernel)
theorem groupStats_265_71_33 : statsWU 265 71 33 = (305643, 45775067, 14089226, 8242779545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_71_33
theorem groupStats_266_71_33 : statsWU 266 71 33 = (306969, 46127783, 14151633, 8336602001) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_71_33
theorem groupStats_267_71_33 : statsWU 267 71 33 = (308295, 46481825, 14214040, 8431131215) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_71_33
theorem groupStats_268_71_33 : statsWU 268 71 33 = (309621, 46837193, 14276447, 8526369839) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_71_33
theorem groupStats_269_71_33 : statsWU 269 71 33 = (310947, 47193887, 14338854, 8622320525) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_71_33


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_71_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData399
def tailRank_71_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData109
theorem rank_eq_71_34 : buildWUTables 71 34 = (baseRank_71_34, tailRank_71_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_34
private theorem baseStats_71_34 : tailBase 71 34 = (47215, 2342795, 1929725, 125987575) := by decide +kernel
private theorem plateStats_71_34 : tailPlate 71 34 = (1330, 62685) := by decide +kernel
theorem groupStats_183_71_34 : statsWU 183 71 34 = (197505, 21429625, 9013130, 2709923545) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_184_71_34 : statsWU 184 71 34 = (198835, 21674345, 9075815, 2754952025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_71_34
theorem groupStats_185_71_34 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_34
theorem groupStats_264_71_34 : statsWU 264 71 34 = (305235, 45561145, 14090615, 8174276425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_71_34
theorem groupStats_265_71_34 : statsWU 265 71 34 = (306565, 45913595, 14153300, 8267675675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_71_34
theorem groupStats_266_71_34 : statsWU 266 71 34 = (307895, 46267375, 14215985, 8361781155) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_71_34
theorem groupStats_267_71_34 : statsWU 267 71 34 = (309225, 46622485, 14278670, 8456595525) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_71_34
theorem groupStats_268_71_34 : statsWU 268 71 34 = (310555, 46978925, 14341355, 8552121445) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_71_34

def baseRank_71_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData400
def tailRank_71_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData116
theorem rank_eq_71_35 : buildWUTables 71 35 = (baseRank_71_35, tailRank_71_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_71_35
theorem groupStats_183_71_35 : statsWU 183 71 35 = (197802, 21462072, 9034068, 2714014158) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_183_71_35
theorem groupStats_184_71_35 : statsWU 184 71 35 = (199134, 21707160, 9096894, 2759110350) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_71_35
theorem groupStats_185_71_35 : statsWU 185 71 35 = (200466, 21953580, 9159720, 2804698050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_71_35
theorem groupStats_256_71_35 : statsWU 256 71 35 = (295038, 42853992, 13620366, 7463409342) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_71_35
theorem groupStats_264_71_35 : statsWU 264 71 35 = (305694, 45629880, 14122974, 8186584110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_71_35
theorem groupStats_265_71_35 : statsWU 265 71 35 = (307026, 45982860, 14185800, 8280123810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_71_35
theorem groupStats_266_71_35 : statsWU 266 71 35 = (308358, 46337172, 14248626, 8374370802) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_71_35
theorem groupStats_267_71_35 : statsWU 267 71 35 = (309690, 46692816, 14311452, 8469327750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_71_35

def baseRank_72_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData401
def tailRank_72_32 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData96
theorem rank_eq_72_32 : buildWUTables 72 32 = (baseRank_72_32, tailRank_72_32) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_32
theorem groupStats_181_72_32 : statsWU 181 72 32 = (197538, 21276827, 9086220, 2665264327) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_72_32
theorem groupStats_241_72_32 : statsWU 241 72 32 = (278718, 38446397, 12948540, 6320975617) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_72_32

def baseRank_72_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData402
def tailRank_72_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData103
theorem rank_eq_72_33 : buildWUTables 72 33 = (baseRank_72_33, tailRank_72_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_33
private theorem baseStats_72_33 : tailBase 72 33 = (48960, 2463300, 2022660, 134339100) := by decide +kernel
private theorem plateStats_72_33 : tailPlate 72 33 = (1360, 64855) := by decide +kernel
theorem groupStats_180_72_33 : statsWU 180 72 33 = (197200, 21141540, 9091855, 2634554940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_72_33
theorem groupStats_181_72_33 : statsWU 181 72 33 = (198560, 21387700, 9156710, 2679109900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_72_33
theorem groupStats_207_72_33 : statsWU 207 72 33 = (233920, 28265220, 10842940, 4018776540) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_260_72_33 : statsWU 260 72 33 = (306000, 45131940, 14280255, 7982455740) :=
  statsWU_of_cached (by decide) baseStats_72_33 plateStats_72_33 (by decide +kernel)
theorem groupStats_261_72_33 : statsWU 261 72 33 = (307360, 45486900, 14345110, 8075100300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_72_33
theorem groupStats_262_72_33 : statsWU 262 72 33 = (308720, 45843220, 14409965, 8168456140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_72_33
theorem groupStats_263_72_33 : statsWU 263 72 33 = (310080, 46200900, 14474820, 8262525980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_72_33
theorem groupStats_264_72_33 : statsWU 264 72 33 = (311440, 46559940, 14539675, 8357312540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_72_33
theorem groupStats_265_72_33 : statsWU 265 72 33 = (312800, 46920340, 14604530, 8452818540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_72_33
theorem groupStats_268_72_33 : statsWU 268 72 33 = (316880, 48009700, 14799095, 8743680380) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_72_33
theorem groupStats_269_72_33 : statsWU 269 72 33 = (318240, 48375540, 14863950, 8842091340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_72_33
theorem groupStats_270_72_33 : statsWU 270 72 33 = (319600, 48742740, 14928805, 8941235340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_72_33

def baseRank_72_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData403
def tailRank_72_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData110
theorem rank_eq_72_34 : buildWUTables 72 34 = (baseRank_72_34, tailRank_72_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_34
private theorem baseStats_72_34 : tailBase 72 34 = (49140, 2472925, 2035250, 134873375) := by decide +kernel
private theorem plateStats_72_34 : tailPlate 72 34 = (1365, 65205) := by decide +kernel
theorem groupStats_179_72_34 : statsWU 179 72 34 = (196560, 20974135, 9077390, 2600055185) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_180_72_34 : statsWU 180 72 34 = (197925, 21219835, 9142595, 2644281185) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_72_34
theorem groupStats_181_72_34 : statsWU 181 72 34 = (199290, 21466900, 9207800, 2688999950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_181_72_34
theorem groupStats_206_72_34 : statsWU 206 72 34 = (233415, 28087150, 10837925, 3975102950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_206_72_34
theorem groupStats_259_72_34 : statsWU 259 72 34 = (305760, 44943535, 14293790, 7919569385) :=
  statsWU_of_cached (by decide) baseStats_72_34 plateStats_72_34 (by decide +kernel)
theorem groupStats_260_72_34 : statsWU 260 72 34 = (307125, 45298435, 14358995, 8011843385) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_72_34
theorem groupStats_261_72_34 : statsWU 261 72 34 = (308490, 45654700, 14424200, 8104828550) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_72_34
theorem groupStats_262_72_34 : statsWU 262 72 34 = (309855, 46012330, 14489405, 8198527610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_72_34
theorem groupStats_263_72_34 : statsWU 263 72 34 = (311220, 46371325, 14554610, 8292943295) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_72_34
theorem groupStats_267_72_34 : statsWU 267 72 34 = (316680, 47820955, 14815430, 8677826885) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_72_34
theorem groupStats_268_72_34 : statsWU 268 72 34 = (318045, 48186775, 14880635, 8775866645) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_72_34
theorem groupStats_269_72_34 : statsWU 269 72 34 = (319410, 48553960, 14945840, 8874639410) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_72_34


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q8 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_72_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData404
def tailRank_72_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData117
theorem rank_eq_72_35 : buildWUTables 72 35 = (baseRank_72_35, tailRank_72_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_35
private theorem baseStats_72_35 : tailBase 72 35 = (49248, 2478702, 2042916, 135194082) := by decide +kernel
private theorem plateStats_72_35 : tailPlate 72 35 = (1368, 65418) := by decide +kernel
theorem groupStats_179_72_35 : statsWU 179 72 35 = (196992, 21020574, 9108060, 2605793874) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_180_72_35 : statsWU 180 72 35 = (198360, 21266814, 9173478, 2650117074) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_180_72_35
theorem groupStats_206_72_35 : statsWU 206 72 35 = (233928, 28149222, 10874346, 3983863722) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_259_72_35 : statsWU 259 72 35 = (306432, 45042654, 14341500, 7936999314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_35
theorem groupStats_260_72_35 : statsWU 260 72 35 = (307800, 45398334, 14406918, 8029476114) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_72_35
theorem groupStats_261_72_35 : statsWU 261 72 35 = (309168, 45755382, 14472336, 8122665642) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_72_35
theorem groupStats_262_72_35 : statsWU 262 72 35 = (310536, 46113798, 14537754, 8216570634) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_72_35
theorem groupStats_263_72_35 : statsWU 263 72 35 = (311904, 46473582, 14603172, 8311193826) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
theorem groupStats_267_72_35 : statsWU 267 72 35 = (317376, 47926398, 14864844, 8696923314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_72_35
theorem groupStats_268_72_35 : statsWU 268 72 35 = (318744, 48293022, 14930262, 8795178546) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_72_35

def baseRank_72_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_36 : buildWUTables 72 36 = (baseRank_72_36, tailRank_72_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_36
private theorem baseStats_72_36 : tailBase 72 36 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_36 : tailPlate 72 36 = (1369, 65490) := by decide +kernel
theorem groupStats_206_72_36 : statsWU 206 72 36 = (234099, 28169913, 10886658, 3986784003) :=
  statsWU_of_cached (by decide) baseStats_72_36 plateStats_72_36 (by decide +kernel)
theorem groupStats_249_72_36 : statsWU 249 72 36 = (292966, 41591589, 13702728, 7055991649) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_72_36
theorem groupStats_253_72_36 : statsWU 253 72 36 = (298442, 42968803, 13964688, 7402367815) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_72_36
theorem groupStats_258_72_36 : statsWU 258 72 36 = (305287, 44721123, 14292138, 7850975425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_72_36
theorem groupStats_259_72_36 : statsWU 259 72 36 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_36
theorem groupStats_260_72_36 : statsWU 260 72 36 = (308025, 45431634, 14423118, 8035353714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_72_36

def baseRank_72_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_37 : buildWUTables 72 37 = (baseRank_72_37, tailRank_72_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_37
private theorem baseStats_72_37 : tailBase 72 37 = (49284, 2480628, 2045508, 135301008) := by decide +kernel
private theorem plateStats_72_37 : tailPlate 72 37 = (1369, 65490) := by decide +kernel
theorem groupStats_248_72_37 : statsWU 248 72 37 = (291597, 41250708, 13637238, 6971112280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_72_37
theorem groupStats_259_72_37 : statsWU 259 72 37 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_37
theorem groupStats_261_72_37 : statsWU 261 72 37 = (309394, 45788943, 14488608, 8128611363) :=
  statsWU_of_cached (by decide) baseStats_72_37 plateStats_72_37 (by decide +kernel)

def baseRank_72_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_38 : buildWUTables 72 38 = (baseRank_72_38, tailRank_72_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_38
theorem groupStats_257_72_38 : statsWU 257 72 38 = (303918, 44367921, 14226648, 7759849309) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_72_38
theorem groupStats_259_72_38 : statsWU 259 72 38 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_38

def baseRank_72_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_39 : buildWUTables 72 39 = (baseRank_72_39, tailRank_72_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_39
theorem groupStats_240_72_39 : statsWU 240 72 39 = (280645, 38572944, 13113318, 6316341484) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_240_72_39
theorem groupStats_259_72_39 : statsWU 259 72 39 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_39


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q9 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_72_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_40 : buildWUTables 72 40 = (baseRank_72_40, tailRank_72_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_40
theorem groupStats_259_72_40 : statsWU 259 72 40 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_40

def baseRank_72_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_41 : buildWUTables 72 41 = (baseRank_72_41, tailRank_72_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_41
theorem groupStats_259_72_41 : statsWU 259 72 41 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_41

def baseRank_72_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData405
def tailRank_72_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData124
theorem rank_eq_72_42 : buildWUTables 72 42 = (baseRank_72_42, tailRank_72_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_72_42
theorem groupStats_259_72_42 : statsWU 259 72 42 = (306656, 45075694, 14357628, 7942809314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_72_42

def baseRank_73_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData406
def tailRank_73_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData104
theorem rank_eq_73_33 : buildWUTables 73 33 = (baseRank_73_33, tailRank_73_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_33
private theorem baseStats_73_33 : tailBase 73 33 = (50881, 2595628, 2128468, 143534604) := by decide +kernel
private theorem plateStats_73_33 : tailPlate 73 33 = (1394, 67337) := by decide +kernel
theorem groupStats_234_73_33 : statsWU 234 73 33 = (276709, 37260226, 13037062, 5958417414) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_73_33
theorem groupStats_235_73_33 : statsWU 235 73 33 = (278103, 37587816, 13104399, 6035401064) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_73_33
theorem groupStats_236_73_33 : statsWU 236 73 33 = (279497, 37916800, 13171736, 6113041288) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_73_33
theorem groupStats_264_73_33 : statsWU 264 73 33 = (318529, 47694316, 15057172, 8564855884) :=
  statsWU_of_cached (by decide) baseStats_73_33 plateStats_73_33 (by decide +kernel)
theorem groupStats_265_73_33 : statsWU 265 73 33 = (319923, 48063726, 15124509, 8662749534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_73_33
theorem groupStats_266_73_33 : statsWU 266 73 33 = (321317, 48434530, 15191846, 8761383398) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_73_33
theorem groupStats_267_73_33 : statsWU 267 73 33 = (322711, 48806728, 15259183, 8860760264) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_73_33
theorem groupStats_268_73_33 : statsWU 268 73 33 = (324105, 49180320, 15326520, 8960882920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_73_33
theorem groupStats_269_73_33 : statsWU 269 73 33 = (325499, 49555306, 15393857, 9061754154) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_33
theorem groupStats_270_73_33 : statsWU 270 73 33 = (326893, 49931686, 15461194, 9163376754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_73_33
theorem groupStats_271_73_33 : statsWU 271 73 33 = (328287, 50309460, 15528531, 9265753508) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_73_33

def baseRank_73_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData407
def tailRank_73_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData111
theorem rank_eq_73_34 : buildWUTables 73 34 = (baseRank_73_34, tailRank_73_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_34
private theorem baseStats_73_34 : tailBase 73 34 = (51100, 2607500, 2143890, 144202800) := by decide +kernel
private theorem plateStats_73_34 : tailPlate 73 34 = (1400, 67760) := by decide +kernel
theorem groupStats_234_73_34 : statsWU 234 73 34 = (277900, 37421300, 13121010, 5984113800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_73_34
theorem groupStats_235_73_34 : statsWU 235 73 34 = (279300, 37750300, 13188770, 6061428800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_73_34
theorem groupStats_247_73_34 : statsWU 247 73 34 = (296100, 41807500, 14001890, 7041442800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_263_73_34 : statsWU 263 73 34 = (318500, 47530700, 15086050, 8504196400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_264_73_34 : statsWU 264 73 34 = (319900, 47900300, 15153810, 8601770800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_73_34
theorem groupStats_265_73_34 : statsWU 265 73 34 = (321300, 48271300, 15221570, 8700085800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_73_34
theorem groupStats_266_73_34 : statsWU 266 73 34 = (322700, 48643700, 15289330, 8799144200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_73_34
theorem groupStats_267_73_34 : statsWU 267 73 34 = (324100, 49017500, 15357090, 8898948800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_73_34
theorem groupStats_268_73_34 : statsWU 268 73 34 = (325500, 49392700, 15424850, 8999502400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_73_34
theorem groupStats_269_73_34 : statsWU 269 73 34 = (326900, 49769300, 15492610, 9100807800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_34
theorem groupStats_270_73_34 : statsWU 270 73 34 = (328300, 50147300, 15560370, 9202867800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_73_34


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q10 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_73_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData408
def tailRank_73_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData118
theorem rank_eq_73_35 : buildWUTables 73 35 = (baseRank_73_35, tailRank_73_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_35
private theorem baseStats_73_35 : tailBase 73 35 = (51246, 2615418, 2154324, 144648504) := by decide +kernel
private theorem plateStats_73_35 : tailPlate 73 35 = (1404, 68046) := by decide +kernel
theorem groupStats_234_73_35 : statsWU 234 73 35 = (278694, 37528686, 13177776, 6001244964) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_73_35
theorem groupStats_262_73_35 : statsWU 262 73 35 = (318006, 47297718, 15083064, 8431414524) :=
  statsWU_of_cached (by decide) baseStats_73_35 plateStats_73_35 (by decide +kernel)
theorem groupStats_263_73_35 : statsWU 263 73 35 = (319410, 47666970, 15151110, 8528527800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_73_35
theorem groupStats_264_73_35 : statsWU 264 73 35 = (320814, 48037626, 15219156, 8626380984) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_73_35
theorem groupStats_265_73_35 : statsWU 265 73 35 = (322218, 48409686, 15287202, 8724976884) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_73_35
theorem groupStats_266_73_35 : statsWU 266 73 35 = (323622, 48783150, 15355248, 8824318308) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_73_35
theorem groupStats_268_73_35 : statsWU 268 73 35 = (326430, 49534290, 15491340, 9025248960) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_73_35
theorem groupStats_269_73_35 : statsWU 269 73 35 = (327834, 49911966, 15559386, 9126843804) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_35

def baseRank_73_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_36 : buildWUTables 73 36 = (baseRank_73_36, tailRank_73_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_36
theorem groupStats_234_73_36 : statsWU 234 73 36 = (279091, 37582380, 13206558, 6009810618) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_73_36
theorem groupStats_247_73_36 : statsWU 247 73 36 = (297369, 41987378, 14093041, 7071671028) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_73_36
theorem groupStats_255_73_36 : statsWU 255 73 36 = (308617, 44816250, 14638569, 7783191388) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_73_36
theorem groupStats_269_73_36 : statsWU 269 73 36 = (328301, 49983300, 15593243, 9139861878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_73_36
theorem groupStats_274_73_36 : statsWU 274 73 36 = (335331, 51895460, 15934198, 9659983458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_73_36

def baseRank_73_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_37 : buildWUTables 73 37 = (baseRank_73_37, tailRank_73_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_37
private theorem baseStats_73_37 : tailBase 73 37 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_37 : tailPlate 73 37 = (1406, 68191) := by decide +kernel
theorem groupStats_234_73_37 : statsWU 234 73 37 = (279091, 37582380, 13206558, 6009810618) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_73_37
theorem groupStats_246_73_37 : statsWU 246 73 37 = (295963, 41640096, 14024850, 6985892374) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_73_37
theorem groupStats_248_73_37 : statsWU 248 73 37 = (298775, 42336066, 14161232, 7158145652) :=
  statsWU_of_cached (by decide) baseStats_73_37 plateStats_73_37 (by decide +kernel)
theorem groupStats_253_73_37 : statsWU 253 73 37 = (305805, 44100596, 14502187, 7601056742) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_73_37
theorem groupStats_254_73_37 : statsWU 254 73 37 = (307211, 44457720, 14570378, 7691766238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_73_37
theorem groupStats_273_73_37 : statsWU 273 73 37 = (333925, 51510216, 15866007, 9554426602) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_73_37

def baseRank_73_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_38 : buildWUTables 73 38 = (baseRank_73_38, tailRank_73_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_38
private theorem baseStats_73_38 : tailBase 73 38 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_38 : tailPlate 73 38 = (1406, 68191) := by decide +kernel
theorem groupStats_248_73_38 : statsWU 248 73 38 = (298775, 42336066, 14161232, 7158145652) :=
  statsWU_of_cached (by decide) baseStats_73_38 plateStats_73_38 (by decide +kernel)
theorem groupStats_254_73_38 : statsWU 254 73 38 = (307211, 44457720, 14570378, 7691766238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_73_38

def baseRank_73_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_39 : buildWUTables 73 39 = (baseRank_73_39, tailRank_73_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_39
private theorem baseStats_73_39 : tailBase 73 39 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_39 : tailPlate 73 39 = (1406, 68191) := by decide +kernel
theorem groupStats_245_73_39 : statsWU 245 73 39 = (294557, 41294220, 13956659, 6900806878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_73_39
theorem groupStats_248_73_39 : statsWU 248 73 39 = (298775, 42336066, 14161232, 7158145652) :=
  statsWU_of_cached (by decide) baseStats_73_39 plateStats_73_39 (by decide +kernel)
theorem groupStats_254_73_39 : statsWU 254 73 39 = (307211, 44457720, 14570378, 7691766238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_73_39
theorem groupStats_272_73_39 : statsWU 272 73 39 = (332519, 51126378, 15797816, 9449638828) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_73_39


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q11 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_73_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_40 : buildWUTables 73 40 = (baseRank_73_40, tailRank_73_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_40
theorem groupStats_245_73_40 : statsWU 245 73 40 = (294557, 41294220, 13956659, 6900806878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_73_40
theorem groupStats_254_73_40 : statsWU 254 73 40 = (307211, 44457720, 14570378, 7691766238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_73_40
theorem groupStats_272_73_40 : statsWU 272 73 40 = (332519, 51126378, 15797816, 9449638828) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_73_40

def baseRank_73_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_41 : buildWUTables 73 41 = (baseRank_73_41, tailRank_73_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_41
theorem groupStats_245_73_41 : statsWU 245 73 41 = (294557, 41294220, 13956659, 6900806878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_73_41
theorem groupStats_254_73_41 : statsWU 254 73 41 = (307211, 44457720, 14570378, 7691766238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_73_41

def baseRank_73_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData409
def tailRank_73_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData125
theorem rank_eq_73_42 : buildWUTables 73 42 = (baseRank_73_42, tailRank_73_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_73_42
theorem groupStats_245_73_42 : statsWU 245 73 42 = (294557, 41294220, 13956659, 6900806878) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_73_42
theorem groupStats_254_73_42 : statsWU 254 73 42 = (307211, 44457720, 14570378, 7691766238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_73_42

def baseRank_74_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData410
def tailRank_74_33 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData105
theorem rank_eq_74_33 : buildWUTables 74 33 = (baseRank_74_33, tailRank_74_33) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_33
private theorem baseStats_74_33 : tailBase 74 33 = (52836, 2732359, 2237319, 153177871) := by decide +kernel
private theorem plateStats_74_33 : tailPlate 74 33 = (1428, 69853) := by decide +kernel
theorem groupStats_194_74_33 : statsWU 194 74 33 = (225624, 25885951, 10689532, 3466560559) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_194_74_33
theorem groupStats_232_74_33 : statsWU 232 74 33 = (279888, 37471315, 13343946, 5946561019) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_74_33
theorem groupStats_233_74_33 : statsWU 233 74 33 = (281316, 37804039, 13413799, 6024085711) :=
  statsWU_of_cached (by decide) baseStats_74_33 plateStats_74_33 (by decide +kernel)

def baseRank_74_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData411
def tailRank_74_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData112
theorem rank_eq_74_34 : buildWUTables 74 34 = (baseRank_74_34, tailRank_74_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_34
private theorem baseStats_74_34 : tailBase 74 34 = (53095, 2746590, 2255680, 153989850) := by decide +kernel
private theorem plateStats_74_34 : tailPlate 74 34 = (1435, 70350) := by decide +kernel
theorem groupStats_186_74_34 : statsWU 186 74 34 = (215250, 23826740, 10205230, 3066942270) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_187_74_34 : statsWU 187 74 34 = (216685, 24095085, 10275580, 3117122785) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_188_74_34 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_34
theorem groupStats_189_74_34 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_74_34
theorem groupStats_190_74_34 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_190_74_34
theorem groupStats_231_74_34 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_74_34
theorem groupStats_232_74_34 : statsWU 232 74 34 = (281260, 37655835, 13441330, 5975771935) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_255_74_34 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_74_34
theorem groupStats_265_74_34 : statsWU 265 74 34 = (328615, 49447230, 15762880, 8916122810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_34
theorem groupStats_266_74_34 : statsWU 266 74 34 = (330050, 49828940, 15833230, 9017657670) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_267_74_34 : statsWU 267 74 34 = (331485, 50212085, 15903580, 9119957385) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_269_74_34 : statsWU 269 74 34 = (334355, 50982680, 16044280, 9326862860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_74_34
theorem groupStats_270_74_34 : statsWU 270 74 34 = (335790, 51370130, 16114630, 9431474360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_74_34
theorem groupStats_271_74_34 : statsWU 271 74 34 = (337225, 51759015, 16184980, 9536862195) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_74_34


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q12 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_74_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData412
def tailRank_74_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData119
theorem rank_eq_74_35 : buildWUTables 74 35 = (baseRank_74_35, tailRank_74_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_35
private theorem baseStats_74_35 : tailBase 74 35 = (53280, 2756760, 2268990, 154570200) := by decide +kernel
private theorem plateStats_74_35 : tailPlate 74 35 = (1440, 70710) := by decide +kernel
theorem groupStats_186_74_35 : statsWU 186 74 35 = (216000, 23910360, 10259220, 3077672280) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_187_74_35 : statsWU 187 74 35 = (217440, 24179640, 10329930, 3128027640) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_188_74_35 : statsWU 188 74 35 = (218880, 24450360, 10400640, 3178923000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_35
theorem groupStats_189_74_35 : statsWU 189 74 35 = (220320, 24722520, 10471350, 3230361240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_189_74_35
theorem groupStats_193_74_35 : statsWU 193 74 35 = (226080, 25825560, 10754190, 3441600600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_193_74_35
theorem groupStats_231_74_35 : statsWU 231 74 35 = (280800, 37453560, 13441170, 5919130680) :=
  statsWU_of_cached (by decide) baseStats_74_35 plateStats_74_35 (by decide +kernel)
theorem groupStats_265_74_35 : statsWU 265 74 35 = (329760, 49620120, 15845310, 8947233240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_35
theorem groupStats_268_74_35 : statsWU 268 74 35 = (334080, 50773560, 16057440, 9255204600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_74_35
theorem groupStats_269_74_35 : statsWU 269 74 35 = (335520, 51160920, 16128150, 9359404440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_74_35
theorem groupStats_270_74_35 : statsWU 270 74 35 = (336960, 51549720, 16198860, 9464380440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_74_35

def baseRank_74_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData413
def tailRank_74_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData126
theorem rank_eq_74_36 : buildWUTables 74 36 = (baseRank_74_36, tailRank_74_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_36
private theorem baseStats_74_36 : tailBase 74 36 = (53391, 2762864, 2277091, 154918556) := by decide +kernel
private theorem plateStats_74_36 : tailPlate 74 36 = (1443, 70929) := by decide +kernel
theorem groupStats_185_74_36 : statsWU 185 74 36 = (215007, 23692136, 10221139, 3034188404) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_186_74_36 : statsWU 186 74 36 = (216450, 23960534, 10292068, 3084110432) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_187_74_36 : statsWU 187 74 36 = (217893, 24230375, 10362997, 3134570699) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_188_74_36 : statsWU 188 74 36 = (219336, 24501659, 10433926, 3185572091) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_36
theorem groupStats_231_74_36 : statsWU 231 74 36 = (281385, 37531949, 13483873, 5931488537) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
theorem groupStats_250_74_36 : statsWU 250 74 36 = (308802, 44139446, 14831524, 7524717824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_74_36
theorem groupStats_259_74_36 : statsWU 259 74 36 = (321789, 47451131, 15469885, 8369284079) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_74_36
theorem groupStats_267_74_36 : statsWU 267 74 36 = (333333, 50492975, 16037317, 9170870579) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_74_36
theorem groupStats_268_74_36 : statsWU 268 74 36 = (334776, 50879699, 16108246, 9274512611) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_74_36
theorem groupStats_269_74_36 : statsWU 269 74 36 = (336219, 51267866, 16179175, 9378929534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_74_36

def baseRank_74_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_37 : buildWUTables 74 37 = (baseRank_74_37, tailRank_74_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_37
private theorem baseStats_74_37 : tailBase 74 37 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_37 : tailPlate 74 37 = (1444, 71003) := by decide +kernel
theorem groupStats_185_74_37 : statsWU 185 74 37 = (215156, 23708675, 10232165, 3036299883) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_186_74_37 : statsWU 186 74 37 = (216600, 23977259, 10303168, 3086256507) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_187_74_37 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_187_74_37
theorem groupStats_188_74_37 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_188_74_37
theorem groupStats_231_74_37 : statsWU 231 74 37 = (281580, 37558079, 13498303, 5935607847) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_250_74_37 : statsWU 250 74 37 = (309016, 44170155, 14847360, 7529941243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_74_37
theorem groupStats_266_74_37 : statsWU 266 74 37 = (332120, 50142539, 15983408, 9074293467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_74_37
theorem groupStats_267_74_37 : statsWU 267 74 37 = (333564, 50528087, 16054411, 9177234783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_74_37
theorem groupStats_268_74_37 : statsWU 268 74 37 = (335008, 50915079, 16125414, 9280948639) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_74_37

def baseRank_74_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_38 : buildWUTables 74 38 = (baseRank_74_38, tailRank_74_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_38
theorem groupStats_249_74_38 : statsWU 249 74 38 = (307572, 43809155, 14776357, 7439691243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_74_38
theorem groupStats_265_74_38 : statsWU 265 74 38 = (330676, 49758435, 15912405, 8972121803) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_38
theorem groupStats_266_74_38 : statsWU 266 74 38 = (332120, 50142539, 15983408, 9074293467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_74_38
theorem groupStats_267_74_38 : statsWU 267 74 38 = (333564, 50528087, 16054411, 9177234783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_74_38

def baseRank_74_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_39 : buildWUTables 74 39 = (baseRank_74_39, tailRank_74_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_39
theorem groupStats_225_74_39 : statsWU 225 74 39 = (272916, 35578355, 13072285, 5483215643) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_225_74_39
theorem groupStats_249_74_39 : statsWU 249 74 39 = (307572, 43809155, 14776357, 7439691243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_74_39
theorem groupStats_265_74_39 : statsWU 265 74 39 = (330676, 49758435, 15912405, 8972121803) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_39
theorem groupStats_266_74_39 : statsWU 266 74 39 = (332120, 50142539, 15983408, 9074293467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_74_39
theorem groupStats_267_74_39 : statsWU 267 74 39 = (333564, 50528087, 16054411, 9177234783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_74_39


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q13 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_74_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_40 : buildWUTables 74 40 = (baseRank_74_40, tailRank_74_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_40
theorem groupStats_225_74_40 : statsWU 225 74 40 = (272916, 35578355, 13072285, 5483215643) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_225_74_40
theorem groupStats_249_74_40 : statsWU 249 74 40 = (307572, 43809155, 14776357, 7439691243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_74_40
theorem groupStats_265_74_40 : statsWU 265 74 40 = (330676, 49758435, 15912405, 8972121803) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_40
theorem groupStats_266_74_40 : statsWU 266 74 40 = (332120, 50142539, 15983408, 9074293467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_74_40
theorem groupStats_267_74_40 : statsWU 267 74 40 = (333564, 50528087, 16054411, 9177234783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_74_40

def baseRank_74_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_41 : buildWUTables 74 41 = (baseRank_74_41, tailRank_74_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_41
theorem groupStats_249_74_41 : statsWU 249 74 41 = (307572, 43809155, 14776357, 7439691243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_74_41
theorem groupStats_265_74_41 : statsWU 265 74 41 = (330676, 49758435, 15912405, 8972121803) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_41
theorem groupStats_266_74_41 : statsWU 266 74 41 = (332120, 50142539, 15983408, 9074293467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_74_41
theorem groupStats_267_74_41 : statsWU 267 74 41 = (333564, 50528087, 16054411, 9177234783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_74_41

def baseRank_74_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData414
def tailRank_74_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
theorem rank_eq_74_42 : buildWUTables 74 42 = (baseRank_74_42, tailRank_74_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_74_42
theorem groupStats_249_74_42 : statsWU 249 74 42 = (307572, 43809155, 14776357, 7439691243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_74_42
theorem groupStats_265_74_42 : statsWU 265 74 42 = (330676, 49758435, 15912405, 8972121803) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_74_42
theorem groupStats_266_74_42 : statsWU 266 74 42 = (332120, 50142539, 15983408, 9074293467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_74_42
theorem groupStats_267_74_42 : statsWU 267 74 42 = (333564, 50528087, 16054411, 9177234783) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_74_42

def baseRank_75_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData415
def tailRank_75_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData113
theorem rank_eq_75_34 : buildWUTables 75 34 = (baseRank_75_34, tailRank_75_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_34
private theorem baseStats_75_34 : tailBase 75 34 = (55125, 2890265, 2370655, 164248735) := by decide +kernel
private theorem plateStats_75_34 : tailPlate 75 34 = (1470, 72975) := by decide +kernel
theorem groupStats_185_75_34 : statsWU 185 75 34 = (218295, 24102365, 10470880, 3089342935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_75_34
theorem groupStats_186_75_34 : statsWU 186 75 34 = (219765, 24375785, 10543855, 3140199055) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_186_75_34
theorem groupStats_217_75_34 : statsWU 217 75 34 = (265335, 33580925, 12806080, 5003282935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_75_34
theorem groupStats_224_75_34 : statsWU 224 75 34 = (275625, 35855015, 13316905, 5505897985) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_224_75_34
theorem groupStats_225_75_34 : statsWU 225 75 34 = (277095, 36185765, 13389880, 5580316735) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem groupStats_239_75_34 : statsWU 239 75 34 = (297675, 40970615, 14411530, 6693128785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_75_34
theorem groupStats_249_75_34 : statsWU 249 75 34 = (312375, 44564765, 15141280, 7572019735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_75_34
theorem groupStats_269_75_34 : statsWU 269 75 34 = (341775, 52194065, 16600780, 9552800635) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_75_34
theorem groupStats_270_75_34 : statsWU 270 75 34 = (343245, 52590965, 16673755, 9659963635) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_75_34
theorem groupStats_271_75_34 : statsWU 271 75 34 = (344715, 52989335, 16746730, 9767921905) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_75_34
theorem groupStats_272_75_34 : statsWU 272 75 34 = (346185, 53389175, 16819705, 9876678385) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_75_34

def baseRank_75_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData416
def tailRank_75_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData120
theorem rank_eq_75_35 : buildWUTables 75 35 = (baseRank_75_35, tailRank_75_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_35
private theorem baseStats_75_35 : tailBase 75 35 = (55350, 2902800, 2386950, 164973750) := by decide +kernel
private theorem plateStats_75_35 : tailPlate 75 35 = (1476, 73410) := by decide +kernel
theorem groupStats_184_75_35 : statsWU 184 75 35 = (217710, 23928420, 10462050, 3051491010) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_75_35
theorem groupStats_185_75_35 : statsWU 185 75 35 = (219186, 24201480, 10535460, 3102007110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_185_75_35
theorem groupStats_214_75_35 : statsWU 214 75 35 = (261990, 32762280, 12664350, 4817163390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_214_75_35
theorem groupStats_224_75_35 : statsWU 224 75 35 = (276750, 36002100, 13398450, 5528425650) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_225_75_35 : statsWU 225 75 35 = (278226, 36334200, 13471860, 5603148150) :=
  statsWU_of_cached (by decide) baseStats_75_35 plateStats_75_35 (by decide +kernel)
theorem groupStats_270_75_35 : statsWU 270 75 35 = (344646, 52806360, 16775310, 9699446670) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_75_35
theorem groupStats_271_75_35 : statsWU 271 75 35 = (346122, 53206356, 16848720, 9807845586) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_75_35


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q14 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_75_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData417
def tailRank_75_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData127
theorem rank_eq_75_36 : buildWUTables 75 36 = (baseRank_75_36, tailRank_75_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_36
theorem groupStats_184_75_36 : statsWU 184 75 36 = (218300, 23993760, 10505410, 3059797140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_75_36

def baseRank_75_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_37 : buildWUTables 75 37 = (baseRank_75_37, tailRank_75_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_37
theorem groupStats_184_75_37 : statsWU 184 75 37 = (218595, 24026431, 10527387, 3063950279) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_184_75_37
theorem groupStats_245_75_37 : statsWU 245 75 37 = (308997, 43462861, 15032420, 7270807349) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_75_37
theorem groupStats_259_75_37 : statsWU 259 75 37 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_37
theorem groupStats_260_75_37 : statsWU 260 75 37 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_37
theorem groupStats_261_75_37 : statsWU 261 75 37 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_37
theorem groupStats_262_75_37 : statsWU 262 75 37 = (334191, 49862137, 16287921, 8896828109) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_75_37
theorem groupStats_263_75_37 : statsWU 263 75 37 = (335673, 50251903, 16361774, 8999336567) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_75_37

def baseRank_75_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_38 : buildWUTables 75 38 = (baseRank_75_38, tailRank_75_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_38
theorem groupStats_245_75_38 : statsWU 245 75 38 = (308997, 43462861, 15032420, 7270807349) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_75_38
theorem groupStats_259_75_38 : statsWU 259 75 38 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_38
theorem groupStats_260_75_38 : statsWU 260 75 38 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_38
theorem groupStats_261_75_38 : statsWU 261 75 38 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_38
theorem groupStats_262_75_38 : statsWU 262 75 38 = (334191, 49862137, 16287921, 8896828109) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_75_38

def baseRank_75_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_39 : buildWUTables 75 39 = (baseRank_75_39, tailRank_75_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_39
theorem groupStats_258_75_39 : statsWU 258 75 39 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_39
theorem groupStats_259_75_39 : statsWU 259 75 39 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_39
theorem groupStats_260_75_39 : statsWU 260 75 39 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_39
theorem groupStats_261_75_39 : statsWU 261 75 39 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_39
theorem groupStats_262_75_39 : statsWU 262 75 39 = (334191, 49862137, 16287921, 8896828109) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_75_39

def baseRank_75_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_40 : buildWUTables 75 40 = (baseRank_75_40, tailRank_75_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_40
theorem groupStats_258_75_40 : statsWU 258 75 40 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_40
theorem groupStats_259_75_40 : statsWU 259 75 40 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_40
theorem groupStats_260_75_40 : statsWU 260 75 40 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_40
theorem groupStats_261_75_40 : statsWU 261 75 40 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_40


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q15 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_75_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_41 : buildWUTables 75 41 = (baseRank_75_41, tailRank_75_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_41
theorem groupStats_258_75_41 : statsWU 258 75 41 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_41
theorem groupStats_259_75_41 : statsWU 259 75 41 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_41
theorem groupStats_260_75_41 : statsWU 260 75 41 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_41
theorem groupStats_261_75_41 : statsWU 261 75 41 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_41

def baseRank_75_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData418
def tailRank_75_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData134
theorem rank_eq_75_42 : buildWUTables 75 42 = (baseRank_75_42, tailRank_75_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_75_42
theorem groupStats_258_75_42 : statsWU 258 75 42 = (328263, 48317893, 15992509, 8494545137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_75_42
theorem groupStats_259_75_42 : statsWU 259 75 42 = (329745, 48701731, 16066362, 8593959179) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_75_42
theorem groupStats_260_75_42 : statsWU 260 75 42 = (331227, 49087051, 16140215, 8694142379) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_75_42
theorem groupStats_261_75_42 : statsWU 261 75 42 = (332709, 49473853, 16214068, 8795097701) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_75_42

def baseRank_76_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData419
def tailRank_76_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData114
theorem rank_eq_76_34 : buildWUTables 76 34 = (baseRank_76_34, tailRank_76_34) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_34
private theorem baseStats_76_34 : tailBase 76 34 = (57190, 3038595, 2488850, 174993875) := by decide +kernel
private theorem plateStats_76_34 : tailPlate 76 34 = (1505, 75635) := by decide +kernel
theorem groupStats_243_76_34 : statsWU 243 76 34 = (310030, 43366575, 15195530, 7201965295) :=
  statsWU_of_cached (by decide) baseStats_76_34 plateStats_76_34 (by decide +kernel)
theorem groupStats_244_76_34 : statsWU 244 76 34 = (311535, 43733795, 15271165, 7291566975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_76_34

def baseRank_76_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData420
def tailRank_76_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData121
theorem rank_eq_76_35 : buildWUTables 76 35 = (baseRank_76_35, tailRank_76_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_35
private theorem baseStats_76_35 : tailBase 76 35 = (57456, 3053610, 2508240, 175873950) := by decide +kernel
private theorem plateStats_76_35 : tailPlate 76 35 = (1512, 76146) := by decide +kernel
theorem groupStats_224_76_35 : statsWU 224 76 35 = (282744, 36846810, 13853994, 5661636750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_224_76_35
theorem groupStats_225_76_35 : statsWU 225 76 35 = (284256, 37187010, 13930140, 5738181750) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_226_76_35 : statsWU 226 76 35 = (285768, 37528722, 14006286, 5815408662) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_227_76_35 : statsWU 227 76 35 = (287280, 37871946, 14082432, 5893320510) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_232_76_35 : statsWU 232 76 35 = (294840, 39610746, 14463162, 6293259630) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
theorem groupStats_233_76_35 : statsWU 233 76 35 = (296352, 39963042, 14539308, 6375344598) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_76_35
theorem groupStats_234_76_35 : statsWU 234 76 35 = (297864, 40316850, 14615454, 6458135670) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_234_76_35
theorem groupStats_235_76_35 : statsWU 235 76 35 = (299376, 40672170, 14691600, 6541635870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_76_35
theorem groupStats_243_76_35 : statsWU 243 76 35 = (311472, 43569162, 15300768, 7235528958) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)

def baseRank_76_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData421
def tailRank_76_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData128
theorem rank_eq_76_36 : buildWUTables 76 36 = (baseRank_76_36, tailRank_76_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_36
private theorem baseStats_76_36 : tailBase 76 36 = (57646, 3064340, 2522290, 176502950) := by decide +kernel
private theorem plateStats_76_36 : tailPlate 76 36 = (1517, 76516) := by decide +kernel
theorem groupStats_242_76_36 : statsWU 242 76 36 = (310985, 43345241, 15300462, 7169926045) :=
  statsWU_of_cached (by decide) baseStats_76_36 plateStats_76_36 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q16 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_76_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData422
def tailRank_76_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData135
theorem rank_eq_76_37 : buildWUTables 76 37 = (baseRank_76_37, tailRank_76_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_37
private theorem baseStats_76_37 : tailBase 76 37 = (57760, 3070780, 2530838, 176880500) := by decide +kernel
private theorem plateStats_76_37 : tailPlate 76 37 = (1520, 76741) := by decide +kernel
theorem groupStats_242_76_37 : statsWU 242 76 37 = (311600, 43431340, 15346585, 7184133700) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)
theorem groupStats_253_76_37 : statsWU 253 76 37 = (328320, 47577900, 16190736, 8212647780) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_76_37
theorem groupStats_254_76_37 : statsWU 254 76 37 = (329840, 47963980, 16267477, 8310712100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_76_37
theorem groupStats_255_76_37 : statsWU 255 76 37 = (331360, 48351580, 16344218, 8409550100) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_76_37
theorem groupStats_256_76_37 : statsWU 256 76 37 = (332880, 48740700, 16420959, 8509164820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_76_37
theorem groupStats_257_76_37 : statsWU 257 76 37 = (334400, 49131340, 16497700, 8609559300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_76_37
theorem groupStats_258_76_37 : statsWU 258 76 37 = (335920, 49523500, 16574441, 8710736580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_76_37
theorem groupStats_289_76_37 : statsWU 289 76 37 = (383040, 62434380, 18953412, 12252087300) :=
  statsWU_of_cached (by decide) baseStats_76_37 plateStats_76_37 (by decide +kernel)

def baseRank_76_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_38 : buildWUTables 76 38 = (baseRank_76_38, tailRank_76_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_38
theorem groupStats_240_76_38 : statsWU 240 76 38 = (308763, 42725397, 15208531, 7011452565) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_240_76_38
theorem groupStats_253_76_38 : statsWU 253 76 38 = (328536, 47609328, 16207152, 8218060344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_76_38
theorem groupStats_254_76_38 : statsWU 254 76 38 = (330057, 47995662, 16283969, 8316189180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_76_38
theorem groupStats_255_76_38 : statsWU 255 76 38 = (331578, 48383517, 16360786, 8415092205) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_76_38
theorem groupStats_256_76_38 : statsWU 256 76 38 = (333099, 48772893, 16437603, 8514772461) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_76_38
theorem groupStats_257_76_38 : statsWU 257 76 38 = (334620, 49163790, 16514420, 8615232990) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_76_38

def baseRank_76_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_39 : buildWUTables 76 39 = (baseRank_76_39, tailRank_76_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_39
theorem groupStats_252_76_39 : statsWU 252 76 39 = (327015, 47224515, 16130335, 8120702655) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_76_39
theorem groupStats_253_76_39 : statsWU 253 76 39 = (328536, 47609328, 16207152, 8218060344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_76_39
theorem groupStats_254_76_39 : statsWU 254 76 39 = (330057, 47995662, 16283969, 8316189180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_76_39
theorem groupStats_255_76_39 : statsWU 255 76 39 = (331578, 48383517, 16360786, 8415092205) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_76_39
theorem groupStats_256_76_39 : statsWU 256 76 39 = (333099, 48772893, 16437603, 8514772461) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_76_39
theorem groupStats_257_76_39 : statsWU 257 76 39 = (334620, 49163790, 16514420, 8615232990) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_76_39

def baseRank_76_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_40 : buildWUTables 76 40 = (baseRank_76_40, tailRank_76_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_40
theorem groupStats_252_76_40 : statsWU 252 76 40 = (327015, 47224515, 16130335, 8120702655) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_76_40
theorem groupStats_253_76_40 : statsWU 253 76 40 = (328536, 47609328, 16207152, 8218060344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_76_40
theorem groupStats_254_76_40 : statsWU 254 76 40 = (330057, 47995662, 16283969, 8316189180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_76_40
theorem groupStats_255_76_40 : statsWU 255 76 40 = (331578, 48383517, 16360786, 8415092205) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_76_40
theorem groupStats_256_76_40 : statsWU 256 76 40 = (333099, 48772893, 16437603, 8514772461) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_76_40
theorem groupStats_267_76_40 : statsWU 267 76 40 = (349830, 53156415, 17282590, 9663422535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_76_40

def baseRank_76_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_41 : buildWUTables 76 41 = (baseRank_76_41, tailRank_76_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_41
theorem groupStats_252_76_41 : statsWU 252 76 41 = (327015, 47224515, 16130335, 8120702655) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_76_41
theorem groupStats_253_76_41 : statsWU 253 76 41 = (328536, 47609328, 16207152, 8218060344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_76_41
theorem groupStats_254_76_41 : statsWU 254 76 41 = (330057, 47995662, 16283969, 8316189180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_76_41
theorem groupStats_255_76_41 : statsWU 255 76 41 = (331578, 48383517, 16360786, 8415092205) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_76_41
theorem groupStats_256_76_41 : statsWU 256 76 41 = (333099, 48772893, 16437603, 8514772461) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_76_41
theorem groupStats_267_76_41 : statsWU 267 76 41 = (349830, 53156415, 17282590, 9663422535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_76_41


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece16

section BundlePiece17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q17 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_76_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData423
def tailRank_76_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
theorem rank_eq_76_42 : buildWUTables 76 42 = (baseRank_76_42, tailRank_76_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_76_42
theorem groupStats_252_76_42 : statsWU 252 76 42 = (327015, 47224515, 16130335, 8120702655) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_76_42
theorem groupStats_253_76_42 : statsWU 253 76 42 = (328536, 47609328, 16207152, 8218060344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_76_42
theorem groupStats_254_76_42 : statsWU 254 76 42 = (330057, 47995662, 16283969, 8316189180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_76_42
theorem groupStats_255_76_42 : statsWU 255 76 42 = (331578, 48383517, 16360786, 8415092205) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_76_42
theorem groupStats_256_76_42 : statsWU 256 76 42 = (333099, 48772893, 16437603, 8514772461) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_76_42
theorem groupStats_267_76_42 : statsWU 267 76 42 = (349830, 53156415, 17282590, 9663422535) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_76_42

def baseRank_77_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData424
def tailRank_77_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData122
theorem rank_eq_77_35 : buildWUTables 77 35 = (baseRank_77_35, tailRank_77_35) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_35
private theorem baseStats_77_35 : tailBase 77 35 = (59598, 3209262, 2632896, 187285812) := by decide +kernel
private theorem plateStats_77_35 : tailPlate 77 35 = (1548, 78918) := by decide +kernel
theorem groupStats_203_77_35 : statsWU 203 77 35 = (256194, 30732702, 12655482, 4304792436) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_77_35
theorem groupStats_224_77_35 : statsWU 224 77 35 = (288702, 37689414, 14312760, 5794720764) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_225_77_35 : statsWU 225 77 35 = (290250, 38037714, 14391678, 5873088264) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_226_77_35 : statsWU 226 77 35 = (291798, 38387562, 14470596, 5952153912) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_227_77_35 : statsWU 227 77 35 = (293346, 38738958, 14549514, 6031920804) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_228_77_35 : statsWU 228 77 35 = (294894, 39091902, 14628432, 6112392036) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_228_77_35
theorem groupStats_229_77_35 : statsWU 229 77 35 = (296442, 39446394, 14707350, 6193570704) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_229_77_35
theorem groupStats_230_77_35 : statsWU 230 77 35 = (297990, 39802434, 14786268, 6275459904) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_230_77_35
theorem groupStats_231_77_35 : statsWU 231 77 35 = (299538, 40160022, 14865186, 6358062732) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_231_77_35
theorem groupStats_232_77_35 : statsWU 232 77 35 = (301086, 40519158, 14944104, 6441382284) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_232_77_35
theorem groupStats_233_77_35 : statsWU 233 77 35 = (302634, 40879842, 15023022, 6525421656) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_233_77_35
theorem groupStats_234_77_35 : statsWU 234 77 35 = (304182, 41242074, 15101940, 6610183944) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_235_77_35 : statsWU 235 77 35 = (305730, 41605854, 15180858, 6695672244) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_235_77_35
theorem groupStats_236_77_35 : statsWU 236 77 35 = (307278, 41971182, 15259776, 6781889652) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_236_77_35
theorem groupStats_237_77_35 : statsWU 237 77 35 = (308826, 42338058, 15338694, 6868839264) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_77_35
theorem groupStats_239_77_35 : statsWU 239 77 35 = (311922, 43076454, 15496530, 7044947484) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem groupStats_241_77_35 : statsWU 241 77 35 = (315018, 43821042, 15654366, 7224021672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_77_35
theorem groupStats_242_77_35 : statsWU 242 77 35 = (316566, 44195658, 15733284, 7314678744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_77_35
theorem groupStats_252_77_35 : statsWU 252 77 35 = (332046, 48026958, 16522464, 8263053204) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)

def baseRank_77_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData425
def tailRank_77_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData129
theorem rank_eq_77_36 : buildWUTables 77 36 = (baseRank_77_36, tailRank_77_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_36
theorem groupStats_252_77_36 : statsWU 252 77 36 = (333333, 48213886, 16618328, 8295139594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_77_36
theorem groupStats_282_77_36 : statsWU 282 77 36 = (379953, 60684736, 18999278, 11634584584) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_77_36
theorem groupStats_283_77_36 : statsWU 283 77 36 = (381507, 61124518, 19078643, 11759042890) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_77_36
theorem groupStats_284_77_36 : statsWU 284 77 36 = (383061, 61565854, 19158008, 11884382314) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_77_36
theorem groupStats_285_77_36 : statsWU 285 77 36 = (384615, 62008744, 19237373, 12010605964) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_77_36
theorem groupStats_286_77_36 : statsWU 286 77 36 = (386169, 62453188, 19316738, 12137716948) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_77_36
theorem groupStats_291_77_36 : statsWU 291 77 36 = (393939, 64698718, 19713563, 12786690658) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_77_36

def baseRank_77_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData426
def tailRank_77_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData136
theorem rank_eq_77_37 : buildWUTables 77 37 = (baseRank_77_37, tailRank_77_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_37
private theorem baseStats_77_37 : tailBase 77 37 = (59983, 3231292, 2661710, 188594342) := by decide +kernel
private theorem plateStats_77_37 : tailPlate 77 37 = (1558, 79667) := by decide +kernel
theorem groupStats_242_77_37 : statsWU 242 77 37 = (318611, 44482458, 15886432, 7362029864) :=
  statsWU_of_cached (by decide) baseStats_77_37 plateStats_77_37 (by decide +kernel)
theorem groupStats_282_77_37 : statsWU 282 77 37 = (380931, 60841458, 19073112, 11664571504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_77_37
theorem groupStats_283_77_37 : statsWU 283 77 37 = (382489, 61282372, 19152779, 11789350166) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_77_37
theorem groupStats_284_77_37 : statsWU 284 77 37 = (384047, 61724844, 19232446, 11915012214) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_77_37
theorem groupStats_289_77_37 : statsWU 289 77 37 = (391837, 63960574, 19630781, 12556682304) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_77_37
theorem groupStats_290_77_37 : statsWU 290 77 37 = (393395, 64412394, 19710448, 12687710104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_77_37

def baseRank_77_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_38 : buildWUTables 77 38 = (baseRank_77_38, tailRank_77_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_38
theorem groupStats_247_77_38 : statsWU 247 77 38 = (326820, 46450820, 16316820, 7839710840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_77_38
theorem groupStats_248_77_38 : statsWU 248 77 38 = (328380, 46837700, 16396640, 7935657080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_77_38
theorem groupStats_249_77_38 : statsWU 249 77 38 = (329940, 47226140, 16476460, 8032378640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_77_38
theorem groupStats_250_77_38 : statsWU 250 77 38 = (331500, 47616140, 16556280, 8129878640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_77_38
theorem groupStats_251_77_38 : statsWU 251 77 38 = (333060, 48007700, 16636100, 8228160200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_77_38
theorem groupStats_252_77_38 : statsWU 252 77 38 = (334620, 48400820, 16715920, 8327226440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_77_38
theorem groupStats_253_77_38 : statsWU 253 77 38 = (336180, 48795500, 16795740, 8427080480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_77_38
theorem groupStats_259_77_38 : statsWU 259 77 38 = (345540, 51196340, 17274660, 9042923240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_77_38
theorem groupStats_260_77_38 : statsWU 260 77 38 = (347100, 51601940, 17354480, 9148379240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_77_38
theorem groupStats_261_77_38 : statsWU 261 77 38 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_38
theorem groupStats_262_77_38 : statsWU 262 77 38 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_38
theorem groupStats_263_77_38 : statsWU 263 77 38 = (351780, 52828100, 17593940, 9469636280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_77_38
theorem groupStats_269_77_38 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_77_38
theorem groupStats_276_77_38 : statsWU 276 77 38 = (372060, 58303700, 18631600, 10948332200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_77_38
theorem groupStats_281_77_38 : statsWU 281 77 38 = (379860, 60479900, 19030700, 11555507600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_77_38
theorem groupStats_282_77_38 : statsWU 282 77 38 = (381420, 60919820, 19110520, 11679565040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_77_38
theorem groupStats_283_77_38 : statsWU 283 77 38 = (382980, 61361300, 19190340, 11804503880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_77_38
theorem groupStats_284_77_38 : statsWU 284 77 38 = (384540, 61804340, 19270160, 11930327240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_77_38
theorem groupStats_287_77_38 : statsWU 287 77 38 = (389220, 63142820, 19509620, 12313135640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_77_38
theorem groupStats_288_77_38 : statsWU 288 77 38 = (390780, 63592100, 19589440, 12442528280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_77_38
theorem groupStats_289_77_38 : statsWU 289 77 38 = (392340, 64042940, 19669260, 12572821040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_77_38


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece17

section BundlePiece18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q18 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_77_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_39 : buildWUTables 77 39 = (baseRank_77_39, tailRank_77_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_39
theorem groupStats_247_77_39 : statsWU 247 77 39 = (326820, 46450820, 16316820, 7839710840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_77_39
theorem groupStats_248_77_39 : statsWU 248 77 39 = (328380, 46837700, 16396640, 7935657080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_77_39
theorem groupStats_249_77_39 : statsWU 249 77 39 = (329940, 47226140, 16476460, 8032378640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_77_39
theorem groupStats_250_77_39 : statsWU 250 77 39 = (331500, 47616140, 16556280, 8129878640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_77_39
theorem groupStats_251_77_39 : statsWU 251 77 39 = (333060, 48007700, 16636100, 8228160200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_77_39
theorem groupStats_252_77_39 : statsWU 252 77 39 = (334620, 48400820, 16715920, 8327226440) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_77_39
theorem groupStats_257_77_39 : statsWU 257 77 39 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_39
theorem groupStats_258_77_39 : statsWU 258 77 39 = (343980, 50792300, 17194840, 8938276880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_77_39
theorem groupStats_259_77_39 : statsWU 259 77 39 = (345540, 51196340, 17274660, 9042923240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_77_39
theorem groupStats_260_77_39 : statsWU 260 77 39 = (347100, 51601940, 17354480, 9148379240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_77_39
theorem groupStats_261_77_39 : statsWU 261 77 39 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_39
theorem groupStats_262_77_39 : statsWU 262 77 39 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_39
theorem groupStats_281_77_39 : statsWU 281 77 39 = (379860, 60479900, 19030700, 11555507600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_77_39
theorem groupStats_282_77_39 : statsWU 282 77 39 = (381420, 60919820, 19110520, 11679565040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_77_39
theorem groupStats_283_77_39 : statsWU 283 77 39 = (382980, 61361300, 19190340, 11804503880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_77_39
theorem groupStats_287_77_39 : statsWU 287 77 39 = (389220, 63142820, 19509620, 12313135640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_77_39
theorem groupStats_288_77_39 : statsWU 288 77 39 = (390780, 63592100, 19589440, 12442528280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_77_39

def baseRank_77_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_40 : buildWUTables 77 40 = (baseRank_77_40, tailRank_77_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_40
theorem groupStats_247_77_40 : statsWU 247 77 40 = (326820, 46450820, 16316820, 7839710840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_77_40
theorem groupStats_248_77_40 : statsWU 248 77 40 = (328380, 46837700, 16396640, 7935657080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_77_40
theorem groupStats_249_77_40 : statsWU 249 77 40 = (329940, 47226140, 16476460, 8032378640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_77_40
theorem groupStats_250_77_40 : statsWU 250 77 40 = (331500, 47616140, 16556280, 8129878640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_77_40
theorem groupStats_251_77_40 : statsWU 251 77 40 = (333060, 48007700, 16636100, 8228160200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_77_40
theorem groupStats_256_77_40 : statsWU 256 77 40 = (340860, 49988900, 17035200, 8731400600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_77_40
theorem groupStats_257_77_40 : statsWU 257 77 40 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_40
theorem groupStats_258_77_40 : statsWU 258 77 40 = (343980, 50792300, 17194840, 8938276880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_77_40
theorem groupStats_259_77_40 : statsWU 259 77 40 = (345540, 51196340, 17274660, 9042923240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_77_40
theorem groupStats_260_77_40 : statsWU 260 77 40 = (347100, 51601940, 17354480, 9148379240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_77_40
theorem groupStats_261_77_40 : statsWU 261 77 40 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_40
theorem groupStats_262_77_40 : statsWU 262 77 40 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_40
theorem groupStats_275_77_40 : statsWU 275 77 40 = (370500, 57873140, 18551780, 10829497640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_77_40
theorem groupStats_281_77_40 : statsWU 281 77 40 = (379860, 60479900, 19030700, 11555507600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_77_40
theorem groupStats_282_77_40 : statsWU 282 77 40 = (381420, 60919820, 19110520, 11679565040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_77_40
theorem groupStats_283_77_40 : statsWU 283 77 40 = (382980, 61361300, 19190340, 11804503880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_77_40
theorem groupStats_287_77_40 : statsWU 287 77 40 = (389220, 63142820, 19509620, 12313135640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_77_40

def baseRank_77_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_41 : buildWUTables 77 41 = (baseRank_77_41, tailRank_77_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_41
theorem groupStats_246_77_41 : statsWU 246 77 41 = (325260, 46065500, 16237000, 7744536800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_77_41
theorem groupStats_247_77_41 : statsWU 247 77 41 = (326820, 46450820, 16316820, 7839710840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_77_41
theorem groupStats_248_77_41 : statsWU 248 77 41 = (328380, 46837700, 16396640, 7935657080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_77_41
theorem groupStats_249_77_41 : statsWU 249 77 41 = (329940, 47226140, 16476460, 8032378640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_77_41
theorem groupStats_250_77_41 : statsWU 250 77 41 = (331500, 47616140, 16556280, 8129878640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_77_41
theorem groupStats_251_77_41 : statsWU 251 77 41 = (333060, 48007700, 16636100, 8228160200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_77_41
theorem groupStats_256_77_41 : statsWU 256 77 41 = (340860, 49988900, 17035200, 8731400600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_77_41
theorem groupStats_257_77_41 : statsWU 257 77 41 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_41
theorem groupStats_258_77_41 : statsWU 258 77 41 = (343980, 50792300, 17194840, 8938276880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_77_41
theorem groupStats_259_77_41 : statsWU 259 77 41 = (345540, 51196340, 17274660, 9042923240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_77_41
theorem groupStats_260_77_41 : statsWU 260 77 41 = (347100, 51601940, 17354480, 9148379240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_77_41
theorem groupStats_261_77_41 : statsWU 261 77 41 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_41
theorem groupStats_262_77_41 : statsWU 262 77 41 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_41
theorem groupStats_275_77_41 : statsWU 275 77 41 = (370500, 57873140, 18551780, 10829497640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_77_41
theorem groupStats_281_77_41 : statsWU 281 77 41 = (379860, 60479900, 19030700, 11555507600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_77_41
theorem groupStats_282_77_41 : statsWU 282 77 41 = (381420, 60919820, 19110520, 11679565040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_77_41
theorem groupStats_283_77_41 : statsWU 283 77 41 = (382980, 61361300, 19190340, 11804503880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_77_41

def baseRank_77_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData427
def tailRank_77_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
theorem rank_eq_77_42 : buildWUTables 77 42 = (baseRank_77_42, tailRank_77_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_77_42
theorem groupStats_246_77_42 : statsWU 246 77 42 = (325260, 46065500, 16237000, 7744536800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_77_42
theorem groupStats_247_77_42 : statsWU 247 77 42 = (326820, 46450820, 16316820, 7839710840) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_77_42
theorem groupStats_248_77_42 : statsWU 248 77 42 = (328380, 46837700, 16396640, 7935657080) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_77_42
theorem groupStats_249_77_42 : statsWU 249 77 42 = (329940, 47226140, 16476460, 8032378640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_77_42
theorem groupStats_250_77_42 : statsWU 250 77 42 = (331500, 47616140, 16556280, 8129878640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_77_42
theorem groupStats_251_77_42 : statsWU 251 77 42 = (333060, 48007700, 16636100, 8228160200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_77_42
theorem groupStats_256_77_42 : statsWU 256 77 42 = (340860, 49988900, 17035200, 8731400600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_77_42
theorem groupStats_257_77_42 : statsWU 257 77 42 = (342420, 50389820, 17115020, 8834437040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_77_42
theorem groupStats_258_77_42 : statsWU 258 77 42 = (343980, 50792300, 17194840, 8938276880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_77_42
theorem groupStats_259_77_42 : statsWU 259 77 42 = (345540, 51196340, 17274660, 9042923240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_77_42
theorem groupStats_260_77_42 : statsWU 260 77 42 = (347100, 51601940, 17354480, 9148379240) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_77_42
theorem groupStats_261_77_42 : statsWU 261 77 42 = (348660, 52009100, 17434300, 9254648000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_77_42
theorem groupStats_262_77_42 : statsWU 262 77 42 = (350220, 52417820, 17514120, 9361732640) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_77_42
theorem groupStats_281_77_42 : statsWU 281 77 42 = (379860, 60479900, 19030700, 11555507600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_77_42
theorem groupStats_282_77_42 : statsWU 282 77 42 = (381420, 60919820, 19110520, 11679565040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_77_42
theorem groupStats_283_77_42 : statsWU 283 77 42 = (382980, 61361300, 19190340, 11804503880) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_77_42

def baseRank_78_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData429
def tailRank_78_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData130
theorem rank_eq_78_36 : buildWUTables 78 36 = (baseRank_78_36, tailRank_78_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_36
private theorem baseStats_78_36 : tailBase 78 36 = (62049, 3385648, 2781401, 200176438) := by decide +kernel
private theorem plateStats_78_36 : tailPlate 78 36 = (1591, 82251) := by decide +kernel
theorem groupStats_203_78_36 : statsWU 203 78 36 = (262515, 31551121, 13145027, 4422625207) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_78_36
theorem groupStats_205_78_36 : statsWU 205 78 36 = (265697, 32201840, 13309529, 4555698038) :=
  statsWU_of_cached (by decide) baseStats_78_36 plateStats_78_36 (by decide +kernel)
theorem groupStats_278_78_36 : statsWU 278 78 36 = (381840, 60308446, 19313852, 11409064182) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_36
theorem groupStats_279_78_36 : statsWU 279 78 36 = (383431, 60752335, 19396103, 11532909213) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_36
theorem groupStats_280_78_36 : statsWU 280 78 36 = (385022, 61197815, 19478354, 11657643613) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_78_36
theorem groupStats_281_78_36 : statsWU 281 78 36 = (386613, 61644886, 19560605, 11783270564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_78_36
theorem groupStats_282_78_36 : statsWU 282 78 36 = (388204, 62093548, 19642856, 11909793248) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_78_36
theorem groupStats_283_78_36 : statsWU 283 78 36 = (389795, 62543801, 19725107, 12037214847) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_78_36
theorem groupStats_284_78_36 : statsWU 284 78 36 = (391386, 62995645, 19807358, 12165538543) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_78_36
theorem groupStats_285_78_36 : statsWU 285 78 36 = (392977, 63449080, 19889609, 12294767518) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_78_36
theorem groupStats_286_78_36 : statsWU 286 78 36 = (394568, 63904106, 19971860, 12424904954) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_78_36
theorem groupStats_287_78_36 : statsWU 287 78 36 = (396159, 64360723, 20054111, 12555954033) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_78_36
theorem groupStats_288_78_36 : statsWU 288 78 36 = (397750, 64818931, 20136362, 12687917937) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_78_36
theorem groupStats_289_78_36 : statsWU 289 78 36 = (399341, 65278730, 20218613, 12820799848) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_78_36


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece18

section BundlePiece19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q19 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_78_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData430
def tailRank_78_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData137
theorem rank_eq_78_37 : buildWUTables 78 37 = (baseRank_78_37, tailRank_78_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_37
private theorem baseStats_78_37 : tailBase 78 37 = (62244, 3396953, 2796211, 200856733) := by decide +kernel
private theorem plateStats_78_37 : tailPlate 78 37 = (1596, 82631) := by decide +kernel
theorem groupStats_203_78_37 : statsWU 203 78 37 = (263340, 31650941, 13207717, 4436575297) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_203_78_37
theorem groupStats_204_78_37 : statsWU 204 78 37 = (264936, 31976525, 13290348, 4502994433) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_204_78_37
theorem groupStats_205_78_37 : statsWU 205 78 37 = (266532, 32303705, 13372979, 4570066333) :=
  statsWU_of_cached (by decide) baseStats_78_37 plateStats_78_37 (by decide +kernel)
theorem groupStats_277_78_37 : statsWU 277 78 37 = (381444, 60054953, 19322411, 11321625133) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_37
theorem groupStats_278_78_37 : statsWU 278 78 37 = (383040, 60498641, 19405042, 11444970397) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_37
theorem groupStats_279_78_37 : statsWU 279 78 37 = (384636, 60943925, 19487673, 11569204633) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_37
theorem groupStats_280_78_37 : statsWU 280 78 37 = (386232, 61390805, 19570304, 11694331033) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_78_37
theorem groupStats_281_78_37 : statsWU 281 78 37 = (387828, 61839281, 19652935, 11820352789) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_78_37
theorem groupStats_282_78_37 : statsWU 282 78 37 = (389424, 62289353, 19735566, 11947273093) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_78_37
theorem groupStats_283_78_37 : statsWU 283 78 37 = (391020, 62741021, 19818197, 12075095137) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_78_37
theorem groupStats_284_78_37 : statsWU 284 78 37 = (392616, 63194285, 19900828, 12203822113) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_78_37
theorem groupStats_285_78_37 : statsWU 285 78 37 = (394212, 63649145, 19983459, 12333457213) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_78_37
theorem groupStats_286_78_37 : statsWU 286 78 37 = (395808, 64105601, 20066090, 12464003629) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_78_37
theorem groupStats_287_78_37 : statsWU 287 78 37 = (397404, 64563653, 20148721, 12595464553) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_78_37
theorem groupStats_288_78_37 : statsWU 288 78 37 = (399000, 65023301, 20231352, 12727843177) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_78_37

def baseRank_78_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData431
def tailRank_78_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData145
theorem rank_eq_78_38 : buildWUTables 78 38 = (baseRank_78_38, tailRank_78_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_38
theorem groupStats_204_78_38 : statsWU 204 78 38 = (265434, 32037031, 13328692, 4511489489) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_204_78_38
theorem groupStats_244_78_38 : statsWU 244 78 38 = (329394, 46396051, 16643172, 7743612149) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_78_38
theorem groupStats_245_78_38 : statsWU 245 78 38 = (330993, 46787806, 16726034, 7839592124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_78_38
theorem groupStats_246_78_38 : statsWU 246 78 38 = (332592, 47181160, 16808896, 7936357208) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_78_38
theorem groupStats_247_78_38 : statsWU 247 78 38 = (334191, 47576113, 16891758, 8033910599) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_78_38
theorem groupStats_248_78_38 : statsWU 248 78 38 = (335790, 47972665, 16974620, 8132255495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_78_38
theorem groupStats_250_78_38 : statsWU 250 78 38 = (338988, 48770566, 17140344, 8331332594) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_78_38
theorem groupStats_251_78_38 : statsWU 251 78 38 = (340587, 49171915, 17223206, 8432071193) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_78_38
theorem groupStats_252_78_38 : statsWU 252 78 38 = (342186, 49574863, 17306068, 8533614089) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_78_38
theorem groupStats_253_78_38 : statsWU 253 78 38 = (343785, 49979410, 17388930, 8635964480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_78_38
theorem groupStats_254_78_38 : statsWU 254 78 38 = (345384, 50385556, 17471792, 8739125564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_78_38
theorem groupStats_255_78_38 : statsWU 255 78 38 = (346983, 50793301, 17554654, 8843100539) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_78_38
theorem groupStats_256_78_38 : statsWU 256 78 38 = (348582, 51202645, 17637516, 8947892603) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_78_38
theorem groupStats_257_78_38 : statsWU 257 78 38 = (350181, 51613588, 17720378, 9053504954) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_78_38
theorem groupStats_258_78_38 : statsWU 258 78 38 = (351780, 52026130, 17803240, 9159940790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_78_38
theorem groupStats_270_78_38 : statsWU 270 78 38 = (370968, 57101356, 18797584, 10502566724) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_38
theorem groupStats_271_78_38 : statsWU 271 78 38 = (372567, 57534685, 18880446, 10619998883) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_78_38
theorem groupStats_272_78_38 : statsWU 272 78 38 = (374166, 57969613, 18963308, 10738299299) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_78_38
theorem groupStats_276_78_38 : statsWU 276 78 38 = (380562, 59725315, 19294756, 11220247493) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_38
theorem groupStats_277_78_38 : statsWU 277 78 38 = (382161, 60168238, 19377618, 11342937164) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_38
theorem groupStats_278_78_38 : statsWU 278 78 38 = (383760, 60612760, 19460480, 11466514280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_38
theorem groupStats_279_78_38 : statsWU 279 78 38 = (385359, 61058881, 19543342, 11590982039) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_38
theorem groupStats_280_78_38 : statsWU 280 78 38 = (386958, 61506601, 19626204, 11716343639) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_78_38
theorem groupStats_281_78_38 : statsWU 281 78 38 = (388557, 61955920, 19709066, 11842602278) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_78_38
theorem groupStats_282_78_38 : statsWU 282 78 38 = (390156, 62406838, 19791928, 11969761154) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_78_38
theorem groupStats_283_78_38 : statsWU 283 78 38 = (391755, 62859355, 19874790, 12097823465) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_78_38
theorem groupStats_284_78_38 : statsWU 284 78 38 = (393354, 63313471, 19957652, 12226792409) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_78_38
theorem groupStats_285_78_38 : statsWU 285 78 38 = (394953, 63769186, 20040514, 12356671184) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_78_38
theorem groupStats_286_78_38 : statsWU 286 78 38 = (396552, 64226500, 20123376, 12487462988) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_78_38
theorem groupStats_287_78_38 : statsWU 287 78 38 = (398151, 64685413, 20206238, 12619171019) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_78_38
theorem groupStats_288_78_38 : statsWU 288 78 38 = (399750, 65145925, 20289100, 12751798475) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_78_38

def baseRank_78_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_39 : buildWUTables 78 39 = (baseRank_78_39, tailRank_78_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_39
theorem groupStats_204_78_39 : statsWU 204 78 39 = (265600, 32057200, 13341640, 4514321200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_204_78_39
theorem groupStats_243_78_39 : statsWU 243 78 39 = (328000, 46034800, 16576300, 7653207600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_78_39
theorem groupStats_244_78_39 : statsWU 244 78 39 = (329600, 46425200, 16659240, 7748465200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_78_39
theorem groupStats_245_78_39 : statsWU 245 78 39 = (331200, 46817200, 16742180, 7844505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_78_39
theorem groupStats_246_78_39 : statsWU 246 78 39 = (332800, 47210800, 16825120, 7941330800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_78_39
theorem groupStats_247_78_39 : statsWU 247 78 39 = (334400, 47606000, 16908060, 8038945200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_78_39
theorem groupStats_249_78_39 : statsWU 249 78 39 = (337600, 48401200, 17073940, 8236553200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_78_39
theorem groupStats_250_78_39 : statsWU 250 78 39 = (339200, 48801200, 17156880, 8336553200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_78_39
theorem groupStats_251_78_39 : statsWU 251 78 39 = (340800, 49202800, 17239820, 8437354800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_78_39
theorem groupStats_252_78_39 : statsWU 252 78 39 = (342400, 49606000, 17322760, 8538961200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_78_39
theorem groupStats_253_78_39 : statsWU 253 78 39 = (344000, 50010800, 17405700, 8641375600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_78_39
theorem groupStats_254_78_39 : statsWU 254 78 39 = (345600, 50417200, 17488640, 8744601200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_78_39
theorem groupStats_255_78_39 : statsWU 255 78 39 = (347200, 50825200, 17571580, 8848641200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_78_39
theorem groupStats_256_78_39 : statsWU 256 78 39 = (348800, 51234800, 17654520, 8953498800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_78_39
theorem groupStats_257_78_39 : statsWU 257 78 39 = (350400, 51646000, 17737460, 9059177200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_78_39
theorem groupStats_258_78_39 : statsWU 258 78 39 = (352000, 52058800, 17820400, 9165679600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_78_39
theorem groupStats_269_78_39 : statsWU 269 78 39 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_39
theorem groupStats_270_78_39 : statsWU 270 78 39 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_39
theorem groupStats_271_78_39 : statsWU 271 78 39 = (372800, 57570800, 18898620, 10626650800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_78_39
theorem groupStats_276_78_39 : statsWU 276 78 39 = (380800, 59762800, 19313320, 11227274800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_39
theorem groupStats_277_78_39 : statsWU 277 78 39 = (382400, 60206000, 19396260, 11350041200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_39
theorem groupStats_278_78_39 : statsWU 278 78 39 = (384000, 60650800, 19479200, 11473695600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_39
theorem groupStats_279_78_39 : statsWU 279 78 39 = (385600, 61097200, 19562140, 11598241200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_39
theorem groupStats_280_78_39 : statsWU 280 78 39 = (387200, 61545200, 19645080, 11723681200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_78_39
theorem groupStats_281_78_39 : statsWU 281 78 39 = (388800, 61994800, 19728020, 11850018800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_78_39
theorem groupStats_282_78_39 : statsWU 282 78 39 = (390400, 62446000, 19810960, 11977257200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_78_39
theorem groupStats_283_78_39 : statsWU 283 78 39 = (392000, 62898800, 19893900, 12105399600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_78_39
theorem groupStats_284_78_39 : statsWU 284 78 39 = (393600, 63353200, 19976840, 12234449200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_78_39
theorem groupStats_285_78_39 : statsWU 285 78 39 = (395200, 63809200, 20059780, 12364409200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_78_39
theorem groupStats_286_78_39 : statsWU 286 78 39 = (396800, 64266800, 20142720, 12495282800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_78_39
theorem groupStats_287_78_39 : statsWU 287 78 39 = (398400, 64726000, 20225660, 12627073200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_78_39

def baseRank_78_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_40 : buildWUTables 78 40 = (baseRank_78_40, tailRank_78_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_40
theorem groupStats_243_78_40 : statsWU 243 78 40 = (328000, 46034800, 16576300, 7653207600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_78_40
theorem groupStats_244_78_40 : statsWU 244 78 40 = (329600, 46425200, 16659240, 7748465200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_78_40
theorem groupStats_245_78_40 : statsWU 245 78 40 = (331200, 46817200, 16742180, 7844505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_78_40
theorem groupStats_246_78_40 : statsWU 246 78 40 = (332800, 47210800, 16825120, 7941330800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_78_40
theorem groupStats_247_78_40 : statsWU 247 78 40 = (334400, 47606000, 16908060, 8038945200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_78_40
theorem groupStats_250_78_40 : statsWU 250 78 40 = (339200, 48801200, 17156880, 8336553200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_78_40
theorem groupStats_251_78_40 : statsWU 251 78 40 = (340800, 49202800, 17239820, 8437354800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_78_40
theorem groupStats_252_78_40 : statsWU 252 78 40 = (342400, 49606000, 17322760, 8538961200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_78_40
theorem groupStats_253_78_40 : statsWU 253 78 40 = (344000, 50010800, 17405700, 8641375600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_78_40
theorem groupStats_254_78_40 : statsWU 254 78 40 = (345600, 50417200, 17488640, 8744601200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_78_40
theorem groupStats_255_78_40 : statsWU 255 78 40 = (347200, 50825200, 17571580, 8848641200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_78_40
theorem groupStats_256_78_40 : statsWU 256 78 40 = (348800, 51234800, 17654520, 8953498800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_78_40
theorem groupStats_257_78_40 : statsWU 257 78 40 = (350400, 51646000, 17737460, 9059177200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_78_40
theorem groupStats_268_78_40 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_78_40
theorem groupStats_269_78_40 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_40
theorem groupStats_270_78_40 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_40
theorem groupStats_276_78_40 : statsWU 276 78 40 = (380800, 59762800, 19313320, 11227274800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_40
theorem groupStats_277_78_40 : statsWU 277 78 40 = (382400, 60206000, 19396260, 11350041200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_40
theorem groupStats_278_78_40 : statsWU 278 78 40 = (384000, 60650800, 19479200, 11473695600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_40
theorem groupStats_279_78_40 : statsWU 279 78 40 = (385600, 61097200, 19562140, 11598241200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_40
theorem groupStats_280_78_40 : statsWU 280 78 40 = (387200, 61545200, 19645080, 11723681200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_78_40
theorem groupStats_281_78_40 : statsWU 281 78 40 = (388800, 61994800, 19728020, 11850018800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_78_40
theorem groupStats_282_78_40 : statsWU 282 78 40 = (390400, 62446000, 19810960, 11977257200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_78_40
theorem groupStats_283_78_40 : statsWU 283 78 40 = (392000, 62898800, 19893900, 12105399600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_78_40
theorem groupStats_284_78_40 : statsWU 284 78 40 = (393600, 63353200, 19976840, 12234449200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_78_40
theorem groupStats_285_78_40 : statsWU 285 78 40 = (395200, 63809200, 20059780, 12364409200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_78_40
theorem groupStats_286_78_40 : statsWU 286 78 40 = (396800, 64266800, 20142720, 12495282800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_78_40
theorem groupStats_287_78_40 : statsWU 287 78 40 = (398400, 64726000, 20225660, 12627073200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_78_40

def baseRank_78_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_41 : buildWUTables 78 41 = (baseRank_78_41, tailRank_78_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_41
theorem groupStats_243_78_41 : statsWU 243 78 41 = (328000, 46034800, 16576300, 7653207600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_78_41
theorem groupStats_244_78_41 : statsWU 244 78 41 = (329600, 46425200, 16659240, 7748465200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_78_41
theorem groupStats_245_78_41 : statsWU 245 78 41 = (331200, 46817200, 16742180, 7844505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_78_41
theorem groupStats_246_78_41 : statsWU 246 78 41 = (332800, 47210800, 16825120, 7941330800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_78_41
theorem groupStats_247_78_41 : statsWU 247 78 41 = (334400, 47606000, 16908060, 8038945200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_78_41
theorem groupStats_251_78_41 : statsWU 251 78 41 = (340800, 49202800, 17239820, 8437354800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_78_41
theorem groupStats_252_78_41 : statsWU 252 78 41 = (342400, 49606000, 17322760, 8538961200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_78_41
theorem groupStats_253_78_41 : statsWU 253 78 41 = (344000, 50010800, 17405700, 8641375600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_78_41
theorem groupStats_254_78_41 : statsWU 254 78 41 = (345600, 50417200, 17488640, 8744601200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_78_41
theorem groupStats_255_78_41 : statsWU 255 78 41 = (347200, 50825200, 17571580, 8848641200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_78_41
theorem groupStats_256_78_41 : statsWU 256 78 41 = (348800, 51234800, 17654520, 8953498800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_78_41
theorem groupStats_257_78_41 : statsWU 257 78 41 = (350400, 51646000, 17737460, 9059177200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_78_41
theorem groupStats_268_78_41 : statsWU 268 78 41 = (368000, 56274800, 18649800, 10276727600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_78_41
theorem groupStats_269_78_41 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_41
theorem groupStats_270_78_41 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_41
theorem groupStats_276_78_41 : statsWU 276 78 41 = (380800, 59762800, 19313320, 11227274800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_41
theorem groupStats_277_78_41 : statsWU 277 78 41 = (382400, 60206000, 19396260, 11350041200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_41
theorem groupStats_278_78_41 : statsWU 278 78 41 = (384000, 60650800, 19479200, 11473695600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_41
theorem groupStats_279_78_41 : statsWU 279 78 41 = (385600, 61097200, 19562140, 11598241200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_41
theorem groupStats_280_78_41 : statsWU 280 78 41 = (387200, 61545200, 19645080, 11723681200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_78_41
theorem groupStats_281_78_41 : statsWU 281 78 41 = (388800, 61994800, 19728020, 11850018800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_78_41
theorem groupStats_282_78_41 : statsWU 282 78 41 = (390400, 62446000, 19810960, 11977257200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_78_41
theorem groupStats_283_78_41 : statsWU 283 78 41 = (392000, 62898800, 19893900, 12105399600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_78_41
theorem groupStats_284_78_41 : statsWU 284 78 41 = (393600, 63353200, 19976840, 12234449200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_78_41
theorem groupStats_285_78_41 : statsWU 285 78 41 = (395200, 63809200, 20059780, 12364409200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_78_41
theorem groupStats_286_78_41 : statsWU 286 78 41 = (396800, 64266800, 20142720, 12495282800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_78_41
theorem groupStats_287_78_41 : statsWU 287 78 41 = (398400, 64726000, 20225660, 12627073200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_78_41


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece19

section BundlePiece20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q20 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_78_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_42 : buildWUTables 78 42 = (baseRank_78_42, tailRank_78_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_78_42
theorem groupStats_243_78_42 : statsWU 243 78 42 = (328000, 46034800, 16576300, 7653207600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_78_42
theorem groupStats_244_78_42 : statsWU 244 78 42 = (329600, 46425200, 16659240, 7748465200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_78_42
theorem groupStats_245_78_42 : statsWU 245 78 42 = (331200, 46817200, 16742180, 7844505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_78_42
theorem groupStats_246_78_42 : statsWU 246 78 42 = (332800, 47210800, 16825120, 7941330800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_78_42
theorem groupStats_247_78_42 : statsWU 247 78 42 = (334400, 47606000, 16908060, 8038945200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_78_42
theorem groupStats_251_78_42 : statsWU 251 78 42 = (340800, 49202800, 17239820, 8437354800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_78_42
theorem groupStats_252_78_42 : statsWU 252 78 42 = (342400, 49606000, 17322760, 8538961200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_78_42
theorem groupStats_253_78_42 : statsWU 253 78 42 = (344000, 50010800, 17405700, 8641375600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_78_42
theorem groupStats_254_78_42 : statsWU 254 78 42 = (345600, 50417200, 17488640, 8744601200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_254_78_42
theorem groupStats_255_78_42 : statsWU 255 78 42 = (347200, 50825200, 17571580, 8848641200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_78_42
theorem groupStats_256_78_42 : statsWU 256 78 42 = (348800, 51234800, 17654520, 8953498800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_78_42
theorem groupStats_257_78_42 : statsWU 257 78 42 = (350400, 51646000, 17737460, 9059177200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_78_42
theorem groupStats_268_78_42 : statsWU 268 78 42 = (368000, 56274800, 18649800, 10276727600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_78_42
theorem groupStats_269_78_42 : statsWU 269 78 42 = (369600, 56705200, 18732740, 10392505200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_78_42
theorem groupStats_270_78_42 : statsWU 270 78 42 = (371200, 57137200, 18815680, 10509145200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_78_42
theorem groupStats_276_78_42 : statsWU 276 78 42 = (380800, 59762800, 19313320, 11227274800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_78_42
theorem groupStats_277_78_42 : statsWU 277 78 42 = (382400, 60206000, 19396260, 11350041200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_78_42
theorem groupStats_278_78_42 : statsWU 278 78 42 = (384000, 60650800, 19479200, 11473695600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_78_42
theorem groupStats_279_78_42 : statsWU 279 78 42 = (385600, 61097200, 19562140, 11598241200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_78_42
theorem groupStats_280_78_42 : statsWU 280 78 42 = (387200, 61545200, 19645080, 11723681200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_78_42
theorem groupStats_281_78_42 : statsWU 281 78 42 = (388800, 61994800, 19728020, 11850018800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_78_42
theorem groupStats_282_78_42 : statsWU 282 78 42 = (390400, 62446000, 19810960, 11977257200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_78_42
theorem groupStats_283_78_42 : statsWU 283 78 42 = (392000, 62898800, 19893900, 12105399600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_78_42
theorem groupStats_284_78_42 : statsWU 284 78 42 = (393600, 63353200, 19976840, 12234449200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_78_42
theorem groupStats_285_78_42 : statsWU 285 78 42 = (395200, 63809200, 20059780, 12364409200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_285_78_42
theorem groupStats_286_78_42 : statsWU 286 78 42 = (396800, 64266800, 20142720, 12495282800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_78_42

def baseRank_79_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData433
def tailRank_79_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData131
theorem rank_eq_79_36 : buildWUTables 79 36 = (baseRank_79_36, tailRank_79_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_36
theorem groupStats_273_79_36 : statsWU 273 79 36 = (381766, 59426884, 19525196, 11052401646) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_36
theorem groupStats_274_79_36 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_36
theorem groupStats_275_79_36 : statsWU 275 79 36 = (385022, 60320656, 19695544, 11297742874) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_36
theorem groupStats_276_79_36 : statsWU 276 79 36 = (386650, 60769984, 19780718, 11421757402) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_36
theorem groupStats_277_79_36 : statsWU 277 79 36 = (388278, 61220940, 19865892, 11546672214) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_36
theorem groupStats_278_79_36 : statsWU 278 79 36 = (389906, 61673524, 19951066, 11672490566) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_36
theorem groupStats_279_79_36 : statsWU 279 79 36 = (391534, 62127736, 20036240, 11799215714) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_36
theorem groupStats_280_79_36 : statsWU 280 79 36 = (393162, 62583576, 20121414, 11926850914) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_36
theorem groupStats_281_79_36 : statsWU 281 79 36 = (394790, 63041044, 20206588, 12055399422) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_79_36
theorem groupStats_282_79_36 : statsWU 282 79 36 = (396418, 63500140, 20291762, 12184864494) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_79_36

def baseRank_79_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData434
def tailRank_79_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData138
theorem rank_eq_79_37 : buildWUTables 79 37 = (baseRank_79_37, tailRank_79_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_37
theorem groupStats_206_79_37 : statsWU 206 79 37 = (273695, 33371999, 13895403, 4746321467) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_206_79_37
theorem groupStats_272_79_37 : statsWU 272 79 37 = (381539, 59200637, 19547181, 10971418653) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_79_37
theorem groupStats_273_79_37 : statsWU 273 79 37 = (383173, 59646719, 19632814, 11093199039) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_37
theorem groupStats_274_79_37 : statsWU 274 79 37 = (384807, 60094435, 19718447, 11215873223) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_37
theorem groupStats_275_79_37 : statsWU 275 79 37 = (386441, 60543785, 19804080, 11339444473) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_37
theorem groupStats_276_79_37 : statsWU 276 79 37 = (388075, 60994769, 19889713, 11463916057) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_37
theorem groupStats_277_79_37 : statsWU 277 79 37 = (389709, 61447387, 19975346, 11589291243) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_37
theorem groupStats_278_79_37 : statsWU 278 79 37 = (391343, 61901639, 20060979, 11715573299) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_37
theorem groupStats_279_79_37 : statsWU 279 79 37 = (392977, 62357525, 20146612, 11842765493) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_37
theorem groupStats_280_79_37 : statsWU 280 79 37 = (394611, 62815045, 20232245, 11970871093) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_37
theorem groupStats_281_79_37 : statsWU 281 79 37 = (396245, 63274199, 20317878, 12099893367) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_79_37
theorem groupStats_287_79_37 : statsWU 287 79 37 = (406049, 66063437, 20831676, 12893460173) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_79_37

def baseRank_79_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData435
def tailRank_79_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData146
theorem rank_eq_79_38 : buildWUTables 79 38 = (baseRank_79_38, tailRank_79_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_38
theorem groupStats_272_79_38 : statsWU 272 79 38 = (382473, 59346105, 19619561, 10998319059) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_79_38
theorem groupStats_273_79_38 : statsWU 273 79 38 = (384111, 59793279, 19705504, 11120397561) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_38
theorem groupStats_274_79_38 : statsWU 274 79 38 = (385749, 60242091, 19791447, 11243372049) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_38
theorem groupStats_275_79_38 : statsWU 275 79 38 = (387387, 60692541, 19877390, 11367245799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_38
theorem groupStats_276_79_38 : statsWU 276 79 38 = (389025, 61144629, 19963333, 11492022087) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_38
theorem groupStats_277_79_38 : statsWU 277 79 38 = (390663, 61598355, 20049276, 11617704189) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_38
theorem groupStats_278_79_38 : statsWU 278 79 38 = (392301, 62053719, 20135219, 11744295381) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_38
theorem groupStats_279_79_38 : statsWU 279 79 38 = (393939, 62510721, 20221162, 11871798939) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_38
theorem groupStats_280_79_38 : statsWU 280 79 38 = (395577, 62969361, 20307105, 12000218139) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_38
theorem groupStats_286_79_38 : statsWU 286 79 38 = (405405, 65755599, 20822763, 12790145277) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_79_38
theorem groupStats_287_79_38 : statsWU 287 79 38 = (407043, 66225705, 20908706, 12925065699) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_79_38

def baseRank_79_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_39 : buildWUTables 79 39 = (baseRank_79_39, tailRank_79_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_39
theorem groupStats_242_79_39 : statsWU 242 79 39 = (333740, 46749840, 17073220, 7745815940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_79_39
theorem groupStats_243_79_39 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_79_39
theorem groupStats_244_79_39 : statsWU 244 79 39 = (337020, 47548520, 17245420, 7940295340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_79_39
theorem groupStats_245_79_39 : statsWU 245 79 39 = (338660, 47950320, 17331520, 8038736340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_79_39
theorem groupStats_246_79_39 : statsWU 246 79 39 = (340300, 48353760, 17417620, 8137982580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_79_39
theorem groupStats_247_79_39 : statsWU 247 79 39 = (341940, 48758840, 17503720, 8238037340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_79_39
theorem groupStats_248_79_39 : statsWU 248 79 39 = (343580, 49165560, 17589820, 8338903900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_79_39
theorem groupStats_249_79_39 : statsWU 249 79 39 = (345220, 49573920, 17675920, 8440585540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_79_39
theorem groupStats_251_79_39 : statsWU 251 79 39 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_39
theorem groupStats_252_79_39 : statsWU 252 79 39 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_39
theorem groupStats_253_79_39 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_39
theorem groupStats_262_79_39 : statsWU 262 79 39 = (366540, 55031840, 18795220, 9838111540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_39
theorem groupStats_263_79_39 : statsWU 263 79 39 = (368180, 55463160, 18881320, 9951548700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_39
theorem groupStats_264_79_39 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_39
theorem groupStats_265_79_39 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_39
theorem groupStats_266_79_39 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_79_39
theorem groupStats_271_79_39 : statsWU 271 79 39 = (381300, 58972760, 19570120, 10890435580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_79_39
theorem groupStats_272_79_39 : statsWU 272 79 39 = (382940, 59418840, 19656220, 11011769340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_79_39
theorem groupStats_273_79_39 : statsWU 273 79 39 = (384580, 59866560, 19742320, 11133996900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_39
theorem groupStats_274_79_39 : statsWU 274 79 39 = (386220, 60315920, 19828420, 11257121540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_39
theorem groupStats_275_79_39 : statsWU 275 79 39 = (387860, 60766920, 19914520, 11381146540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_39
theorem groupStats_276_79_39 : statsWU 276 79 39 = (389500, 61219560, 20000620, 11506075180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_39
theorem groupStats_277_79_39 : statsWU 277 79 39 = (391140, 61673840, 20086720, 11631910740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_39
theorem groupStats_278_79_39 : statsWU 278 79 39 = (392780, 62129760, 20172820, 11758656500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_39
theorem groupStats_279_79_39 : statsWU 279 79 39 = (394420, 62587320, 20258920, 11886315740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_39
theorem groupStats_280_79_39 : statsWU 280 79 39 = (396060, 63046520, 20345020, 12014891740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_39
theorem groupStats_286_79_39 : statsWU 286 79 39 = (405900, 65836160, 20861620, 12805783380) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_79_39


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece20

section BundlePiece21

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q21 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_79_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_40 : buildWUTables 79 40 = (baseRank_79_40, tailRank_79_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_40
theorem groupStats_241_79_40 : statsWU 241 79 40 = (332100, 46352960, 16987120, 7649770980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_79_40
theorem groupStats_242_79_40 : statsWU 242 79 40 = (333740, 46749840, 17073220, 7745815940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_79_40
theorem groupStats_243_79_40 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_79_40
theorem groupStats_244_79_40 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_79_40
theorem groupStats_245_79_40 : statsWU 245 79 40 = (338660, 47950320, 17331520, 8038736340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_79_40
theorem groupStats_246_79_40 : statsWU 246 79 40 = (340300, 48353760, 17417620, 8137982580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_79_40
theorem groupStats_247_79_40 : statsWU 247 79 40 = (341940, 48758840, 17503720, 8238037340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_79_40
theorem groupStats_248_79_40 : statsWU 248 79 40 = (343580, 49165560, 17589820, 8338903900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_79_40
theorem groupStats_251_79_40 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_40
theorem groupStats_252_79_40 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_40
theorem groupStats_253_79_40 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_40
theorem groupStats_262_79_40 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_40
theorem groupStats_263_79_40 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_40
theorem groupStats_264_79_40 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_40
theorem groupStats_265_79_40 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_40
theorem groupStats_271_79_40 : statsWU 271 79 40 = (381300, 58972760, 19570120, 10890435580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_79_40
theorem groupStats_272_79_40 : statsWU 272 79 40 = (382940, 59418840, 19656220, 11011769340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_79_40
theorem groupStats_273_79_40 : statsWU 273 79 40 = (384580, 59866560, 19742320, 11133996900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_40
theorem groupStats_274_79_40 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_40
theorem groupStats_275_79_40 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_40
theorem groupStats_276_79_40 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_40
theorem groupStats_277_79_40 : statsWU 277 79 40 = (391140, 61673840, 20086720, 11631910740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_40
theorem groupStats_278_79_40 : statsWU 278 79 40 = (392780, 62129760, 20172820, 11758656500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_40
theorem groupStats_279_79_40 : statsWU 279 79 40 = (394420, 62587320, 20258920, 11886315740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_40
theorem groupStats_280_79_40 : statsWU 280 79 40 = (396060, 63046520, 20345020, 12014891740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_40

def baseRank_79_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_41 : buildWUTables 79 41 = (baseRank_79_41, tailRank_79_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_41
theorem groupStats_241_79_41 : statsWU 241 79 41 = (332100, 46352960, 16987120, 7649770980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_79_41
theorem groupStats_242_79_41 : statsWU 242 79 41 = (333740, 46749840, 17073220, 7745815940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_79_41
theorem groupStats_243_79_41 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_79_41
theorem groupStats_244_79_41 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_79_41
theorem groupStats_245_79_41 : statsWU 245 79 41 = (338660, 47950320, 17331520, 8038736340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_79_41
theorem groupStats_246_79_41 : statsWU 246 79 41 = (340300, 48353760, 17417620, 8137982580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_79_41
theorem groupStats_247_79_41 : statsWU 247 79 41 = (341940, 48758840, 17503720, 8238037340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_79_41
theorem groupStats_248_79_41 : statsWU 248 79 41 = (343580, 49165560, 17589820, 8338903900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_79_41
theorem groupStats_250_79_41 : statsWU 250 79 41 = (346860, 49983920, 17762020, 8543085540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_79_41
theorem groupStats_251_79_41 : statsWU 251 79 41 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_41
theorem groupStats_252_79_41 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_41
theorem groupStats_253_79_41 : statsWU 253 79 41 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_41
theorem groupStats_261_79_41 : statsWU 261 79 41 = (364900, 54602160, 18709120, 9725535380) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_79_41
theorem groupStats_262_79_41 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_41
theorem groupStats_263_79_41 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_41
theorem groupStats_264_79_41 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_41
theorem groupStats_265_79_41 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_41
theorem groupStats_271_79_41 : statsWU 271 79 41 = (381300, 58972760, 19570120, 10890435580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_79_41
theorem groupStats_272_79_41 : statsWU 272 79 41 = (382940, 59418840, 19656220, 11011769340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_79_41
theorem groupStats_273_79_41 : statsWU 273 79 41 = (384580, 59866560, 19742320, 11133996900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_41
theorem groupStats_274_79_41 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_41
theorem groupStats_275_79_41 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_41
theorem groupStats_276_79_41 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_41
theorem groupStats_277_79_41 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_41
theorem groupStats_278_79_41 : statsWU 278 79 41 = (392780, 62129760, 20172820, 11758656500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_41
theorem groupStats_279_79_41 : statsWU 279 79 41 = (394420, 62587320, 20258920, 11886315740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_41
theorem groupStats_280_79_41 : statsWU 280 79 41 = (396060, 63046520, 20345020, 12014891740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_41

def baseRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_42 : buildWUTables 79 42 = (baseRank_79_42, tailRank_79_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_79_42
theorem groupStats_241_79_42 : statsWU 241 79 42 = (332100, 46352960, 16987120, 7649770980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_241_79_42
theorem groupStats_242_79_42 : statsWU 242 79 42 = (333740, 46749840, 17073220, 7745815940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_79_42
theorem groupStats_243_79_42 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_79_42
theorem groupStats_244_79_42 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_79_42
theorem groupStats_245_79_42 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_79_42
theorem groupStats_246_79_42 : statsWU 246 79 42 = (340300, 48353760, 17417620, 8137982580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_79_42
theorem groupStats_247_79_42 : statsWU 247 79 42 = (341940, 48758840, 17503720, 8238037340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_79_42
theorem groupStats_248_79_42 : statsWU 248 79 42 = (343580, 49165560, 17589820, 8338903900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_79_42
theorem groupStats_250_79_42 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_250_79_42
theorem groupStats_251_79_42 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_251_79_42
theorem groupStats_252_79_42 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_252_79_42
theorem groupStats_253_79_42 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_253_79_42
theorem groupStats_261_79_42 : statsWU 261 79 42 = (364900, 54602160, 18709120, 9725535380) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_79_42
theorem groupStats_262_79_42 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_79_42
theorem groupStats_263_79_42 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_79_42
theorem groupStats_264_79_42 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_79_42
theorem groupStats_265_79_42 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_79_42
theorem groupStats_271_79_42 : statsWU 271 79 42 = (381300, 58972760, 19570120, 10890435580) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_79_42
theorem groupStats_272_79_42 : statsWU 272 79 42 = (382940, 59418840, 19656220, 11011769340) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_79_42
theorem groupStats_273_79_42 : statsWU 273 79 42 = (384580, 59866560, 19742320, 11133996900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_79_42
theorem groupStats_274_79_42 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_79_42
theorem groupStats_275_79_42 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_79_42
theorem groupStats_276_79_42 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_79_42
theorem groupStats_277_79_42 : statsWU 277 79 42 = (391140, 61673840, 20086720, 11631910740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_79_42
theorem groupStats_278_79_42 : statsWU 278 79 42 = (392780, 62129760, 20172820, 11758656500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_79_42
theorem groupStats_279_79_42 : statsWU 279 79 42 = (394420, 62587320, 20258920, 11886315740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_79_42
theorem groupStats_280_79_42 : statsWU 280 79 42 = (396060, 63046520, 20345020, 12014891740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_79_42

def baseRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData437
def tailRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData132
theorem rank_eq_80_36 : buildWUTables 80 36 = (baseRank_80_36, tailRank_80_36) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_36
theorem groupStats_217_80_36 : statsWU 217 80 36 = (296370, 37848225, 15217212, 5657636145) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_217_80_36
theorem groupStats_255_80_36 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_36

def baseRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData438
def tailRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData139
theorem rank_eq_80_37 : buildWUTables 80 37 = (baseRank_80_37, tailRank_80_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_37
theorem groupStats_267_80_37 : statsWU 267 80 37 = (381216, 58281322, 19746776, 10615111254) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_37
theorem groupStats_268_80_37 : statsWU 268 80 37 = (382888, 58729418, 19835449, 10735200982) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_37
theorem groupStats_269_80_37 : statsWU 269 80 37 = (384560, 59179186, 19924122, 10856188574) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_37
theorem groupStats_270_80_37 : statsWU 270 80 37 = (386232, 59630626, 20012795, 10978077374) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_37
theorem groupStats_271_80_37 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_37
theorem groupStats_272_80_37 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_37
theorem groupStats_273_80_37 : statsWU 273 80 37 = (391248, 60994978, 20278814, 11349184462) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_37
theorem groupStats_274_80_37 : statsWU 274 80 37 = (392920, 61453106, 20367487, 11474711534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_37


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece21

section BundlePiece22

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q22 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData439
def tailRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData147
theorem rank_eq_80_38 : buildWUTables 80 38 = (baseRank_80_38, tailRank_80_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_38
theorem groupStats_267_80_38 : statsWU 267 80 38 = (382356, 58456307, 19835686, 10646910209) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_38
theorem groupStats_268_80_38 : statsWU 268 80 38 = (384033, 58905743, 19924749, 10767359057) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_38
theorem groupStats_269_80_38 : statsWU 269 80 38 = (385710, 59356856, 20013812, 10888708454) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_38
theorem groupStats_270_80_38 : statsWU 270 80 38 = (387387, 59809646, 20102875, 11010961754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_38
theorem groupStats_271_80_38 : statsWU 271 80 38 = (389064, 60264113, 20191938, 11134122311) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_38
theorem groupStats_272_80_38 : statsWU 272 80 38 = (390741, 60720257, 20281001, 11258193479) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_38
theorem groupStats_273_80_38 : statsWU 273 80 38 = (392418, 61178078, 20370064, 11383178612) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_38
theorem groupStats_274_80_38 : statsWU 274 80 38 = (394095, 61637576, 20459127, 11509081064) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_38

def baseRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData440
def tailRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData154
theorem rank_eq_80_39 : buildWUTables 80 39 = (baseRank_80_39, tailRank_80_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_39
private theorem baseStats_80_39 : tailBase 80 39 = (67200, 3763060, 3101320, 228267340) := by decide +kernel
private theorem plateStats_80_39 : tailPlate 80 39 = (1680, 89300) := by decide +kernel
theorem groupStats_241_80_39 : statsWU 241 80 39 = (339360, 47444740, 17567920, 7834368220) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_243_80_39 : statsWU 243 80 39 = (342720, 48259540, 17746520, 8031958060) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_39
theorem groupStats_244_80_39 : statsWU 244 80 39 = (344400, 48669460, 17835820, 8131978540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_39
theorem groupStats_245_80_39 : statsWU 245 80 39 = (346080, 49081060, 17925120, 8232820540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_245_80_39
theorem groupStats_249_80_39 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_249_80_39
theorem groupStats_257_80_39 : statsWU 257 80 39 = (366240, 54151300, 18996720, 9508226140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_39
theorem groupStats_258_80_39 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_259_80_39 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_39
theorem groupStats_260_80_39 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_39
theorem groupStats_261_80_39 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_39
theorem groupStats_262_80_39 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_80_39
theorem groupStats_265_80_39 : statsWU 265 80 39 = (379680, 57665860, 19711120, 10427354140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_80_39
theorem groupStats_266_80_39 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_39
theorem groupStats_267_80_39 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_39
theorem groupStats_268_80_39 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_39
theorem groupStats_269_80_39 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_39
theorem groupStats_270_80_39 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_39
theorem groupStats_271_80_39 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_39
theorem groupStats_272_80_39 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_39
theorem groupStats_273_80_39 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_39
theorem groupStats_274_80_39 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_39
theorem groupStats_275_80_39 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_80_39

def baseRank_80_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_40 : buildWUTables 80 40 = (baseRank_80_40, tailRank_80_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_40
private theorem baseStats_80_40 : tailBase 80 40 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_40 : tailPlate 80 40 = (1681, 89380) := by decide +kernel
theorem groupStats_243_80_40 : statsWU 243 80 40 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_40
theorem groupStats_244_80_40 : statsWU 244 80 40 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_40
theorem groupStats_247_80_40 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_247_80_40
theorem groupStats_256_80_40 : statsWU 256 80 40 = (364777, 53751656, 18924780, 9402868496) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_257_80_40 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_40
theorem groupStats_258_80_40 : statsWU 258 80 40 = (368139, 54617371, 19103540, 9625790949) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_259_80_40 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_40
theorem groupStats_260_80_40 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_40
theorem groupStats_261_80_40 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_40
theorem groupStats_262_80_40 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_80_40
theorem groupStats_263_80_40 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_80_40
theorem groupStats_266_80_40 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_40
theorem groupStats_267_80_40 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_40
theorem groupStats_268_80_40 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_40
theorem groupStats_269_80_40 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_40
theorem groupStats_270_80_40 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_40
theorem groupStats_271_80_40 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_40
theorem groupStats_272_80_40 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_40
theorem groupStats_273_80_40 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_40
theorem groupStats_274_80_40 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_80_40

def baseRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_41 : buildWUTables 80 41 = (baseRank_80_41, tailRank_80_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_41
private theorem baseStats_80_41 : tailBase 80 41 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_41 : tailPlate 80 41 = (1681, 89380) := by decide +kernel
theorem groupStats_243_80_41 : statsWU 243 80 41 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_41
theorem groupStats_244_80_41 : statsWU 244 80 41 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_41
theorem groupStats_246_80_41 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_80_41
theorem groupStats_256_80_41 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_80_41
theorem groupStats_257_80_41 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_41
theorem groupStats_258_80_41 : statsWU 258 80 41 = (368139, 54617371, 19103540, 9625790949) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_259_80_41 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_41
theorem groupStats_260_80_41 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_41
theorem groupStats_261_80_41 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_41
theorem groupStats_262_80_41 : statsWU 262 80 41 = (374863, 56368973, 19461060, 10082091675) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_263_80_41 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_80_41
theorem groupStats_264_80_41 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_80_41
theorem groupStats_266_80_41 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_41
theorem groupStats_267_80_41 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_41
theorem groupStats_268_80_41 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_41
theorem groupStats_269_80_41 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_41
theorem groupStats_270_80_41 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_41
theorem groupStats_271_80_41 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_41
theorem groupStats_272_80_41 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_41
theorem groupStats_273_80_41 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_41

def baseRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_42 : buildWUTables 80 42 = (baseRank_80_42, tailRank_80_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_80_42
private theorem baseStats_80_42 : tailBase 80 42 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_42 : tailPlate 80 42 = (1681, 89380) := by decide +kernel
theorem groupStats_243_80_42 : statsWU 243 80 42 = (342924, 48288406, 17762840, 8036750054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_80_42
theorem groupStats_244_80_42 : statsWU 244 80 42 = (344605, 48698570, 17852220, 8136830070) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_244_80_42
theorem groupStats_246_80_42 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_246_80_42
theorem groupStats_248_80_42 : statsWU 248 80 42 = (351329, 50356036, 18209740, 8545403844) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_248_80_42
theorem groupStats_255_80_42 : statsWU 255 80 42 = (363096, 53321320, 18835400, 9292702480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_255_80_42
theorem groupStats_256_80_42 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_80_42
theorem groupStats_257_80_42 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_80_42
theorem groupStats_258_80_42 : statsWU 258 80 42 = (368139, 54617371, 19103540, 9625790949) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_259_80_42 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_80_42
theorem groupStats_260_80_42 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_80_42
theorem groupStats_261_80_42 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_80_42
theorem groupStats_262_80_42 : statsWU 262 80 42 = (374863, 56368973, 19461060, 10082091675) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_263_80_42 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_80_42
theorem groupStats_264_80_42 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_80_42
theorem groupStats_266_80_42 : statsWU 266 80 42 = (381587, 58147471, 19818580, 10552512801) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_80_42
theorem groupStats_267_80_42 : statsWU 267 80 42 = (383268, 58596298, 19907960, 10672349610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_80_42
theorem groupStats_268_80_42 : statsWU 268 80 42 = (384949, 59046806, 19997340, 10793085754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_80_42
theorem groupStats_269_80_42 : statsWU 269 80 42 = (386630, 59498995, 20086720, 10914724595) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_80_42
theorem groupStats_270_80_42 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_80_42
theorem groupStats_271_80_42 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_80_42
theorem groupStats_272_80_42 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_272_80_42
theorem groupStats_273_80_42 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_80_42


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece22

section BundlePiece23

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q23 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData442
def tailRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData140
theorem rank_eq_81_37 : buildWUTables 81 37 = (baseRank_81_37, tailRank_81_37) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_37
theorem groupStats_213_81_37 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_213_81_37
theorem groupStats_237_81_37 : statsWU 237 81 37 = (337725, 46612320, 17626775, 7579726050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_37
theorem groupStats_238_81_37 : statsWU 238 81 37 = (339435, 47019300, 17718526, 7676587290) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_238_81_37
theorem groupStats_263_81_37 : statsWU 263 81 37 = (382185, 57749550, 20012301, 10372103040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_37
theorem groupStats_264_81_37 : statsWU 264 81 37 = (383895, 58200990, 20104052, 10491283200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_37
theorem groupStats_265_81_37 : statsWU 265 81 37 = (385605, 58654140, 20195803, 10611367950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_37
theorem groupStats_266_81_37 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_37
theorem groupStats_267_81_37 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_37
theorem groupStats_268_81_37 : statsWU 268 81 37 = (390735, 60023850, 20471056, 10977083940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_37
theorem groupStats_289_81_37 : statsWU 289 81 37 = (426645, 70042740, 22397827, 13773670950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_37
theorem groupStats_290_81_37 : statsWU 290 81 37 = (428355, 70538640, 22489578, 13917481950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_37
theorem groupStats_291_81_37 : statsWU 291 81 37 = (430065, 71036250, 22581329, 14062286460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_37
theorem groupStats_292_81_37 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_37
theorem groupStats_293_81_37 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_81_37
theorem groupStats_294_81_37 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_81_37

def baseRank_81_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData443
def tailRank_81_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData148
theorem rank_eq_81_38 : buildWUTables 81 38 = (baseRank_81_38, tailRank_81_38) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_38
theorem groupStats_212_81_38 : statsWU 212 81 38 = (296010, 37124230, 15414230, 5432346920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_212_81_38
theorem groupStats_213_81_38 : statsWU 213 81 38 = (297726, 37489738, 15506452, 5510200124) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_213_81_38
theorem groupStats_237_81_38 : statsWU 237 81 38 = (338910, 46776730, 17719780, 7606390220) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_38
theorem groupStats_262_81_38 : statsWU 262 81 38 = (381810, 57501730, 20025330, 10289871020) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_38
theorem groupStats_263_81_38 : statsWU 263 81 38 = (383526, 57953038, 20117552, 10408565024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_38
theorem groupStats_264_81_38 : statsWU 264 81 38 = (385242, 58406062, 20209774, 10528163360) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_38
theorem groupStats_265_81_38 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_38
theorem groupStats_266_81_38 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_38
theorem groupStats_267_81_38 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_38
theorem groupStats_268_81_38 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_38
theorem groupStats_269_81_38 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_38
theorem groupStats_288_81_38 : statsWU 288 81 38 = (426426, 69793438, 22423102, 13678746224) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_38
theorem groupStats_289_81_38 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_38
theorem groupStats_290_81_38 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_38
theorem groupStats_291_81_38 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_38
theorem groupStats_292_81_38 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_38
theorem groupStats_293_81_38 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_81_38
theorem groupStats_299_81_38 : statsWU 299 81 38 = (445302, 75342982, 23437544, 15310500920) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_299_81_38

def baseRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData444
def tailRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData155
theorem rank_eq_81_39 : buildWUTables 81 39 = (baseRank_81_39, tailRank_81_39) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_39
theorem groupStats_212_81_39 : statsWU 212 81 39 = (296700, 37211340, 15469080, 5445055600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_212_81_39
theorem groupStats_213_81_39 : statsWU 213 81 39 = (298420, 37577700, 15561620, 5523090280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_213_81_39
theorem groupStats_237_81_39 : statsWU 237 81 39 = (339700, 46886340, 17782580, 7624166600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_39
theorem groupStats_262_81_39 : statsWU 262 81 39 = (382700, 57636340, 20096080, 10313902600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_39
theorem groupStats_263_81_39 : statsWU 263 81 39 = (384420, 58088700, 20188620, 10432873280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_39
theorem groupStats_264_81_39 : statsWU 264 81 39 = (386140, 58542780, 20281160, 10552750400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_39
theorem groupStats_265_81_39 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_39
theorem groupStats_266_81_39 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_39
theorem groupStats_267_81_39 : statsWU 267 81 39 = (391300, 59915340, 20558780, 10917854800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_39
theorem groupStats_287_81_39 : statsWU 287 81 39 = (425700, 69461340, 22409580, 13568013600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_39
theorem groupStats_288_81_39 : statsWU 288 81 39 = (427420, 69956700, 22502120, 13710677280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_39
theorem groupStats_289_81_39 : statsWU 289 81 39 = (429140, 70453780, 22594660, 13854333400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_39
theorem groupStats_290_81_39 : statsWU 290 81 39 = (430860, 70952580, 22687200, 13998985400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_39
theorem groupStats_291_81_39 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_39
theorem groupStats_292_81_39 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_81_39

def baseRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_40 : buildWUTables 81 40 = (baseRank_81_40, tailRank_81_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_40
theorem groupStats_237_81_40 : statsWU 237 81 40 = (340095, 46941146, 17814377, 7633054870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_40
theorem groupStats_243_81_40 : statsWU 243 81 40 = (350427, 49425992, 18370583, 8230690468) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_81_40
theorem groupStats_256_81_40 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_81_40
theorem groupStats_257_81_40 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_81_40
theorem groupStats_258_81_40 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_81_40
theorem groupStats_259_81_40 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_81_40
theorem groupStats_260_81_40 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_260_81_40
theorem groupStats_261_81_40 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_81_40
theorem groupStats_262_81_40 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_40
theorem groupStats_263_81_40 : statsWU 263 81 40 = (384867, 58156532, 20224603, 10445027488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_40
theorem groupStats_264_81_40 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_40
theorem groupStats_265_81_40 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_40
theorem groupStats_266_81_40 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_40
theorem groupStats_267_81_40 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_40
theorem groupStats_268_81_40 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_40
theorem groupStats_269_81_40 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_40
theorem groupStats_270_81_40 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_81_40
theorem groupStats_277_81_40 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_81_40
theorem groupStats_287_81_40 : statsWU 287 81 40 = (426195, 69542396, 22449427, 13583813320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_40
theorem groupStats_288_81_40 : statsWU 288 81 40 = (427917, 70038332, 22542128, 13726642888) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_40
theorem groupStats_289_81_40 : statsWU 289 81 40 = (429639, 70535990, 22634829, 13870466050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_40
theorem groupStats_290_81_40 : statsWU 290 81 40 = (431361, 71035370, 22727530, 14015286250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_40
theorem groupStats_291_81_40 : statsWU 291 81 40 = (433083, 71536472, 22820231, 14161106932) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_81_40

def baseRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_41 : buildWUTables 81 41 = (baseRank_81_41, tailRank_81_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_81_41
theorem groupStats_237_81_41 : statsWU 237 81 41 = (340095, 46941146, 17814377, 7633054870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_237_81_41
theorem groupStats_242_81_41 : statsWU 242 81 41 = (348705, 49007546, 18277882, 8129008090) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_242_81_41
theorem groupStats_243_81_41 : statsWU 243 81 41 = (350427, 49425992, 18370583, 8230690468) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_243_81_41
theorem groupStats_256_81_41 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_256_81_41
theorem groupStats_257_81_41 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_257_81_41
theorem groupStats_258_81_41 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_258_81_41
theorem groupStats_259_81_41 : statsWU 259 81 41 = (377979, 56355320, 19853799, 9974001940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_81_41
theorem groupStats_261_81_41 : statsWU 261 81 41 = (381423, 57252482, 20039201, 10207713502) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_261_81_41
theorem groupStats_262_81_41 : statsWU 262 81 41 = (383145, 57703646, 20131902, 10325918470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_262_81_41
theorem groupStats_263_81_41 : statsWU 263 81 41 = (384867, 58156532, 20224603, 10445027488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_263_81_41
theorem groupStats_264_81_41 : statsWU 264 81 41 = (386589, 58611140, 20317304, 10565044000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_81_41
theorem groupStats_265_81_41 : statsWU 265 81 41 = (388311, 59067470, 20410005, 10685971450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_81_41
theorem groupStats_266_81_41 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_81_41
theorem groupStats_267_81_41 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_81_41
theorem groupStats_268_81_41 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_81_41
theorem groupStats_269_81_41 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_81_41
theorem groupStats_276_81_41 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_81_41
theorem groupStats_287_81_41 : statsWU 287 81 41 = (426195, 69542396, 22449427, 13583813320) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_81_41
theorem groupStats_288_81_41 : statsWU 288 81 41 = (427917, 70038332, 22542128, 13726642888) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_81_41
theorem groupStats_289_81_41 : statsWU 289 81 41 = (429639, 70535990, 22634829, 13870466050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_81_41
theorem groupStats_290_81_41 : statsWU 290 81 41 = (431361, 71035370, 22727530, 14015286250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_81_41


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece23
